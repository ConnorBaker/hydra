import HydraSqlPostgresFfi.Connection
import HydraSqlPostgresFfi.Persistent
import HydraSqlPostgresFfi.Pool
import HydraTestSupport.Assertions
import HydraTestSupport.Net
import HydraTestSupport.Temp
import Std.Async

open Hydra.Sql.PostgresFfi Std.Async Std.Net
open Hydra.TestSupport (require requireFailure rejectWith withLoopbackListener removeIfExists)

/-- Hold a reader inside its open transaction. An independent watchdog only
rescues a broken implementation: it must never release the gate. -/
private def withHeldReader (file : System.FilePath) (service : String)
    (k : String → IO α) (prio := Task.Priority.dedicated) : IO α := do
  let ready ← IO.Promise.new (α := Except IO.Error String)
  let release ← IO.Promise.new (α := Unit)
  let holder ← IO.asTask (prio := prio) do
    try
      Pool.pooledTransactionPrepared file service (readOnly := true) fun q => do
        let #[pid] ← q "SELECT pg_backend_pid()" #[] | throw (IO.userError "missing backend PID")
        ready.resolve (.ok pid)
        -- The gate and its rescue must not depend on a free regular worker.
        let rescue := (← IO.monoMsNow) + 60000
        while !(← release.isResolved) do
          require ((← IO.monoMsNow) < rescue) "reader gate watchdog fired"
          IO.sleep 10
    catch err =>
      ready.resolve (.error err)
      throw err
  try
    let some result ← IO.wait ready.result? | throw (IO.userError "dropped reader gate")
    k (← IO.ofExcept result)
  finally
    release.resolve ()
    IO.ofExcept (← IO.wait holder)

private def saturatedReaders (file : System.FilePath) (service : String) : IO Unit := do
  let readPid := (Pool.pooledReadUntil file service · "SELECT pg_backend_pid()")
  let rec hold (n : Nat) : IO Unit := do
    match n with
    | m + 1 => withHeldReader file service fun _ => hold m
    | 0 =>
      let eighth ← withHeldReader file service (prio := .default) fun pid => do
        let mode ← Pool.pooledTransaction file service false "SHOW transaction_read_only;" false
        require (mode == "off") "reader saturation changed writer routing"
        let deadline := (← IO.monoMsNow) + 100
        rejectWith (readPid deadline) (·.toString == "PostgreSQL read deadline expired")
          "ninth read did not expire with every gate closed"
        require ((← IO.monoMsNow) ≥ deadline) "saturation was mistaken for expiry"
        return pid
      -- Only the last reader has returned. The missed call cannot steal that
      -- release, close the holder's handle, or strand the next read on slot 0.
      let pid ← readPid ((← IO.monoMsNow) + 10000)
      require (pid == eighth) "did not reuse the only released reader"
  hold 7

def main (args : List String) : IO Unit := do
  -- Subprocess entry point for testing ambient PGSERVICE neutralization and TLS.
  match args with
  | ["--pgservice-check", svcFile, svcName] =>
    Connection.withConnection svcFile svcName fun conn => do
      let v ← conn.queryLines "SELECT 'ok';"
      require (v == "ok") s!"unexpected PGSERVICE check result: {v}"
    return
  | ["--tls-check", svcFile, svcName] =>
    try
      let ssl ← Pool.pooledTransaction svcFile svcName false
        "SELECT ssl::text FROM pg_stat_ssl WHERE pid = pg_backend_pid();" true
      require (ssl == "true") s!"expected TLS PostgreSQL session, got {repr ssl}"
    finally
      Pool.closeAll
    return
  | _ => pure ()

  -- Reject relative service file paths and invalid or empty service names.
  requireFailure
    (validateService "relative/pg_service.conf" "hydra")
    "expected relative service file path to be rejected"
  requireFailure
    (validateService "/nonexistent/pg_service.conf" "")
    "expected empty service name to be rejected"
  requireFailure
    (validateService "/nonexistent/pg_service.conf" "bad service!")
    "expected invalid service name characters to be rejected"

  -- Reject embedded NUL bytes and nonexistent service configuration without leaking credentials.
  requireFailure
    (Connection.open "/nonexistent/hydra_pg_service.conf\x00" "hydra")
    "expected embedded NUL in service file path to be rejected"
  requireFailure
    (Connection.open "/nonexistent/hydra_pg_service.conf" "hydra_nonexistent")
    "expected open on nonexistent service config to fail"

  -- Validate local pg_service.conf INI parser failures and verify PGSERVICEFILE stays untouched.
  let envBefore ← IO.getEnv "PGSERVICEFILE"
  let pid ← IO.Process.getPID
  let now ← IO.monoMsNow
  let tmpDir : System.FilePath := s!".lake/tmp/pg-ffi-test-{pid}-{now}"
  IO.FS.createDirAll tmpDir
  let serviceFile := tmpDir / "pg_service.conf"
  try
    IO.FS.writeFile serviceFile "[broken\nhost=127.0.0.1\n"
    requireFailure (Connection.open serviceFile "hydra")
      "expected malformed section header in pg_service.conf to fail"

    IO.FS.writeFile serviceFile "[other]\nhost=127.0.0.1\n"
    requireFailure (Connection.open serviceFile "hydra")
      "expected missing requested section in pg_service.conf to fail"

    IO.FS.writeFile serviceFile "[hydra]\nbadkey_without_equals\n"
    requireFailure (Connection.open serviceFile "hydra")
      "expected malformed entry without '=' in pg_service.conf to fail"

    let nulBytes := "[hydra]\nhost=127.0.0.1\n".toUTF8 ++ ByteArray.mk #[0] ++ "\n".toUTF8
    IO.FS.writeBinFile serviceFile nulBytes
    requireFailure (Connection.open serviceFile "hydra")
      "expected embedded NUL inside pg_service.conf to fail"

    -- Reject non-regular service configuration files (character device and FIFO) without blocking.
    requireFailure (checkServicePermissions "/dev/null" "hydra")
      "expected checkServicePermissions to reject /dev/null"
    requireFailure (Connection.open "/dev/null" "hydra")
      "expected Connection.open to reject /dev/null"
    let fifoPath := tmpDir / "pg_service.fifo"
    let mkfifoOut ← IO.Process.output { cmd := "mkfifo", args := #[fifoPath.toString] }
    if mkfifoOut.exitCode == 0 then
      requireFailure (checkServicePermissions fifoPath "hydra")
        "expected checkServicePermissions to reject FIFO"
      requireFailure (Connection.open fifoPath "hydra")
        "expected Connection.open to reject FIFO"
  finally
    removeIfExists (tmpDir / "pg_service.fifo")
    removeIfExists serviceFile
    try IO.FS.removeDir tmpDir catch _ => pure ()
  let envAfter ← IO.getEnv "PGSERVICEFILE"
  require (envBefore == envAfter) "expected Connection.open not to modify PGSERVICEFILE"

  -- Verify non-blocking connect/handshake deadline overrides pg_service.conf connect_timeout=30.
  let stalledDir := (← IO.currentDir) / s!".lake/tmp/pg-ffi-stalled-{pid}-{now}"
  IO.FS.createDirAll stalledDir
  let stalledConf := stalledDir / "stalled.conf"
  try
    withLoopbackListener 1 fun srv port => do
      let accepted ← srv.accept.asTask
      IO.FS.writeFile stalledConf
        s!"[stalled]\nhost=127.0.0.1\nport={port}\nuser=reader\ndbname=journal\nsslmode=disable\ngssencmode=disable\nconnect_timeout=30\n"
      let start ← IO.monoMsNow
      requireFailure (Pool.pooledReadUntil stalledConf "stalled" (start + 400) "SELECT 1")
        "expected stalled handshake pooledReadUntil to time out"
      let elapsed := (← IO.monoMsNow) - start
      require (400 ≤ elapsed && elapsed < 3000)
        s!"expected stalled handshake timeout in [400, 3000) ms, got {elapsed} ms"
      require (← IO.hasFinished accepted) "stalled server never accepted client connection"
      let peer ← IO.ofExcept (← IO.wait accepted)
      try
        let drained ← IO.asTask (prio := .dedicated) (do
          let mut sent := false
          repeat
            let some bytes ← peer.recv? 4096 | break
            if bytes.isEmpty then break
            sent := true
          return sent : Async Bool).block
        while !(← IO.hasFinished drained) && (← IO.monoMsNow) - start < 5000 do
          IO.sleep 10
        require (← IO.hasFinished drained) "stalled client socket stayed open past timeout"
        require (← IO.ofExcept (← IO.wait drained)) "stalled client sent no PostgreSQL startup bytes"
      finally
        peer.close
  finally
    Pool.closeAll
    removeIfExists stalledConf
    try IO.FS.removeDir stalledDir catch _ => pure ()

  -- When invoked with `<service-file> <service-name> [script-path runner]`, exercise live persistent connections.
  let liveArgs? : Option (String × String × Option (String × String)) :=
    match args with
    | [serviceFile, serviceName] => some (serviceFile, serviceName, none)
    | [serviceFile, serviceName, scriptPath, runner] => some (serviceFile, serviceName, some (runner, scriptPath))
    | _ => none
  if let some (serviceFile, serviceName, scriptRunner?) := liveArgs? then
    Connection.withConnection serviceFile serviceName fun conn => do
      let one ← conn.queryLines "SELECT 1;"
      require (one == "1") s!"expected SELECT 1 to return 1, got {one}"
      -- A caught statement error can leave a transaction aborted. PostgreSQL
      -- answers COMMIT with command success but a ROLLBACK tag in that case.
      conn.exec "CREATE TABLE public.commit_probe (n int PRIMARY KEY);"
      try
        let write (recover : Bool) (exec : String → IO Unit) : IO Unit := do
          exec "INSERT INTO public.commit_probe VALUES (1);"
          if recover then exec "SAVEPOINT partial;"
          requireFailure (exec "SELECT 1/0;") "expected statement failure"
          if recover then exec "ROLLBACK TO SAVEPOINT partial;"
        let rejected := fun action => rejectWith (α := Unit) action
          (·.toString == "PostgreSQL did not confirm COMMIT") "returned a rolled-back result"
        rejected (conn.withTransaction fun c => write false c.exec)
        rejected (Pool.pooledTransactionCells serviceFile serviceName fun _ => write false)
        require ((← conn.queryLines "SELECT count(*) FROM public.commit_probe;") == "0")
          "a failed callback left a committed row"
        conn.withTransaction fun c => write true c.exec
        let rows ← Pool.pooledTransaction serviceFile serviceName false "TABLE public.commit_probe;" false
        require (rows == "1") "lost a recovered transaction or the writer pool"
      finally
        conn.exec "DROP TABLE public.commit_probe;"
      let paramVal ← conn.queryLinesParams "SELECT coalesce($1, 'none'), $2;" #[none, some "ok"]
      require (paramVal == "none|ok") s!"unexpected parameterized result: {paramVal}"

      -- Multi-SELECT batch and row separators (including empty and NULL columns).
      let multi ← conn.queryLines "SELECT 1, 'a'; SELECT 2, 'b';"
      require (multi == "1|a\n2|b") s!"unexpected multi-SELECT result: {multi}"
      let emptyLead ← conn.queryLines "SELECT ''; SELECT 'after';"
      require (emptyLead == "after") s!"unexpected empty-lead multi-SELECT result: {emptyLead}"
      let emptyMid ← conn.queryLines "SELECT 'before'; SELECT NULL::text; SELECT 'after';"
      require (emptyMid == "before\n\nafter") s!"unexpected empty-middle multi-SELECT result: {emptyMid}"
      let nullFirst ← conn.queryLines "SELECT NULL::text, 'x'; SELECT 'y';"
      require (nullFirst == "|x\ny") s!"unexpected null-first multi-SELECT result: {nullFirst}"
      let nullMid ← conn.queryLines "SELECT 'a'; SELECT NULL::text, NULL::text; SELECT 'b';"
      require (nullMid == "a\n|\nb") s!"unexpected null-middle multi-SELECT result: {nullMid}"

      -- Errors and warnings in multi-statement batches must drain PQgetResult so the connection stays usable.
      requireFailure (conn.queryLines "SELECT 1/0; SELECT 'never';")
        "expected error in first statement"
      let afterFirstErr ← conn.queryLines "SELECT 'ok1';"
      require (afterFirstErr == "ok1")
        s!"expected connection usable after first-statement error, got {afterFirstErr}"

      requireFailure (conn.queryLines "SELECT 'partial'; SELECT 1/0; SELECT 'never';")
        "expected error in second statement"
      let afterSecondErr ← conn.queryLines "SELECT 'ok2';"
      require (afterSecondErr == "ok2")
        s!"expected connection usable after second-statement error, got {afterSecondErr}"

      requireFailure (conn.exec "SELECT 1; SELECT 1/0;")
        "expected exec error in second statement"
      let afterExecErr ← conn.queryLines "SELECT 'ok3';"
      require (afterExecErr == "ok3")
        s!"expected connection usable after exec error, got {afterExecErr}"

      requireFailure (conn.queryLines "SET client_min_messages = warning; DO $$ BEGIN RAISE WARNING 'boom'; END $$; SELECT 1;")
        "expected warning in multi-statement batch to fail"
      let afterWarn ← conn.queryLines "SELECT 'ok4';"
      require (afterWarn == "ok4")
        s!"expected connection usable after warning, got {afterWarn}"

      -- Unparameterized transaction and readOnlyQuery support multi-SELECT batches.
      let txMulti ← conn.transaction "SELECT 'tx1'; SELECT 'tx2';" (readOnly := true)
      require (txMulti == "tx1\ntx2") s!"unexpected transaction multi-SELECT result: {txMulti}"
      let curQ ← conn.transaction "DO $g$ BEGIN PERFORM 1; END $g$; SELECT current_query();" (readOnly := true)
      require (curQ == "SELECT current_query()") s!"expected per-statement current_query(), got {curQ}"
      let roMulti ← conn.readOnlyQuery "SELECT 'ro1'; SELECT 'ro2';"
      require (roMulti == "ro1\nro2") s!"unexpected readOnlyQuery multi-SELECT result: {roMulti}"

      -- Binary Param encodings: null, text, int8, bytea (with NUL bytes), textArray,
      -- numericArray (including UInt64.max without truncation), and byteaArray.
      let nulBytea := ByteArray.mk #[0x00, 0x01, 0x00, 0x7f, 0xff]
      let emptyBytea := ByteArray.empty
      let binScalar ← conn.queryLinesBinary
        "SELECT coalesce($1::text, 'was_null'), $2, $3, encode($4, 'hex'), octet_length($5);"
        #[.null 25, .text "hello-bin", .int8 (-42), .bytea nulBytea, .bytea emptyBytea]
      require (binScalar == "was_null|hello-bin|-42|0001007fff|0")
        s!"unexpected binary scalar round-trip: {binScalar}"

      let textArr ← conn.queryLinesBinary
        "SELECT cardinality($1::text[]), array_to_string($1::text[], ','), cardinality($2::text[]);"
        #[.textArray #["alpha", "beta", ""], .textArray #[]]
      require (textArr == "3|alpha,beta,|0")
        s!"unexpected textArray round-trip: {textArr}"

      let uint64MaxStr := "18446744073709551615"
      let numArr ← conn.queryLinesBinary
        "SELECT ($1::numeric[])[1]::text, ($1::numeric[])[2]::text, ($1::numeric[])[3]::text, cardinality($2::numeric[]);"
        #[.numericArray #[uint64MaxStr, "-123.45", "0"], .numericArray #[]]
      require (numArr == s!"{uint64MaxStr}|-123.45|0|0")
        s!"unexpected numericArray round-trip: {numArr}"
      requireFailure
        (conn.queryLinesBinary "SELECT $1::numeric[];" #[.numericArray #["1,2}inject"]])
        "expected malformed numericArray element to be rejected"

      let binArr ← conn.queryLinesBinary
        "SELECT encode(($1::bytea[])[1], 'hex'), encode(($1::bytea[])[2], 'hex'), cardinality($2::bytea[]);"
        #[.byteaArray #[nulBytea, emptyBytea], .byteaArray #[]]
      require (binArr == "0001007fff||0")
        s!"unexpected byteaArray round-trip: {binArr}"

      -- Prepared statement cache hit and >64 distinct query LRU eviction.
      let prepHit1 ← conn.queryLinesPrepared "SELECT $1::int8 + 1;" #[.int8 41]
      let prepHit2 ← conn.queryLinesPrepared "SELECT $1::int8 + 1;" #[.int8 99]
      require (prepHit1 == "42" && prepHit2 == "100")
        s!"unexpected prepared hit results: {prepHit1}, {prepHit2}"

      -- Server-side DEALLOCATE ALL must trigger cache eviction and single-retry recovery.
      conn.exec "DEALLOCATE ALL;"
      let prepRecovered ← conn.queryLinesPrepared "SELECT $1::int8 + 1;" #[.int8 7]
      require (prepRecovered == "8")
        s!"unexpected prepared recovery result after DEALLOCATE ALL: {prepRecovered}"
      let prepRecoveredHit ← conn.queryLinesPrepared "SELECT $1::int8 + 1;" #[.int8 12]
      require (prepRecoveredHit == "13")
        s!"unexpected prepared hit result after recovery: {prepRecoveredHit}"

      for i in [:72] do
        let sql := s!"SELECT {i} + $1::int8;"
        let r ← conn.queryLinesPrepared sql #[.int8 10]
        require (r == toString (i + 10))
          s!"unexpected LRU eviction result for query {i}: {r}"
      -- Re-execute evicted query 0 after >64 distinct queries.
      let evictedRe ← conn.queryLinesPrepared "SELECT 0 + $1::int8;" #[.int8 10]
      require (evictedRe == "10")
        s!"unexpected re-execution result after LRU eviction: {evictedRe}"

      -- queryRowsPrepared preserves empty row vs zero rows.
      let zeroRows ← conn.queryRowsPrepared "SELECT 1 WHERE false;" #[]
      require (zeroRows.isEmpty) s!"expected 0 rows, got {zeroRows.size}"
      let oneEmptyRow ← conn.queryRowsPrepared "SELECT ''::text;" #[]
      require (oneEmptyRow == #[""]) s!"expected single empty row, got {repr oneEmptyRow}"

      conn.close
      conn.close
      requireFailure (conn.queryLines "SELECT 1;") "expected closed connection query to fail"
    PersistentClient.withClient serviceFile serviceName fun client => do
      let pRoMulti ← client.readOnlyQuery "SELECT 'p1'; SELECT 'p2';"
      require (pRoMulti == "p1\np2") s!"unexpected persistent readOnlyQuery multi-SELECT result: {pRoMulti}"
      let deadline := (← IO.monoMsNow) + 5000
      let pUntil ← client.readUntil deadline "SELECT 'u1'; SELECT 'u2';"
      require (pUntil == "u1\nu2") s!"unexpected persistent readUntil multi-SELECT result: {pUntil}"
      let pPrep ← client.transactionPrepared (readOnly := true) fun q => do
        let a ← q "SELECT $1::bytea;" #[.bytea (ByteArray.mk #[0x00, 0xab])]
        let b ← q "SELECT $1::numeric[];" #[.numericArray #["18446744073709551615"]]
        return (a, b)
      require (pPrep.1 == #["\\x00ab"] && pPrep.2 == #["{18446744073709551615}"])
        s!"unexpected transactionPrepared results: {repr pPrep}"
    let rawContents ← IO.FS.readFile serviceFile
    let baseDir := (System.FilePath.mk serviceFile).parent.getD (← IO.currentDir)
    let rotDir := baseDir / s!"pg-ffi-rot-{pid}-{now}"
    IO.FS.createDirAll rotDir
    let rotConf := rotDir / "rot.conf"
    let rotOffline := rotDir / "rot.offline"
    let rotNext := rotDir / "rot.next"
    try
      IO.FS.writeFile rotConf rawContents
      let v1 ← Pool.pooledTransaction rotConf serviceName false "SELECT 'pool1';" true
      require (v1 == "pool1") s!"unexpected pooled result: {v1}"

      saturatedReaders rotConf serviceName

      -- Hostile PGSERVICE envvar must be scrubbed at FFI init and rejected if re-set.
      let (cmd, subArgs) ← match scriptRunner? with
        | some (runner, scriptPath) =>
          pure (runner, #["-DwarningAsError=true", "--run", scriptPath, "--pgservice-check", rotConf.toString, serviceName])
        | none =>
          pure ((← IO.appPath).toString, #["--pgservice-check", rotConf.toString, serviceName])
      let svcOut ← IO.Process.output {
        cmd
        args := subArgs
        env := #[("PGSERVICE", some "nonexistent_hydra_service")]
      }
      require (svcOut.exitCode == 0)
        s!"expected PGSERVICE neutralization check to succeed (exit {svcOut.exitCode}): {svcOut.stderr}"

      -- 4-writer concurrent prepared transactions via IO.asTask.
      let mut tasks : Array (Task (Except IO.Error (Array String))) := #[]
      for i in [:4] do
        let t ← IO.asTask (prio := .dedicated) <|
          Pool.pooledTransactionPrepared rotConf serviceName (readOnly := false) fun q => do
            let _ ← q "SELECT pg_sleep(0.05);" #[]
            q "SELECT $1::int8;" #[.int8 (Int64.ofInt (Int.ofNat i))]
        tasks := tasks.push t
      for i in [:tasks.size] do
        let res ← IO.ofExcept (← IO.wait tasks[i]!)
        require (res == #[toString i])
          s!"unexpected concurrent writer {i} result: {repr res}"

      IO.FS.rename rotConf rotOffline
      requireFailure (Pool.pooledTransaction rotConf serviceName false "SELECT 'hidden';" true)
        "expected pooledTransaction to fail when pg_service.conf is hidden"
      requireFailure (Pool.pooledReadUntil rotConf serviceName ((← IO.monoMsNow) + 5000) "SELECT 'hidden'")
        "expected pooledReadUntil to fail when pg_service.conf is hidden"
      IO.FS.rename rotOffline rotConf
      let v2 ← Pool.pooledReadUntil rotConf serviceName ((← IO.monoMsNow) + 5000) "SELECT 'restored'"
      require (v2 == "restored") s!"unexpected pooledReadUntil after restore: {v2}"
      IO.FS.writeFile rotNext (rawContents ++ "\n# rotated\n")
      IO.FS.rename rotNext rotConf
      let v3 ← Pool.pooledTransaction rotConf serviceName false "SELECT 'rotated';" true
      require (v3 == "rotated") s!"unexpected pooledTransaction after atomic rotation: {v3}"
    finally
      Pool.closeAll
      for p in [rotConf, rotOffline, rotNext] do
        try IO.FS.removeFile p catch _ => pure ()
      try IO.FS.removeDir rotDir catch _ => pure ()

  IO.println "PostgresFfi: all persistent postgres-ffi checks passed"
