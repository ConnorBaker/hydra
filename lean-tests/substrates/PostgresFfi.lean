import HydraSqlPostgresFfi.Connection
import HydraSqlPostgresFfi.Persistent

open Hydra.Sql.PostgresFfi

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

private def requireFailure {α : Type} (action : IO α) (message : String) : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError message)
  | .error _ => pure ()

def main (args : List String) : IO Unit := do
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
  finally
    try IO.FS.removeFile serviceFile catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()
  let envAfter ← IO.getEnv "PGSERVICEFILE"
  require (envBefore == envAfter) "expected Connection.open not to modify PGSERVICEFILE"

  -- When invoked with `<service-file> <service-name>`, exercise live persistent connections.
  match args with
  | [serviceFile, serviceName] =>
    Connection.withConnection serviceFile serviceName fun conn => do
      let one ← conn.queryLines "SELECT 1;"
      require (one == "1") s!"expected SELECT 1 to return 1, got {one}"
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
      let roMulti ← conn.readOnlyQuery "SELECT 'ro1'; SELECT 'ro2';"
      require (roMulti == "ro1\nro2") s!"unexpected readOnlyQuery multi-SELECT result: {roMulti}"

      conn.close
      conn.close
      requireFailure (conn.queryLines "SELECT 1;") "expected closed connection query to fail"
    PersistentClient.withClient serviceFile serviceName fun client => do
      let pRoMulti ← client.readOnlyQuery "SELECT 'p1'; SELECT 'p2';"
      require (pRoMulti == "p1\np2") s!"unexpected persistent readOnlyQuery multi-SELECT result: {pRoMulti}"
      let deadline := (← IO.monoMsNow) + 5000
      let pUntil ← client.readUntil deadline "SELECT 'u1'; SELECT 'u2';"
      require (pUntil == "u1\nu2") s!"unexpected persistent readUntil multi-SELECT result: {pUntil}"
  | _ => pure ()

  IO.println "PostgresFfi: all persistent postgres-ffi checks passed"
