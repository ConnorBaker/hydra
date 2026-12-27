import HydraEvaluationPostgres.Protected
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationNixCache.Profiles
import HydraTransport.Grpc.Connection
import HydraTestSupport.Assertions
import HydraTestSupport.Net

open Lean Hydra.Evaluator Std.Async Std.Net
open Journal (Attempt)
open Hydra.TestSupport (check reject freeLoopbackPort)

private def serverAt (program file : String) (requirePostgres : Bool)
    (extraEnv : Array (String × Option String) := #[])
    (run : Grpc.Endpoint → IO.Process.Child {} → IO Unit) : IO Unit := do
  let port ← freeLoopbackPort
  let address : Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let flags := if requirePostgres then #["--serve-postgres"] else #[]
  let server ← IO.Process.spawn {
    cmd := program, args := flags ++ #[file, s!"127.0.0.1:{port}"],
    env := #[("HYDRA_EVALUATOR_SQLITE", none)] ++ extraEnv}
  try run address server
  finally
    discard server.kill.toBaseIO
    discard server.wait

private def startupRefused (program file : String) (config : Json) : IO Unit := do
  IO.FS.writeFile file config.compress
  serverAt program file true #[] fun _ server => do
    for _ in [:400] do
      if let some code ← server.tryWait then
        return ← check (code != 0) "unexpected successful startup"
      IO.sleep 50
    throw (IO.userError "started on missing or stale authority")

private def endpoint (program file : String) (id : JournalAuthority.Id) (requirePostgres : Bool)
    (run : Grpc.Endpoint → IO Unit) (extraEnv : Array (String × Option String) := #[]) : IO Unit := do
  serverAt program file requirePostgres extraEnv fun address server => do
    for _ in [:400] do
      if (← server.tryWait).isSome then throw (IO.userError "evaluator exited early")
      if let .ok .unknown ← ((Grpc.readerAtAuthority address id).reader.readPage ⟨999, 0⟩ 0 1).toBaseIO then
        return ← run address
      IO.sleep 50
    throw (IO.userError "timed out opening PostgreSQL evaluator")

private def profile (dir : System.FilePath) : Profiles.Profile :=
  {key := "postgres", source := (dir / "release.nix").toString}

private def command (program : String) (config : Json) (file name : String) : IO String := do
  IO.FS.writeFile file config.compress
  let reply ← IO.Process.output {cmd := program, args := #[name, file], env := #[("HYDRA_EVALUATOR_SQLITE", none)]}
  check (reply.exitCode == 0) s!"{name} failed: {reply.stderr}"
  return reply.stdout.trimAscii.toString

private def dropArmedSession (base : Hydra.Sql.Session) (armed : IO.Ref Bool) : Hydra.Sql.Session :=
  ⟨fun readOnly repeatableRead act => do
    if !readOnly && (← armed.modifyGet fun b => (b, false)) then
      base.withTx false repeatableRead fun tx => do
        discard <| act tx
        tx.execSql "COMMIT; SELECT pg_terminate_backend(pg_backend_pid());"
        throw (IO.userError "unreachable: expected backend termination")
    else
      base.withTx readOnly repeatableRead act⟩

private def authorities (psql : System.FilePath) (config : PostgresJournal.Config)
    (id : JournalAuthority.Id) (cap : Nat) : IO (PostgresJournal.Protected id) := do
  let svc := (⟨config.service, config.serviceFile⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql
  let armed ← IO.mkRef false
  let sess := dropArmedSession svc.session armed
  let h ← PostgresJournal.openProtectedSession sess config id cap (some cap)
  let a : Attempt := ⟨10,0⟩
  let src := "binding".toUTF8
  let row := "report".toUTF8
  let terminal := Journal.Terminal.mk 1 "outcome".toUTF8
  check ((← h.store.begin a src) == .created) "missing Begin"
  armed.set true
  match ← (h.store.append a 0 row).toBaseIO with
  | .ok _ => throw (IO.userError "expected backend termination on append reply loss")
  | .error err => check (!err.toString.contains "unreachable") s!"unexpected error: {err}"
  check ((← h.store.append a 0 row) == .replayed) "lost append receipt created a second row"
  armed.set true
  match ← (h.store.seal a terminal).toBaseIO with
  | .ok _ => throw (IO.userError "expected backend termination on seal reply loss")
  | .error err => check (!err.toString.contains "unreachable") s!"unexpected error: {err}"
  check ((← h.store.seal a terminal) == .replayed) "lost seal receipt changed a marker"
  let .page page ← h.reader.reader.readPage a 0 2 | throw (IO.userError "missing committed report")
  check (page.source == src && page.reports.map (·.report) == #[row] && page.terminal == some terminal)
    "changed report or seal after lost reply"
  let large := ByteArray.mk (Array.replicate cap 42)
  reject (h.prelaunch ⟨10,1⟩ src large)
  check ((← h.readBeginSource ⟨10,1⟩).isNone) "oversized prelaunch bound an attempt"
  reject (PostgresJournal.openProtected psql config (← JournalAuthority.fresh) cap (some cap))
  reject (PostgresJournal.openProtected psql config id cap none)
  reject (PostgresJournal.openProtected psql config id cap (some (cap - 1)))
  reject (PostgresJournal.provision psql config (some cap))
  return h

private def peers (exe : String) (dir : System.FilePath) (id : JournalAuthority.Id)
    (a b : Grpc.Endpoint) : IO Unit := do
  let first : Attempt := ⟨11, 0⟩
  let p := profile dir
  let binding := p.binding exe
  let token := ByteArray.mk (Array.replicate 32 7)
  let start := fun address => Grpc.Start.startAtAuthorityOn address id ⟨first,p.key⟩ binding token
  let pending ← IO.asTask (prio := .dedicated) (start a)
  let .ok right ← start b | throw (IO.userError "second peer refused Start")
  let .ok (.ok left) ← IO.wait pending | throw (IO.userError "first peer refused Start")
  match left.value, right.value with
  | .admitted, .existing | .existing, .admitted => pure ()
  | _, _ => throw (IO.userError "two Starts did not agree on one admission")
  let poll := fun address (finished : Bool) => do
    for _ in [:150] do
      let .page page ← (Grpc.readerAtAuthority address id).reader.readPage first 0 2
        | throw (IO.userError "peer missed shared Begin")
      check (page.source == Profiles.journalBinding binding (some token)) "foreign producer source"
      if page.terminal.isSome == finished then
        if let #[row] := page.reports then return row.report
      IO.sleep 30
    throw (IO.userError "peer did not observe the expected report and seal")
  let raw ← poll a false
  check ((← poll b false) == raw) "different committed report at peer"
  IO.FS.writeFile (dir / "release.nix") "finish"
  check ((← poll a true) == raw && (← poll b true) == raw) "seal changed the report"
  let unused : Prelaunch.Request := ⟨⟨12,0⟩,p.key,binding,token⟩
  let .ok win ← Grpc.Start.prelaunchOn b id unused | throw (IO.userError "missing prelaunch")
  let .ok replay ← Grpc.Start.prelaunchOn a id unused | throw (IO.userError "missing prelaunch replay")
  check (win.value == .created && replay.value == .replayed) "prelaunch was not shared"

private def testListenerDrain (program barrierProducer : String) (dir : System.FilePath)
    (target : PostgresJournal.Config) (id : JournalAuthority.Id) (cap : Nat) (psql : System.FilePath) :
    IO Unit := do
  let srcPath := dir / "drain-release.nix"
  let unblockPath := dir / "drain-release.nix.unblock"
  IO.FS.writeFile srcPath "blocked"
  let p : Profiles.Profile := { key := "barrier", source := srcPath.toString }
  let binding := p.binding barrierProducer
  let token := ByteArray.mk (Array.replicate 32 9)
  let cfgFile := (dir / "drain-service.json").toString
  let cfg := Json.mkObj [
    ("psql", toJson psql.toString),
    ("postgresJournal", toJson target),
    ("profiles", toJson #[p]),
    ("iets", toJson barrierProducer),
    ("reportAdmissionBytes", toJson cap),
    ("prelaunchAuthority", toJson id.val)]
  IO.FS.writeFile cfgFile cfg.compress
  let runDrainCmd (addr : Grpc.Endpoint) (extra : Array String) :=
    IO.Process.output {
      cmd := program
      args := #["--drain-listener", cfgFile, s!"{addr.host}:{addr.port}"] ++ extra
      env := #[("HYDRA_EVALUATOR_SQLITE", none)] }
  -- Three listeners share one journal at the same epoch.
  endpoint program cfgFile id true (extraEnv := #[("HYDRA_EVALUATOR_INSTANCE", some "eval-a-1")]) fun l1 =>
    endpoint program cfgFile id true (extraEnv := #[("HYDRA_EVALUATOR_INSTANCE", some "eval-a-2")]) fun l2 => do
      -- Open an HTTP/2 connection to L1 BEFORE draining to verify existing-stream fencing.
      Hydra.Transport.Grpc.UnaryChannel.withH2c l1.host l1.port fun preDrainConn => do
        -- Start producer on L1; it commits Begin and blocks BEFORE emitting report 0.
        let blockedAttempt : Attempt := ⟨21, 0⟩
        let .ok start1 ← Grpc.Start.startAtAuthorityOn l1 id ⟨blockedAttempt, p.key⟩ binding token
          | throw (IO.userError "L1 failed to admit blocked producer")
        check (start1.value == .admitted) "expected L1 to admit blocked producer"
        -- Idle peer L3: drain and replay lost drain reply, then replace with L4.
        endpoint program cfgFile id true (extraEnv := #[("HYDRA_EVALUATOR_INSTANCE", some "eval-a-3")]) fun l3 => do
          let d3a ← runDrainCmd l3 #["--expected-instance", "eval-a-3"]
          check (d3a.exitCode == 0) s!"idle L3 drain failed: {d3a.stderr}"
          let j3a ← IO.ofExcept (Json.parse d3a.stdout)
          check ((j3a.getObjValAs? Bool "safeToRemove").toOption == some true &&
                 (j3a.getObjValAs? String "listenerInstance").toOption == some "eval-a-3")
            s!"unexpected L3 drain json: {d3a.stdout}"
          let rc3a ← IO.ofExcept (j3a.getObjValAs? String "drainReceipt")
          -- Retry lost reply: must return byte-identical receipt.
          let d3b ← runDrainCmd l3 #["--expected-instance", "eval-a-3"]
          check (d3b.exitCode == 0 && d3b.stdout.trimAscii.toString == d3a.stdout.trimAscii.toString)
            s!"L3 drain replay differed: {d3b.stdout}"
          -- Verify L3 receipt names authority, epoch, and eval-a-3.
          check (rc3a == s!"listener-drained-v1:{id.val}:{target.epoch}:eval-a-3")
            s!"unexpected L3 drain receipt: {rc3a}"
        -- Stale drain proof targeting eval-a-3 MUST refuse on replacement eval-a-4 without fencing L4.
        endpoint program cfgFile id true (extraEnv := #[("HYDRA_EVALUATOR_INSTANCE", some "eval-a-4")]) fun l4 => do
          let stale ← runDrainCmd l4 #["--expected-instance", "eval-a-3"]
          check (stale.exitCode != 0) "stale drain targeting eval-a-3 unexpectedly succeeded on eval-a-4"
          let insp4 ← IO.Process.output {
            cmd := program
            args := #["--inspect-listener", cfgFile, s!"{l4.host}:{l4.port}"]
            env := #[("HYDRA_EVALUATOR_SQLITE", none)] }
          check (insp4.exitCode == 0) s!"L4 inspect failed: {insp4.stderr}"
          let j4 ← IO.ofExcept (Json.parse insp4.stdout)
          check ((j4.getObjValAs? Bool "draining").toOption == some false)
            s!"stale drain unexpectedly fenced replacement L4: {insp4.stdout}"
        -- Request drain on busy L1: MUST exit nonzero with safeToRemove=false, activeProducers=1.
        let d1Busy ← runDrainCmd l1 #["--expected-instance", "eval-a-1"]
        check (d1Busy.exitCode != 0) "busy L1 drain unexpectedly exited 0"
        let j1Busy ← IO.ofExcept (Json.parse d1Busy.stdout)
        check ((j1Busy.getObjValAs? Bool "draining").toOption == some true &&
               (j1Busy.getObjValAs? Bool "safeToRemove").toOption == some false &&
               (j1Busy.getObjValAs? Nat "activeProducers").toOption == some 1)
          s!"unexpected busy L1 drain status: {d1Busy.stdout}"
        -- Race a new Start on L1 via BOTH the pre-drain HTTP/2 connection AND a fresh connection.
        let raceAttempt : Attempt := ⟨22, 0⟩
        let raceIdentity : Prelaunch.Request := ⟨raceAttempt, p.key, binding, token⟩
        let raceBytes := Grpc.Start.Authority.encode id raceIdentity
        let preResp ← preDrainConn.call Grpc.Start.Wire.serviceName Grpc.Start.Wire.authorityMethod
          raceBytes
        check (preResp.status.code == .unavailable)
          s!"pre-drain HTTP/2 connection Start was not fenced: {preResp.status.message}"
        let .error (.status freshSt) ← Grpc.Start.startAtAuthorityOn l1 id ⟨raceAttempt, p.key⟩ binding token
          | throw (IO.userError "fresh connection Start on draining L1 was not fenced")
        check (freshSt.code == .unavailable)
          s!"fresh connection Start on draining L1 returned unexpected status: {freshSt.message}"
        -- Surviving peer L2 still admits Start for attempt 22 and reads attempt 21!
        let .ok start2 ← Grpc.Start.startAtAuthorityOn l2 id ⟨raceAttempt, p.key⟩ binding token
          | throw (IO.userError "surviving peer L2 refused Start")
        check (start2.value == .admitted) "expected surviving peer L2 to admit attempt 22"
        let .page open21 ← (Grpc.readerAtAuthority l2 id).reader.readPage blockedAttempt 0 1
          | throw (IO.userError "surviving peer L2 missed L1's open Begin")
        check (open21.reports.isEmpty && open21.terminal.isNone) "expected attempt 21 open before unblock"
        -- Unblock L1's producer and wait for L1 drain to reach safeToRemove=true.
        IO.FS.writeFile unblockPath "go"
        let d1Done ← runDrainCmd l1 #["--expected-instance", "eval-a-1", "--wait-ms", "15000"]
        check (d1Done.exitCode == 0) s!"L1 drain after unblock failed: {d1Done.stderr} {d1Done.stdout}"
        let j1Done ← IO.ofExcept (Json.parse d1Done.stdout)
        check ((j1Done.getObjValAs? Bool "safeToRemove").toOption == some true &&
               (j1Done.getObjValAs? String "drainReceipt").toOption ==
                 some s!"listener-drained-v1:{id.val}:{target.epoch}:eval-a-1")
          s!"unexpected drained L1 status: {d1Done.stdout}"
        -- Confirm identical terminal report read through surviving peer L2.
        let mut sealed := false
        for _ in [:150] do
          let .page pg ← (Grpc.readerAtAuthority l2 id).reader.readPage blockedAttempt 0 2
            | throw (IO.userError "peer L2 lost attempt 21 after L1 drain")
          if pg.terminal.isSome && pg.reports.size == 1 then
            sealed := true; break
          IO.sleep 30
        check sealed "peer L2 did not observe sealed terminal report for attempt 21"
        -- Replay drain on drained L1 matches receipt.
        let d1Replay ← runDrainCmd l1 #["--expected-instance", "eval-a-1"]
        check (d1Replay.exitCode == 0 && d1Replay.stdout.trimAscii.toString == d1Done.stdout.trimAscii.toString)
          s!"L1 drain replay differed: {d1Replay.stdout}"

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let (psql, serviceFile, program, producer, sqlite, barrierProducer?) ←
    match args with
    | [p, s, prog, prod, sq] => pure (p, s, prog, prod, sq, none)
    | [p, s, prog, prod, sq, bp] => pure (p, s, prog, prod, sq, some bp)
    | _ => throw (IO.userError "expected psql, services, evaluator, producer, sqlite3[, barrier-producer]")
  let target : PostgresJournal.Config := ⟨"evaluator", serviceFile, 0⟩
  let cap := 65536
  let file := (dir / "service.json").toString
  let config := Json.mkObj [("psql",toJson psql), ("postgresJournal",toJson target),
    ("profiles", toJson #[profile dir]), ("iets",toJson producer), ("reportAdmissionBytes", toJson cap)]
  startupRefused program file (config.setObjVal! "prelaunchAuthority" (toJson (← JournalAuthority.fresh).val))
  let fresh := dir / "unexpected.sqlite"
  startupRefused program file (Json.mkObj [("sqlite",toJson sqlite), ("journal",toJson fresh),
    ("profiles", toJson #[profile dir]), ("iets",toJson producer)])
  check (!(← fresh.pathExists)) "replica opened a local journal"
  let localFile := dir / "previous.sqlite"
  IO.FS.writeFile localFile "untouched"
  reject (command program (config.setObjVal! "journal" (toJson localFile)) file "--provision-journal")
  let raw ← command program config file "--provision-journal"
  let id ← IO.ofExcept (JournalAuthority.parse raw)
  let h ← authorities psql target id cap
  let config := config.setObjVal! "prelaunchAuthority" (toJson raw)
  IO.FS.writeFile file config.compress
  check ((← h.store.begin ⟨14,0⟩ "open".toUTF8) == .created) "missing open attempt"
  endpoint program file id true fun a => endpoint program file id false fun b => do
    peers producer dir id a b
    check ((← command program config file "--advance-journal-epoch") == "1") "wrong new epoch"
    reject ((Grpc.readerAtAuthority a id).reader.readPage ⟨11,0⟩ 0 1)
    reject ((Grpc.readerAtAuthority b id).reader.readPage ⟨11,0⟩ 0 1)
  startupRefused program file config
  reject (PostgresJournal.advance psql target id (some cap))
  reject (h.store.begin ⟨13,0⟩ "old".toUTF8)
  reject (h.store.append ⟨14,0⟩ 0 "late".toUTF8)
  reject (h.store.seal ⟨14,0⟩ ⟨0,"late".toUTF8⟩)
  reject (h.prelaunch ⟨13,0⟩ "old".toUTF8 "retired".toUTF8)
  let current ← PostgresJournal.openProtected psql {target with epoch := 1} id cap (some cap)
  check ((← current.readBeginSource ⟨13,0⟩).isNone) "fenced producer created an attempt"
  let .page page ← current.store.reader.readPage ⟨11,0⟩ 0 1
    | throw (IO.userError "epoch transition lost accepted reports")
  check (page.reports.size == 1 && page.terminal.isSome) "epoch transition lost the seal"
  let .page stillOpen ← current.store.reader.readPage ⟨14,0⟩ 0 1
    | throw (IO.userError "lost open attempt")
  check (stillOpen.reports.isEmpty && stillOpen.terminal.isNone) "stale writer changed an open attempt"
  check ((← IO.FS.readFile localFile) == "untouched") "changed local journal"
  if let some bp := barrierProducer? then
    testListenerDrain program bp dir { target with epoch := 1 } id cap psql
  IO.println "Two evaluator processes shared one PostgreSQL journal and fenced the stale epoch"
