import HydraEvaluationPostgres.Protected
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationNixCache.Profiles
import HydraEvaluationNixCacheLaws.Profiles

open Lean Hydra.Evaluator Std.Async Std.Net
open Journal (Attempt)

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def reject (io : IO α) : IO Unit := do
  if (← io.toBaseIO).isOk then throw (IO.userError "unexpected evaluator operation")

private def serverAt (program file : String) (requirePostgres : Bool)
    (run : Grpc.Endpoint → IO.Process.Child {} → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  let port ← try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    pure (← socket.getSockName).port
  finally socket.close
  let address : Grpc.Endpoint := ⟨"127.0.0.1", port, 5000⟩
  let flags := if requirePostgres then #["--serve-postgres"] else #[]
  let server ← IO.Process.spawn {
    cmd := program, args := flags ++ #[file, s!"127.0.0.1:{port}"],
    env := #[("HYDRA_EVALUATOR_SQLITE", none)]}
  try run address server
  finally
    discard server.kill.toBaseIO
    discard server.wait

private def startupRefused (program file : String) (config : Json) : IO Unit := do
  IO.FS.writeFile file config.compress
  serverAt program file true fun _ server => do
    for _ in [:400] do
      if let some code ← server.tryWait then
        return ← check (code != 0) "unexpected successful startup"
      IO.sleep 50
    throw (IO.userError "started on missing or stale authority")

private def endpoint (program file : String) (id : JournalAuthority.Id) (requirePostgres : Bool)
    (run : Grpc.Endpoint → IO Unit) : IO Unit := do
  serverAt program file requirePostgres fun address server => do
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

private def authorities (psql loseAppend loseSeal : System.FilePath) (config : PostgresJournal.Config)
    (id : JournalAuthority.Id) (cap : Nat) : IO (PostgresJournal.Protected id) := do
  let openAt := fun exe => PostgresJournal.openProtected exe config id cap (some cap)
  let h ← openAt psql
  let a : Attempt := ⟨10,0⟩
  let src := "binding".toUTF8
  let row := "report".toUTF8
  let terminal := Journal.Terminal.mk 1 "outcome".toUTF8
  check ((← h.store.begin a src) == .created) "missing Begin"
  reject ((← openAt loseAppend).store.append a 0 row)
  check ((← h.store.append a 0 row) == .replayed) "lost append receipt created a second row"
  reject ((← openAt loseSeal).store.seal a terminal)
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

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  let [psql, serviceFile, loseAppend, loseSeal, program, producer, sqlite] := args
    | throw (IO.userError "expected psql, services, two fault clients, evaluator, producer and sqlite3")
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
  let h ← authorities psql loseAppend loseSeal target id cap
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
  IO.println "Two evaluator processes shared one PostgreSQL journal and fenced the stale epoch"
