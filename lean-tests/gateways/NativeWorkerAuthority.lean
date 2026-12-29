import HydraWeb.Jobsets.Remote
import HydraWebGatewayLaws.Jobsets.Remote
import HydraTestSupport.Assertions

open Hydra.Agent.Control (Command DispatchHandle Evidence Reply)
open Hydra.Completion
open Hydra.Controller.WorkerDispatch (Client)
open Hydra.Web.Jobsets
open Hydra.TestSupport (require)

private def key : Key := ⟨12, 3⟩
private def worker : NativeWorker.Config :=
  { name := "native", host := "127.0.0.1", port := 1
    scope := .staticProfiles #[⟨"fixture", "/nix/store/fixture.drv", "out", "/nix/store/result", none, none⟩] }
private def tools : Tools := ⟨"/fixture/iets", "/fixture/nix", "/fixture/nix-store", "local", "/nix/store"⟩
private def job : Hydra.Evaluator.Iets.Job := ⟨"/nix/store/fixture.drv", #[("out", some "/nix/store/result")]⟩
private def result : Evidence := ⟨job.drvPath, "out", "/nix/store/result"⟩

private structure LegacyRoute where
  name : String
  host : String
  port : Nat
  profiles : Array NativeWorker.Profile
  deriving Lean.ToJson

private def checkLegacyBinding : IO Unit := do
  let legacy : LegacyRoute := ⟨worker.name, worker.host, worker.port, worker.profiles⟩
  let expected := Lean.Json.mkObj [
    ("version", Lean.toJson (1 : Nat)), ("route", Lean.toJson legacy),
    ("originStore", Lean.toJson tools.store), ("storeDir", Lean.toJson tools.storeDir.toString)]
  let moved := { worker with
    port := 42
    scope := .staticProfiles worker.profiles (.movable (some ⟨worker.host, worker.port⟩)) }
  require ((worker.binding tools).data == expected.compress.toUTF8.data) "the legacy binding bytes changed"
  require ((worker.binding tools).data != (moved.binding tools).data) "the legacy route discarded the endpoint"
  require ((worker.movableBinding tools "fixture" 1).data ==
    (moved.movableBinding tools "fixture" 1).data) "the scoped policy retained transport data"

private def reply (authority : ReservedStore) (quiescent : IO.Ref Bool)
    (handle : DispatchHandle) (command : Command) : IO Reply := do
  require (handle.key == key && handle.dispatch.assignment == 0 && handle.dispatch.operation == 0)
    "the stale-operation recovery targeted a different grant"
  match command with
  | .bind => return .binding .bound
  | .observe =>
    let .grant (.recorded (.granted 1)) ← authority.grant key 1 ⟨9, some 0, "replacement"⟩
      | throw (IO.userError "replacement could not commit while delivering the old observation")
    return .observation (some ⟨.active, some (.ok result)⟩)
  | .start => return .start .started
  | .complete _ => return .completion (.decided .stale)
  | .revoke => return .phase (some .stopping)
  | .confirmQuiescence => return .phase (some (if ← quiescent.get then .quiescent else .stopping))
  | .settle =>
    require (← quiescent.get) "gateway tried to settle before the worker confirmed quiescence"
    return .settlement (.settled (← authority.release key handle.dispatch.assignment))

private def checkOutputs (sqlite : System.FilePath) : IO Unit := IO.FS.withTempDir fun root => do
  let authority ← ReservedSQLite.openStore sqlite (root / "ledger") "native" 1
  let contacted ← IO.mkRef false
  let client : Client := ⟨fun _ _ => do
    contacted.set true
    return .error .launchRejected⟩
  let pool ← NativeWorker.openWithClient authority worker tools client
  let duplicate := { job with outputs := job.outputs.push ("out", some "/nix/store/wrong") }
  require (!(← (pool.advance key duplicate "out").toBaseIO).isOk) "accepted conflicting outputs"
  require (!(pool.offer duplicate "out").isOk) "offered an ambiguous output"
  require (!(← (pool.advanceGranted key duplicate "out").toBaseIO).isOk) "replayed an ambiguous output"
  require ((← authority.held).isEmpty && !(← contacted.get)) "ambiguous report granted work"
  let valid := { job with outputs := job.outputs.push ("other", none) }
  discard (pool.advance key valid "out").toBaseIO
  require (← contacted.get) "an unrelated output blocked the expected grant"
  require ((← authority.resolve key 0 0 .succeeded) == .committed) "failed to record success"
  require (← pool.observe key valid "out").2.isSome "lost the matching path"
  require (← pool.observe key duplicate "out").2.isNone "ambiguous report inherited a path"

-- A terminal failure can settle a worker step without issuing a publication.
private def failedPublication (sqlite : System.FilePath) (planned : Bool) : IO Unit :=
    IO.FS.withTempDir fun root => do
  let db := root / "ledger"
  let configured : NativeWorker.Config := { worker with
      scope := .dynamic ⟨"key", "local", "local", #["linux"]⟩
        (some ⟨"local", "receiver", "local", root / "roots", 81⟩) }
  discard <| Hydra.Controller.SQLiteJobsetRunRegistry.openRegistry sqlite db
  discard <| Hydra.Controller.SQLiteRealizationRegistration.openRegistration sqlite db 0 255
  discard <| Hydra.Completion.SQLite.openGuardedStore sqlite db
  let pool ← NativeWorker.openSQLite sqlite db "evidence" 1 configured tools
    (if planned then .planned else .direct)
  let authority ← ReservedSQLite.openEvidenceStore sqlite db "evidence" 1
  let offer ← IO.ofExcept (pool.offer job "out")
  let call := offer.firstCall key
  authority.reserve key
  let .grant (.recorded (.granted 0)) ← authority.grant key call.operation call.request
    | throw (IO.userError "the worker fixture could not record its grant")
  let .committed ← authority.resolve key 0 0 .failed | throw (IO.userError "the worker fixture could not record failure")
  unless ← authority.release key 0 do throw (IO.userError "the failed hold was still charged")
  let evalDummy : RemoteEvaluator := ⟨"fixture", "127.0.0.1", 1, none⟩
  let config ← IO.ofExcept <| RemoteConfig.check {
    registry := .sqlite db (some sqlite), reservations := some ⟨"evidence", 1⟩
    realizationWorker := some configured, headlessReconciliation := planned, plannedRealization := planned
    evaluator := if planned then some evalDummy else none
    evaluationAdmission := if planned then some ⟨"evaluation", 1⟩ else none }
  config.advanceWorker pool key job "out"
  let (.terminal .failed, none, none) ← pool.observePublication key job "out"
    | throw (IO.userError "published failed result")
  let count ← IO.Process.run {
    cmd := sqlite.toString
    args := #[db.toString, "SELECT count(*) FROM hydra_native_publications;"] }
  require (count.trimAscii.toString == "0") "a failed job acquired a publication link"

private def exercise (sqlite database : System.FilePath) : IO Unit := do
  let authority ← ReservedSQLite.openStore sqlite database "native-recovery" 2
  let commands ← IO.mkRef (#[] : Array Command)
  let quiescent ← IO.mkRef false
  let client : Client := ⟨fun handle command => do
    commands.modify (·.push command)
    return (← (reply authority quiescent handle command).toBaseIO).mapError .unobserved⟩
  let gateway ← NativeWorker.openWithClient authority worker tools client
  let store ← IO.ofExcept gateway.authority
  let offer ← IO.ofExcept (gateway.offer job "out")
  let call := offer.firstCall key
  require (offer.worker == worker.name && call.operation == 0 && call.request.claimant == 0)
    "the fixed worker identity changed"
  require (!(← gateway.advanceGranted key job "out")) "missing grant appeared terminal"
  require ((← store.read key) == .unknown && (← store.held).isEmpty && (← commands.get).isEmpty)
    "the consumer reserved, granted or contacted a worker before admission"
  store.reserve key
  let .grant (.recorded (.granted 0)) ← store.grant key call.operation call.request
    | throw (IO.userError "failed to grant the offered call")
  require (!(← gateway.advanceGranted key job "out")) "the old result settled the logical generation"
  let issued ← commands.get
  require (!(issued.contains (.complete result))) "the old result was submitted after replacement"
  require (issued.contains .confirmQuiescence && !(issued.contains .settle))
    "the gateway did not leave the superseded hold charged while quiescence was unconfirmed"
  let reopened ← ReservedSQLite.openStore sqlite database "native-recovery" 2
  require ((← reopened.held).contains (key, 0) && (← reopened.held).contains (key, 1))
    "unconfirmed physical retirement lost a charged hold"
  quiescent.set true
  commands.set #[]
  let cold ← NativeWorker.openWithClient reopened worker tools client
  require (!(← cold.advanceGranted key job "out")) "retiring an old hold settled its pending successor"
  require ((← commands.get) == #[.bind, .revoke, .confirmQuiescence, .settle])
    "cold reconciliation tried to inspect or start the original worker instead of only retiring it"
  require ((← reopened.held) == #[(key, 1)]) "the old physical settlement released a different assignment"
  require ((← reopened.resolve key 9 1 .succeeded) == .committed) "the replacement could not decide"
  require (← cold.advanceGranted key job "out") "lost retirement after terminal replacement"
  require ((← reopened.held) == #[(key, 1)]) "recovery released the winning replacement"
  let (.terminal .succeeded, none) ← cold.observe key job "out"
    | throw (IO.userError "the replacement's success inherited the original path")
  IO.println "Native web reconciliation ignored a superseded result and settled only its exact old hold."

def main : List String → IO Unit
  | [sqlite, database] => checkLegacyBinding *> checkOutputs sqlite *>
    failedPublication sqlite true *> failedPublication sqlite false *> exercise sqlite database
  | _ => throw (IO.userError "expected SQLITE DATABASE")
