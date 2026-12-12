import Hydra.Web.Jobsets.NativeWorker

open Hydra.Agent.Control (Command DispatchHandle Evidence Reply)
open Hydra.Completion
open Hydra.Controller.WorkerDispatch (Client)
open Hydra.Web.Jobsets

private def key : Key := ⟨12, 3⟩
private def worker : NativeWorker.Config :=
  { name := "native", host := "127.0.0.1", port := 1
    profiles := #[⟨"fixture", "/nix/store/fixture.drv", "out", "/nix/store/result", none, none⟩] }
private def tools : Tools := ⟨"/fixture/iets", "/fixture/nix", "/fixture/nix-store", "local", "/nix/store"⟩
private def job : Hydra.Evaluator.Iets.Job := ⟨"/nix/store/fixture.drv", #[("out", some "/nix/store/result")]⟩
private def result : Evidence := ⟨job.drvPath, "out", "/nix/store/result"⟩

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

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
    movableEndpoint := some true
    previousEndpoint := some ⟨worker.host, worker.port⟩ }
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

private def exercise (sqlite database : System.FilePath) : IO Unit := do
  let authority ← ReservedSQLite.openStore sqlite database "native-recovery" 2
  let commands ← IO.mkRef (#[] : Array Command)
  let quiescent ← IO.mkRef false
  let client : Client := ⟨fun handle command => do
    commands.modify (·.push command)
    return (← (reply authority quiescent handle command).toBaseIO).mapError .unobserved⟩
  let gateway ← NativeWorker.openWithClient authority worker tools client
  require (!(← gateway.advance key job "out")) "the old result settled the logical generation"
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
  require (!(← cold.advance key job "out")) "retiring an old hold settled its pending successor"
  require ((← commands.get) == #[.bind, .revoke, .confirmQuiescence, .settle])
    "cold reconciliation tried to inspect or start the original worker instead of only retiring it"
  require ((← reopened.held) == #[(key, 1)]) "the old physical settlement released a different assignment"
  require ((← reopened.resolve key 9 1 .succeeded) == .committed) "the replacement could not decide"
  let (.terminal .succeeded, none) ← cold.observe key job "out"
    | throw (IO.userError "the replacement's success inherited the original path")
  IO.println "Native web reconciliation ignored a superseded result and settled only its exact old hold."

def main : List String → IO Unit
  | [sqlite, database] => checkLegacyBinding *> exercise sqlite database
  | _ => throw (IO.userError "expected SQLITE DATABASE")
