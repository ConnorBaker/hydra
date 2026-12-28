import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraNixExecution.NativeResult
import HydraSqlPostgres.Service
import HydraWorkerRpc.Grpc.RouteCheck
import HydraWorkerRpc.NamedAuthority.ManagedAdmission
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpcLaws.NamedAuthority.Resolve
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraElasticityPostgresLaws.Managed.Registration

/-! Reserve and inspect the assignment through the protected fixture ledger.
Send execution commands to the packaged worker over its scoped gRPC port. -/

open Lean (toJson)
open Hydra Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (Command DispatchHandle Evidence Reply)
open Hydra.Controller.WarmPool.Postgres
open Hydra.Controller.WorkerDispatch (ScopedTransport)

private def claimant : UInt64 := 19

private def config (history : String) : Config :=
  ⟨history, String.ofList (List.replicate 64 'c'), "warm", #[⟨"cpu", 1⟩],
    String.ofList (List.replicate 64 'a'), #[claimant]⟩

private def check (condition : Bool) (reason : String) : IO Unit := do
  unless condition do throw (IO.userError reason)

private def handle (key : String) (evidence : Evidence) : IO DispatchHandle := do
  let some number := key.toNat? | throw (IO.userError "expected a request number")
  check (number < UInt64.size) "request number exceeds UInt64"
  let work ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"fixture", evidence.derivationPath, evidence.outputName, some evidence.outputPath,
      some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  return ⟨⟨number.toUInt64, 0⟩, ⟨7, claimant, 0, descriptor⟩⟩

private def call (host scope : String) (assignment : DispatchHandle)
    (command : Command) : IO Reply := do
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨host, 20070, 5000⟩
  let transport := ScopedTransport.viaGrpc (ScopedTransport.endpointCall endpoint)
  match ← transport.send scope assignment command with
  | .ok reply => pure reply
  | .error (.unobserved cause) => throw (IO.userError s!"worker {repr command}: {cause}")
  | .error _ => throw (IO.userError s!"worker declined {repr command}")

private def eventually (observe : IO Bool) (reason : String) : IO Unit := do
  for _ in [:120] do
    if ← observe then return
    IO.sleep 250
  throw (IO.userError reason)

private def held (pool : Managed.Pool) (assignment : DispatchHandle) : IO Unit := do
  check ((← pool.store.held) == #[(assignment.key, assignment.dispatch.assignment)])
    "expected the single exact held assignment"

private def receipt (pool : Managed.Pool) (assignment : DispatchHandle)
    (evidence : Evidence) : IO ByteArray := do
  let .terminal (.succeeded bytes) ← pool.store.read assignment.key
    | throw (IO.userError "no retained terminal success")
  let some result := NativeResult.read assignment bytes .named
    | throw (IO.userError "retained receipt does not belong to the exact assignment")
  check (result.result.evidence == evidence && result.encode == bytes) "retained evidence changed"
  pure bytes

private def execute (pool : Managed.Pool) (fleet : Config) (host : String)
    (assignment : DispatchHandle) (evidence : Evidence) (action uid : String) : IO Unit := do
  let key := assignment.key
  let dispatch := assignment.dispatch
  let rpc := call host fleet.scope assignment
  let admission := NamedAuthority.ManagedAdmission.Grpc.client ⟨host, 20070, 5000⟩
  let readLaunchable := fun actor occurrence =>
    admission.readLaunchableAt (fleet.route claimant) actor assignment occurrence
  let actor ← IO.ofExcept (WorkerInstance.parse uid)
  match action with
  | "grant" =>
    pool.store.reserve key
    let .grant (.recorded (.granted 0)) ←
        pool.store.grant key dispatch.operation ⟨claimant, none, dispatch.descriptor⟩
      | throw (IO.userError "unexpected grant response")
    held pool assignment
  | "start" =>
    held pool assignment
    check ((← rpc .bind) == .binding .bound) "the worker did not bind the exact assignment"
    check ((← rpc .start) == .start .started) "the admitted worker did not start"
    check ((← rpc .start) == .start .existing) "Start replay did not identify the original occurrence"
    let some journal := pool.journal.managed | throw (IO.userError "no managed launch journal")
    let some running ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "no retained claim for Start")
    check ((← pool.readInstance ⟨key, dispatch⟩ running.identity) == some actor &&
      running.quiescence.isNone) "Start lacked the admitted Pod UID and an unjoined occurrence"
    check ((← readLaunchable actor running.identity).isSome)
      "the serving Pod did not confirm its own pending execution occurrence"
    held pool assignment
  | "complete" =>
    eventually (return (← rpc .observe) ==
      .observation (some ⟨.active, some (.ok evidence)⟩)) "no joined observation for the real build"
    held pool assignment
    check ((← rpc (.complete evidence)) == .completion (.decided .committed))
      "guarded completion did not commit the receipt"
    let bytes ← receipt pool assignment evidence
    eventually (return (← pool.store.held).isEmpty) "the worker did not settle the original hold"
    let some journal := pool.journal.managed | throw (IO.userError "no managed launch journal")
    let some retired ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "settlement erased the claim")
    check ((← pool.readInstance ⟨key, dispatch⟩ retired.identity) == some actor && retired.quiescence.isSome)
      "settlement lacks the original Pod UID and joined occurrence"
    check (!(← pool.store.release key dispatch.assignment)) "released the original assignment again"
    IO.println (toJson (bytes.toList.map UInt8.toNat)).compress
  | "replay" =>
    let before ← receipt pool assignment evidence
    let remaining ← pool.store.held
    let some journal := pool.journal.managed | throw (IO.userError "no managed launch journal")
    let some retired ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "old claim is missing")
    check ((← pool.readInstance ⟨key, dispatch⟩ retired.identity) == some actor)
      "expected the retained occurrence of the previous Pod"
    check ((← readLaunchable actor retired.identity).isNone)
      "replacement returned launchable readback for the previous Pod"
    check ((← rpc (.complete evidence)) == .completion (.decided .alreadyCommitted))
      "replacement could not replay exact completion"
    check ((← rpc (.complete {evidence with outputName := "other"})) == .completion (.decided .conflict))
      "replacement accepted changed completion evidence"
    check ((← receipt pool assignment evidence) == before && (← pool.store.held) == remaining)
      "replay changed the receipt or held assignments"
    IO.println (toJson (before.toList.map UInt8.toNat)).compress
  | "reject-stale" =>
    held pool assignment
    check ((← pool.claimAt (fleet.route claimant) actor ⟨key, dispatch⟩ ⟨"obsolete-pod", "unstarted"⟩) ==
      .refused) "old Pod UID consumed the replacement permission"
    check ((← pool.journal.read ⟨key, dispatch⟩) == .unrecorded) "refused claim created a launch"
    held pool assignment
  | "retire-unused" =>
    check ((← pool.journal.retire ⟨key, dispatch⟩) == .unused) "missing unused retirement"
    check (← pool.store.release key dispatch.assignment) "the unused grant did not release"
    check (!(← pool.store.release key dispatch.assignment)) "released the unused assignment again"
  | _ => throw (IO.userError "unexpected fixture action")

def main (args : List String) : IO Unit := do
  let psql :: profile :: rest := args | throw (IO.userError "expected psql and its libpq service file")
  let tx := ((⟨"fleet", profile⟩ : Hydra.Sql.Postgres.ServiceTarget).connection psql).transaction
  match rest with
  | ["provision"] =>
    let fleet ← Managed.provision tx (config "")
    Hydra.Controller.ExecutorDirectory.Postgres.provision tx
      ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    IO.println fleet.history
  | [action, history, host, key, drv, out, uid] =>
    let fleet := config history
    let evidence : Evidence := ⟨drv, "out", out⟩
    if action == "reject-stale" then
      let actor ← IO.ofExcept (WorkerInstance.parse uid)
      let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨host, 20070, 5000⟩
      let verify := Grpc.RouteCheck.clientInstance endpoint (fleet.route claimant)
      let some current ← Managed.admitted tx fleet claimant
        | throw (IO.userError "missing replacement admission")
      check (current != actor && !(← verify actor) && (← verify current))
        "replacement did not distinguish the admitted UID from the obsolete worker"
    execute (← Managed.reopen tx fleet claimant) fleet host (← handle key evidence) evidence action uid
  | _ => throw (IO.userError "unexpected execution fixture arguments")
