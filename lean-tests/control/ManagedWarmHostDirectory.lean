import HydraQueue.Directory.ExecutorDirectory
import HydraDirectoryPostgres.ExecutorDirectory
import HydraElasticityPostgres.Managed
import HydraSqlPostgres.Service
import HydraCompletionApi.ResourceReservation.Json
import Lean.Data.Json
import HydraQueueLaws.Directory.ExecutorDirectory

/-! Directory callback for the managed warm stock guest. The driver verifies
the systemd instance and Service endpoint before allowing each comparison.
Project the original named call through each snapshot independently of Start. -/

open Hydra.Controller.ExecutorDirectory
open Hydra.Controller.WarmPool.Postgres
open Lean (FromJson Json fromJson?)

private structure Worker where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array Hydra.Completion.ResourceReservation.Limit
  claimants : Array UInt64
  claimant : UInt64
  port : Nat
  deriving FromJson

private def require (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw (IO.userError reason)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

-- The stock driver grants one named realization. After settlement dispatch
-- disappears, but the receipt still authenticates the original proposal.
private def original (pool : Managed.Pool) (claimant : UInt64) (save : System.FilePath)
    (initial : Bool) : IO Call := do
  let key : Hydra.Completion.Key := ⟨9223372036854775808, 1⟩
  if initial then
    let some d ← pool.store.dispatch key | throw (IO.userError "missing pending stock dispatch")
    require (d.claimant == claimant && d.operation == 3 &&
      (← pool.journal.read key d) == .unrecorded) "unexpected or already claimed stock dispatch"
    IO.FS.writeFile save d.descriptor
  else
    let .terminal (.succeeded _) ← pool.store.read key | throw (IO.userError "missing stock completion")
    require (← pool.store.held).isEmpty "stock charge still held"
  let call : Call := ⟨key, 3, ⟨claimant, none, ← IO.FS.readFile save⟩⟩
  let some (.recorded (.granted _)) ← pool.store.lookupGrantReceipt key call.operation call.request
    | throw (IO.userError "stock grant receipt mismatch")
  return call

private def change (provider : Provider Address) (id : Identity) (address : Address)
    (worker : Hydra.Agent.WorkerInstance) (phase : String) (call : Call) : IO Nat := do
  let role := Role.realization call.request.claimant
  let routes := fun (s : Snapshot Address) (actor : Hydra.Agent.WorkerInstance) =>
    s.routes id (fun r e => decide (r = role ∧ e.route = address ∧ e.worker = actor)) call
  let prior ← provider.read
  let revision := prior.revision role
  let draining := phase == "drain"
  match phase, prior.lookup role with
  | "register", none =>
    require (revision == 0 && !routes prior worker) "expected an empty role"
  | "drain", some e =>
    require (revision == 1 && e.worker == worker && routes prior worker) "expected original active route"
  | "replace", some e =>
    require (revision == 2 && e.worker != worker && e.draining && decide (e.route = address) &&
      !routes prior e.worker) "expected original drained route"
    require (!(← provider.update id role 1 (.register e.worker address))) "stale registration accepted"
  | _, _ => throw (IO.userError "unexpected directory transition")
  let update := if draining then Change.drain else .register worker address
  require (← provider.update id role revision update) "directory comparison failed"
  let current ← provider.read
  let some entry := current.lookup role | throw (IO.userError "missing registered route")
  require (current.revision role == revision + 1 && entry.worker == worker &&
    decide (entry.route = address) && entry.draining == draining &&
    routes current worker == !draining) "unexpected named route after directory comparison"
  if let some old := prior.lookup role then
    require (!routes current old.worker) "old instance still eligible"
  return current.revision role

def main : List String → IO Unit
  | [psql, phase, file, host, actor] => do
    let c : Worker ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind fromJson?)
    let worker ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actor)
    let tx := (c.postgres.connection psql).transaction
    let pool ← Managed.reopen tx
      ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩ c.claimant
    let some dir := (System.FilePath.mk file).parent | throw (IO.userError "expected stock state directory")
    let call ← original pool c.claimant (dir / "stock-descriptor") (phase == "register")
    let id : Identity := ⟨"hydra_resource_reserved", c.wireHistory, c.scope⟩
    if phase == "register" then Postgres.provision tx id
    let revision ← change (← Postgres.openWith tx id) id ⟨host, c.port⟩ worker phase call
    IO.FS.writeFile (dir / s!"{phase}.observed") s!"{revision} {worker.text}"
  | _ => throw (IO.userError "expected psql, phase, worker config, Service address and invocation")
