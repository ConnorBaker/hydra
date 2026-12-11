module

public import Hydra.Agent
public import Hydra.Scheduler
public import Hydra.Scheduler.Snapshot
import Std.Data.HashSet.Basic
import Std.Sync.Mutex

/-! Place selected job outputs on configured Nix workers. A shared pool accounts
for this controller's outstanding Nix calls. Each endpoint's supported systems
and the relationship between its selector and physical worker are operator
configuration. Nix enforces its own build requirements and trust policy. -/

namespace Hydra.Controller.JobsetDispatch

open Lean Hydra.Evaluator Hydra.Store
open Hydra.Scheduler (Snapshot)

/-- A configured realization endpoint and the call capacity given to it
by this controller. -/
public structure Worker where
  /-- The identifier used for placement and observation. -/
  name : String
  /-- A trusted Nix store selector interpreted by the configured Nix tools. -/
  store : String
  /-- Systems this endpoint is eligible to realize. -/
  systems : Array String
  /-- Maximum simultaneous calls submitted to this endpoint by one shared pool. -/
  slots : Nat
  deriving FromJson

/-- A successful call and the worker that supplied its observation. -/
public structure Observed (Value : Type) where
  /-- The configured worker identity selected by the placement rule. -/
  worker : String
  /-- The returned value, whose observations keep their own scope. -/
  value : Value

/-- Failures before or during one attempt to realize a selected job. -/
public inductive Error where
  /-- The origin did not supply usable derivation metadata. -/
  | requirementFailed (cause : IO.Error)
  /-- No configured worker supports the observed system. -/
  | noEligibleWorker (system : String)
  /-- The placement snapshot could not be checked. -/
  | placementFailed (cause : IO.Error)
  /-- Cooperative cancellation was observed before dispatch. -/
  | cancelled
  /-- The selected worker call failed. Remote side effects may still have occurred. -/
  | workerFailed (worker : String) (cause : IO.Error)

/-- Shared accounting for the live calls issued through this handle. An
independent controller needs a shared capacity authority for a global quota. -/
public structure Pool where
  private mk ::
  private workers : Array Worker
  private running : Std.Mutex (Array Nat)
  private changed : Std.Condvar

/-- Validate the worker configuration and start recording calls. Workers must
have distinct names and selectors, positive limits, and supported systems.
Configuration must avoid aliases that address the same physical worker. -/
public def Pool.open (workers : Array Worker) : IO Pool := do
  if workers.isEmpty then throw (IO.userError "configure at least one realization worker")
  let mut names : Std.HashSet String := {}
  let mut stores : Std.HashSet String := {}
  for worker in workers do
    if worker.name.trimAscii.isEmpty || worker.store.trimAscii.isEmpty || worker.slots == 0 ||
        worker.systems.isEmpty || worker.systems.any (·.trimAscii.isEmpty) then
      throw (IO.userError s!"invalid realization worker {repr worker.name}")
    if names.contains worker.name || stores.contains worker.store then
      throw (IO.userError s!"duplicate realization worker name or store for {repr worker.name}")
    names := names.insert worker.name
    stores := stores.insert worker.store
  return ⟨workers, ← Std.Mutex.new (Array.replicate workers.size 0), ← Std.Condvar.new⟩

private def Pool.resources (pool : Pool) (running : Array Nat) : Array Snapshot.Resource :=
  pool.workers.mapIdx fun index worker => ⟨worker.name, worker.slots, running[index]?.getD 0⟩

/-- Observe the request counts and limits currently recorded by this pool. -/
public def Pool.load (pool : Pool) : BaseIO (Array Snapshot.Resource) :=
  pool.running.atomically do return pool.resources (← get)

private def Pool.choose (pool : Pool) (system : String) (running : Array Nat) :
    IO (Option (Nat × Worker)) := do
  let alternatives := (pool.workers.mapIdx fun index worker =>
    if worker.systems.contains system then
      some (⟨worker.name, worker.name,
        pool.workers.mapIdx (fun dimension _ => if dimension = index then 1 else 0)⟩ :
        Snapshot.Alternative)
    else none).filterMap id
  let snapshot : Snapshot :=
    ⟨"jobset-dispatch", pool.resources running, #[⟨"selected-output", .realization, alternatives⟩]⟩
  let plan ← IO.ofExcept ((Snapshot.plan snapshot).mapError IO.userError)
  let some choice := plan.selected[0]? | return none
  let some index := pool.workers.findIdx? (·.name == choice.alternative.machine)
    | throw (IO.userError "placement selected an unknown realization worker")
  let some worker := pool.workers[index]?
    | throw (IO.userError "placement selected an invalid realization worker")
  return some (index, worker)

private def Pool.acquire (pool : Pool) (system : String) : IO (Option (Nat × Worker)) :=
  pool.running.atomicallyOnce pool.changed (do
    if ← IO.checkCanceled then return true
    return (← pool.choose system (← get)).isSome) (do
    if ← IO.checkCanceled then return none
    let some (index, worker) ← pool.choose system (← get)
      | throw (IO.userError "compatible realization capacity was lost during placement")
    modify (·.modify index (· + 1))
    return some (index, worker))

private def Pool.release (pool : Pool) (index : Nat) : BaseIO Unit := do
  pool.running.atomically (modify (·.modify index Nat.pred))
  pool.changed.notifyAll

/-- Wait for a compatible slot and run exactly one call. Release local
accounting when the call returns, including on failure. Cancellation is checked
before taking a slot and whenever a waiting caller wakes. This count concerns
calls from this pool, while a remote operation may outlive a failed call. -/
public def Pool.run (pool : Pool) (system : String) (work : Worker → IO Value) :
    BaseIO (Except Error (Observed Value)) := do
  unless pool.workers.any (·.systems.contains system) do
    return .error (.noEligibleWorker system)
  match ← (pool.acquire system).toBaseIO with
  | .error cause => return .error (.placementFailed cause)
  | .ok none => return .error .cancelled
  | .ok (some (index, worker)) =>
    let result ← try (work worker).toBaseIO finally pool.release index
    return match result with
    | .error cause => .error (.workerFailed worker.name cause)
    | .ok value => .ok ⟨worker.name, value⟩

/-- Stage the admitted job's derivation closure at the selected worker and
observe the requested output at that worker's store. Publishing at another
destination requires a separate transfer and destination observation. -/
public def Pool.realize (pool : Pool) (nix : System.FilePath) (origin : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output : String) :
    BaseIO (Except Error (Observed Realization.Bundle)) := do
  match ← (Agent.requiredSystem nix origin storeDir job output).toBaseIO with
  | .error cause => return .error (.requirementFailed cause)
  | .ok system =>
    pool.run system fun worker =>
      Agent.realizeFrom nix origin { origin with store := worker.store } storeDir job output

private def Error.toIO : Error → IO.Error
  | .requirementFailed cause | .placementFailed cause => cause
  | .noEligibleWorker system => IO.userError s!"no configured realization worker supports {system}"
  | .cancelled => IO.userError "realization dispatch was cancelled"
  | .workerFailed worker cause => IO.userError s!"realization worker {worker}: {cause}"

/-- The realization callback for an already admitted jobset selection. -/
public def Pool.dispatch {Id Key Provenance : Type*} (pool : Pool)
    (nix : System.FilePath) (origin : Nix.Client)
    (storeDir : System.FilePath) (admission : Scheduler.Admission Id Key Provenance) :
    IO Realization.Bundle := do
  match ← pool.realize nix origin storeDir admission.job admission.selection.output with
  | .ok realized => return realized.value
  | .error error => throw error.toIO

end Hydra.Controller.JobsetDispatch
