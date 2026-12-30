module

public import HydraNix.Direct
public import HydraDirect.Scheduler
public import HydraPlacementApi.Snapshot.Basic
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
  /-- The planner selected no offered placement. -/
  | deferred (system : String)
  /-- The placement snapshot could not be checked. -/
  | placementFailed (cause : IO.Error)
  /-- Cooperative cancellation was observed before dispatch. -/
  | cancelled
  /-- The selected worker call failed. Remote side effects may still have occurred. -/
  | workerFailed (worker : String) (cause : IO.Error)

/-- A realization observation that did not return a successful bundle. -/
public inductive Failure where
  /-- The configured dispatcher rejected the work or observed a terminal failure. -/
  | failed (message : String)
  /-- No terminal outcome was established. Any assigned work remains unsettled. -/
  | unconfirmed (message : String)

/-- The diagnostic associated with an unsuccessful observation. -/
public def Failure.message : Failure → String
  | .failed message | .unconfirmed message => message

/-- Choose from the exact offered placements in one observation. The pool
validates this advice and checks capacity again before issuing a call. -/
public abbrev Planner := Snapshot → IO (Except String Snapshot.Plan)

private structure State where
  running : Array Nat
  nextObservation : Nat := 0

/-- Shared accounting for the live calls issued through this handle. An
independent controller needs a shared capacity authority for a global quota. -/
public structure Pool where
  private mk ::
  private workers : Array Worker
  private planner : Option Planner
  private state : Std.Mutex State
  private changed : Std.Condvar

private def Pool.configure (workers : Array Worker) (planner : Option Planner) : IO Pool := do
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
  return ⟨workers, planner, ← Std.Mutex.new ⟨Array.replicate workers.size 0, 0⟩, ← Std.Condvar.new⟩

/-- Validate the worker configuration and start recording calls. Workers must
have distinct names and selectors, positive limits, and supported systems.
Configuration must avoid aliases that address the same physical worker. -/
public def Pool.openWith (workers : Array Worker) (planner : Planner) : IO Pool :=
  Pool.configure workers (some planner)

/-- Use local first fit, in the order of the validated worker inventory. -/
public def Pool.open (workers : Array Worker) : IO Pool :=
  Pool.configure workers none

private def Pool.resources (pool : Pool) (running : Array Nat) : Array Snapshot.Resource :=
  pool.workers.mapIdx fun index worker => ⟨worker.name, worker.slots, running[index]?.getD 0⟩

/-- Observe the request counts and limits currently recorded by this pool. -/
public def Pool.load (pool : Pool) : BaseIO (Array Snapshot.Resource) :=
  pool.state.atomically do return pool.resources (← get).running

/-- One request and its eligible worker positions in preference order. All workers,
including those ineligible for this system, contribute to the observed load. -/
public structure Offers where
  id : String
  request : String
  resources : Array Snapshot.Resource
  eligible : Array (Fin resources.size)

private def Pool.offers (pool : Pool) (system request : String) (state : State) : Offers :=
  let rs := pool.resources state.running
  let eligible := (Array.finRange rs.size).filter fun i : Fin rs.size =>
    have h : i.val < pool.workers.size := by simpa only [rs, resources, Array.size_mapIdx] using i.isLt
    pool.workers[i.val].systems.contains system
  ⟨s!"jobset-dispatch/{state.nextObservation}", request, rs, eligible⟩

@[inline] private def Offers.encode (o : Offers)
    (cost : Fin o.resources.size → Vector Nat o.resources.size) : Snapshot :=
  let alternatives := o.eligible.map fun i =>
    let name := o.resources[i].name
    (⟨name, name, (cost i).toArray⟩ : Snapshot.Alternative)
  ⟨o.id, o.resources, #[⟨o.request, .realization, alternatives⟩]⟩

/-- An advisory planner receives exact charges: one slot on the chosen worker only. -/
public def Offers.snapshot (o : Offers) : Snapshot :=
  o.encode fun i => (Vector.replicate o.resources.size 0).set i.val 1

/-- Check the same schema with one shared vector witnessing only the charge width.
Never send this vector to a planner or use it to price an offer. -/
public def Offers.firstFit (o : Offers) : Except String (Option String) := do
  let width := Vector.replicate o.resources.size 0
  (o.encode fun _ => width).check
  let free := o.eligible.find? fun i => o.resources[i].held < o.resources[i].limit
  return free.map fun i => o.resources[i].name

/-- The machine decision before reservation. Validate arbitrary advice against
exact offers; without advice, use their local first-fit interpretation. -/
public def Offers.choose (o : Offers) : Option Planner → IO (Option String)
  | none => IO.ofExcept o.firstFit
  | some planner => do
    let snapshot := o.snapshot
    let advice ← planner snapshot
    IO.ofExcept do
      let plan ← advice
      snapshot.validateFast plan
      return plan.selected[0]?.map (·.alternative.machine)

private def Pool.waitCapacity (pool : Pool) (system : String) : IO (Option State) :=
  pool.state.atomicallyOnce pool.changed (do
    if ← IO.checkCanceled then return true
    let state ← get
    return pool.workers.zipIdx.any fun (worker, index) =>
      worker.systems.contains system && state.running[index]?.any (· < worker.slots)) (do
    if ← IO.checkCanceled then return none
    let state ← get
    set { state with nextObservation := state.nextObservation + 1 }
    return some state)

private def Pool.charge (pool : Pool) (index limit : Nat) : BaseIO Bool := pool.state.atomically do
  if ← IO.checkCanceled then return false
  let state ← get
  unless state.running[index]?.any (· < limit) do return false
  set { state with running := state.running.modify index (· + 1) }
  return true

private inductive Acquisition where
  | cancelled
  | deferred
  | assigned (index : Nat) (worker : Worker)

private def Pool.acquire (pool : Pool) (system request : String) : IO Acquisition := do
  repeat
    let some observed ← pool.waitCapacity system | return .cancelled
    let some machine ← (pool.offers system request observed).choose pool.planner | return .deferred
    let some index := pool.workers.findIdx? (·.name == machine)
      | throw (IO.userError "placement selected an unknown realization worker")
    let some worker := pool.workers[index]?
      | throw (IO.userError "placement selected an invalid realization worker")
    if ← pool.charge index worker.slots then return .assigned index worker

private def Pool.release (pool : Pool) (index : Nat) : BaseIO Unit := do
  pool.state.atomically (modify fun state => { state with running := state.running.modify index Nat.pred })
  pool.changed.notifyAll

/-- The fixed inventory declares support, regardless of currently available capacity. -/
public def Pool.supports (pool : Pool) (system : String) : Bool :=
  pool.workers.any (·.systems.contains system)

/-- Observe compatible capacity and obtain advice before charging a slot.
A competing charge can require a new observation. The planner can defer.
Release local accounting when the call returns, including on failure. This
counts calls from this pool, while remote work may outlive a failed call. -/
public def Pool.run (pool : Pool) (system : String) (work : Worker → IO Value)
    (request : String := "selected-output") :
    BaseIO (Except Error (Observed Value)) := ExceptT.run do
  unless pool.supports system do
    throw (.noEligibleWorker system)
  let (index, worker) ← match ← (pool.acquire system request).toBaseIO with
    | .error cause => throw (.placementFailed cause)
    | .ok .cancelled => throw .cancelled
    | .ok .deferred => throw (.deferred system)
    | .ok (.assigned index worker) => pure (index, worker)
  let result ← (try (work worker).toBaseIO finally pool.release index : BaseIO _)
  match result with
  | .error cause => throw (.workerFailed worker.name cause)
  | .ok value => return ⟨worker.name, value⟩

/-- Stage the admitted job's derivation closure at the selected worker and
observe the requested output at that worker's store. Publishing at another
destination requires a separate transfer and destination observation. -/
public def Pool.realize (pool : Pool) (nix : System.FilePath) (origin : Nix.Client)
    (storeDir : System.FilePath) (job : Iets.Job) (output : String)
    (observer : Option Realization.Observer := none) :
    BaseIO (Except Error (Observed Realization.Bundle)) := ExceptT.run do
  let system ← match ← (Agent.requiredSystem nix origin storeDir job output).toBaseIO with
    | .error cause => throw (.requirementFailed cause)
    | .ok system => pure system
  ExceptT.mk (pool.run system (request := s!"{job.drvPath}^{output}") fun worker =>
    Agent.realizeFrom nix origin { origin with store := worker.store } storeDir job output observer)

private def Error.failure : Error → Failure
  | .requirementFailed cause | .placementFailed cause => .unconfirmed cause.toString
  | .noEligibleWorker system => .failed s!"no configured realization worker supports {system}"
  | .deferred system => .unconfirmed s!"the placement service deferred realization for {system}"
  | .cancelled => .unconfirmed "realization dispatch was cancelled"
  | .workerFailed worker cause => .unconfirmed s!"realization worker {worker}: {cause}"

/-- The realization callback for an already admitted jobset selection. A Nix
client error does not identify a terminal worker outcome. -/
public def Pool.dispatch {Id Key Provenance : Type*} (pool : Pool)
    (nix : System.FilePath) (origin : Nix.Client)
    (storeDir : System.FilePath) (observer : Option Realization.Observer)
    (admission : Scheduler.Admission Id Key Provenance) : IO (Except Failure Realization.Bundle) := do
  let observation ← pool.realize nix origin storeDir admission.job admission.selection.output observer
  return (observation.map (·.value)).mapError Error.failure

end Hydra.Controller.JobsetDispatch
