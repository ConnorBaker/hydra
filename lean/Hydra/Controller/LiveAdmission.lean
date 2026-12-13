module

public import Hydra.Controller.AdmissionLoop
public import Hydra.Controller.JobsetRunRegistry
public import Hydra.Controller.Planning
public import Hydra.Controller.RealizationHandoff
import Std.Data.HashSet.Basic
import all Init.System.ST
import all Init.System.IO

/-!
Read durable registered work and charged holds from a reservation authority,
then submit first-grant offers through the existing admission loop. The
planner observes candidates. Its reply delegates no authority.
-/

namespace Hydra.Controller.LiveAdmission

open Hydra.Completion (Key ReservedStore)
open Hydra.Controller.GrantProposalJournal (Journal)
open Hydra.GrantProposal (Call)
open Hydra.Scheduler (Snapshot)

variable {OperationId Claimant Descriptor : Type}

/-- One eligible worker and the original arguments its grant would carry. -/
public structure Placement (OperationId Claimant Descriptor : Type) where
  /-- The alternative's identity within this work item. -/
  id : String
  /-- The worker identity understood by the placement policy. -/
  worker : String
  /-- The operation identity within the logical request generation. Reuse
  this identity only with the exact same grant request. -/
  operation : OperationId
  /-- The principal that can execute a granted placement. -/
  claimant : Claimant
  /-- The immutable description of work for this placement. -/
  descriptor : Descriptor

/-- Registered work and the placements currently offered for its first grant. -/
public structure Work (OperationId Claimant Descriptor : Type) where
  /-- The exact durable logical generation in the associated authority. -/
  key : Key
  /-- The work class visible to the planner. -/
  kind : Snapshot.Kind
  /-- The current compatible worker alternatives, in preference order. -/
  placements : Array (Placement OperationId Claimant Descriptor)

/-- Supply a fresh correlation identity and a finite view of offered work. -/
public structure Inventory (OperationId Claimant Descriptor : Type) where
  /-- Identity of this planning observation, scoped to the caller's planner. -/
  id : String
  /-- Current demand and eligible placements from the configured sources. -/
  work : Array (Work OperationId Claimant Descriptor)

/-- Read registered evaluation occurrences. The key mapping must identify
the same generation across readers and be disjoint from other allocations
in the receiving grant authority. The returned placements describe policy
eligibility at the observation. The admission authority checks again. -/
public def evaluations {Scope Trigger Request Binding : Type}
    (registry : JobsetRunRegistry.Registry Scope Trigger Request Binding) (scope : Scope)
    (key : Trigger → JobsetRunRegistry.Run Request Binding → Key)
    (placements : Trigger → JobsetRunRegistry.Run Request Binding →
      IO (Array (Placement OperationId Claimant Descriptor))) :
    IO (Array (Work OperationId Claimant Descriptor)) := do
  (← registry.inventory scope).mapM fun (trigger, run) => do
    return ⟨key trigger run, .evaluation, ← placements trigger run⟩

/-- Read registered realization intents, retaining the original completion keys
allocated by the registry. The caller uses current demand and evidence to
offer eligible placements for those keys. -/
public def realizations {Attempt Name Selection Evidence : Type}
    (registry : RealizationHandoff.Registry Attempt Name Selection Evidence)
    (placements : Hydra.Realization.Registration.Intent Attempt Name Selection Evidence →
      IO (Array (Placement OperationId Claimant Descriptor))) :
    IO (Array (Work OperationId Claimant Descriptor)) := do
  (← registry.observe).mapM fun (intent, key) => do
    return ⟨key, .realization, ← placements intent⟩

private def generation (key : Key) : UInt64 × UInt64 := (key.request, key.generation)

/-- The exact first-grant call of a registered placement. -/
public def Placement.firstCall (offer : Placement OperationId Claimant Descriptor) (key : Key) :
    Call OperationId Claimant Descriptor :=
  ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩

/-- A routing decision for each original grant call in one admission
scope. The caller must identify the intended executor from this call,
including any distinction between evaluation and realization. -/
public abbrev Routes (OperationId Claimant Descriptor : Type) :=
  Call OperationId Claimant Descriptor → Bool

/-- A failed observation offers no routes. Existing holds are read separately. -/
public def Routes.observe (routes : IO (Routes OperationId Claimant Descriptor)) :
    BaseIO (Routes OperationId Claimant Descriptor) := do
  return (← routes.toBaseIO).toOption.getD (fun _ => false)

/-- Check the route again before calling the existing authorization.
An unavailable route defers this exact call, including on pending retry. -/
public def Routes.guard (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor) :
    AdmissionLoop.Authorize OperationId Claimant Descriptor := fun call submit => do
  let ready ← Routes.observe routes
  if ready call then authorize call submit else return none

/-- The recheck uses only this observation. Failure or absence returns
a deferral in the state left by the reader. -/
public theorem Routes.guard_run (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (s : ST.Internal.Void IO.RealWorld) :
    Routes.guard routes authorize call submit s =
      match routes s with
      | .error _ u => .ok none u
      | .ok ready u => if ready call then authorize call submit u else .ok none u := by
  have obs : Routes.observe routes s =
      ⟨(routes.toBaseIO s).val.toOption.getD (fun _ => false), (routes.toBaseIO s).state⟩ := rfl
  change (if (Routes.observe routes s).val call then authorize call submit else pure none)
    (Routes.observe routes s).state = _
  rw [obs]
  cases h : routes s with
  | error => simp [EIO.toBaseIO, Except.toOption, h]; rfl
  | ok ready u => cases yes : ready call <;> simp [EIO.toBaseIO, Except.toOption, h, yes]; rfl

/-- A reported submission requires an affirmative observation for the
exact call and the original authorization on the same action. -/
public theorem Routes.guard_some_iff (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor)
    (call : Call OperationId Claimant Descriptor)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : ST.Internal.Void IO.RealWorld) :
    Routes.guard routes authorize call submit s = .ok (some result) t ↔
      ∃ ready u, routes s = .ok ready u ∧ ready call = true ∧
        authorize call submit u = .ok (some result) t := by
  rw [guard_run]
  cases routes s with
  | error => simp
  | ok ready u => cases yes : ready call <;> simp [yes]

/-- Filter the original alternatives before looking up further eligibility.
Distinct alternatives for one call share its route decision. -/
public def Work.routed (work : Work OperationId Claimant Descriptor)
    (available ready : Call OperationId Claimant Descriptor → Bool) :=
  work.placements.filter fun offer =>
    let request := offer.firstCall work.key
    available request && ready request

/-- The routing filter neither adds placements nor changes grant data. -/
public theorem Work.mem_routed_iff (work : Work OperationId Claimant Descriptor)
    (available ready : Call OperationId Claimant Descriptor → Bool)
    (offer : Placement OperationId Claimant Descriptor) :
    offer ∈ work.routed available ready ↔
      offer ∈ work.placements ∧ available (offer.firstCall work.key) = true ∧
        ready (offer.firstCall work.key) = true := by
  simp [routed]

/-- A planning capacity observation and the corresponding charges for an
original placement descriptor, in the supplied dimension order. -/
public structure CapacityView (Descriptor : Type) where
  /-- Named limits and charged load read for this planning observation. -/
  resources : Array Snapshot.Resource
  /-- Align this offered descriptor to those resource dimensions. -/
  charge : Descriptor → Except String (Array Nat)

private def unitCapacity (authority : ReservedStore OperationId Claimant Descriptor)
    (resource : String) (limit : Nat) : IO (CapacityView Descriptor) := do
  return ⟨#[⟨resource, limit, (← authority.held).size⟩], fun _ => .ok #[1]⟩

/-- Form a planning observation from the supplied capacity view and the
original offered descriptors. Consult eligibility only for unassigned work.
Skip unavailable offers, work with a pending
proposal, and work that already has an assignment or decision. These reads
are advisory and may come from different states. The grant checks current
capacity and assignment in its own transaction. -/
public def observeOffersUsing (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor)
    (capacity : IO (CapacityView Descriptor)) (inventory : Inventory OperationId Claimant Descriptor)
    (available : Call OperationId Claimant Descriptor → Bool := fun _ => true)
    (eligible : Option (Call OperationId Claimant Descriptor → IO Bool) := none)
    (ready : Call OperationId Claimant Descriptor → Bool := fun _ => true) :
    IO (Planning.Offers OperationId Claimant Descriptor) := do
  let view ← capacity
  let pending : Std.HashSet (UInt64 × UInt64) :=
    Std.HashSet.ofList ((← journal.pending).toList.map (generation ·.key))
  let mut requests : Array (Planning.OfferedRequest OperationId Claimant Descriptor) := #[]
  for work in inventory.work do
    if pending.contains (generation work.key) then continue
    let placements := work.routed available ready
    if placements.isEmpty then continue
    match ← authority.authority work.key with
    | .pending (some _) | .terminal .. => continue
    | .unknown | .pending none => pure ()
    let placements ← match eligible with
      | none => pure placements
      | some check => placements.filterM (fun offer => check (offer.firstCall work.key))
    if placements.isEmpty then continue
    let alternatives ← placements.mapM fun offer => do
      let charges ← IO.ofExcept (view.charge offer.descriptor)
      return (⟨⟨offer.id, offer.worker, charges⟩, offer.firstCall work.key, rfl⟩ :
        Planning.OfferedAlternative work.key OperationId Claimant Descriptor)
    requests := requests.push ⟨work.key, work.kind, alternatives⟩
  IO.ofExcept (Planning.Offers.capture inventory.id view.resources requests)

/-- Form a planning observation for the shared unit pool and its charged
holds, including unsettled superseded and resolved assignments. -/
public def observeOffers (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor)
    (resource : String) (limit : Nat) (inventory : Inventory OperationId Claimant Descriptor)
    (available : Call OperationId Claimant Descriptor → Bool := fun _ => true) :
    IO (Planning.Offers OperationId Claimant Descriptor) :=
  observeOffersUsing journal authority (unitCapacity authority resource limit) inventory available

/-- Reconcile at startup and after each supplied wake. Recover original
receipts before selecting new work. The authorization encloses preparation,
an idempotent reserve and the guarded grant. Until this action runs no
generation is reserved by this runner. The caller keeps eligibility and
authorization valid through commit, or uses an authority that checks them
there. After policy deferral without submission, reconsider the finite
inventory using the remaining offers and newly read holds. Each planning
batch has its own correlation identity and reads fresh routes and eligibility,
even on a replan over the same inventory. The route reader runs again before
authorization, including on pending retry. A fresh offer never requests
takeover of an existing assignment. -/
public def runUsing [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor) (authority : ReservedStore OperationId Claimant Descriptor)
    (capacity : IO (CapacityView Descriptor)) (inventory : IO (Inventory OperationId Claimant Descriptor))
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor) (waitNext : IO AdmissionLoop.Next)
    (observe : Array (AdmissionLoop.Observation OperationId Claimant Descriptor) → IO Unit)
    (observePlanning : Option (Planning.Observer OperationId Claimant Descriptor String) := none)
    (refine : Option (Planning.OfferedRefinement OperationId Claimant Descriptor) := none)
    (eligible : Option (IO (Call OperationId Claimant Descriptor → IO Bool)) := none)
    (routes : IO (Routes OperationId Claimant Descriptor) := pure fun _ => true) :
    IO AdmissionLoop.Exit := do
  let grantAfterReserve := { authority with grant := fun key operation request => do
    authority.reserve key
    authority.grant key operation request }
  AdmissionLoop.runPass journal grantAfterReserve (do
    let frame ← inventory
    if frame.id.trimAscii.isEmpty then throw (IO.userError "snapshot identifier is blank")
    let offersCount := frame.work.foldl (fun count work => count + work.placements.size) 0
    return ⟨offersCount + 1, fun batch unavailable declined => do
      let id := s!"{frame.id.length}/{frame.id}/{batch}"
      let eligible ← eligible.mapM (fun acquire => acquire)
      let ready ← Routes.observe routes
      let offers ← observeOffersUsing journal authority capacity { frame with id }
        (fun call => !unavailable call.key && !declined.contains call) eligible ready
      if batch != 0 && offers.snapshot.requests.isEmpty then return #[]
      match ← Planning.candidates offers planner observePlanning refine with
      | .ok calls => return calls
      | .error (.plannerIO cause) => throw cause
      | .error (.plannerRejected message) | .error (.invalidPlan message) =>
        throw (IO.userError message)
      | .error (.missingBinding id alternative) =>
        throw (IO.userError s!"no grant binding for {id}/{alternative}")⟩)
    (Routes.guard routes authorize) waitNext observe

/-- Reconcile work against the shared unit pool through the same exact
preparation, grant, and receipt recovery used by other capacity views. -/
public def run [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor) (authority : ReservedStore OperationId Claimant Descriptor)
    (resource : String) (limit : Nat) (inventory : IO (Inventory OperationId Claimant Descriptor))
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor) (waitNext : IO AdmissionLoop.Next)
    (observe : Array (AdmissionLoop.Observation OperationId Claimant Descriptor) → IO Unit)
    (observePlanning : Option (Planning.Observer OperationId Claimant Descriptor String) := none)
    (refine : Option (Planning.OfferedRefinement OperationId Claimant Descriptor) := none)
    (routes : IO (Routes OperationId Claimant Descriptor) := pure fun _ => true) :
    IO AdmissionLoop.Exit :=
  runUsing journal authority (unitCapacity authority resource limit) inventory planner authorize waitNext
    observe observePlanning refine (routes := routes)

end Hydra.Controller.LiveAdmission
