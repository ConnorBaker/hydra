module

public import HydraAdmission.AdmissionLoop
public import HydraAdmission.LiveAdmission.Placement
public import HydraRegistryApi.JobsetRunRegistry
public import HydraPlanning.Planning
public import HydraRegistryRealizationApi.RealizationRegistration
public import Std.Data.HashSet.Basic
import Std.Data.HashSet.Lemmas

/-!
Read durable registered work and charged holds from a reservation authority,
then submit first-grant offers through the existing admission loop. The
planner observes candidates. Its reply delegates no authority.
-/

public section

namespace Hydra.Controller.LiveAdmission

open Hydra.Completion (Key ReservedStore)

open Hydra.Controller.GrantProposalJournal (Journal)

open Hydra.GrantProposal (Call)

open Hydra.Scheduler (Snapshot)

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- Registered work and the placements currently offered for its first grant. -/
structure Work (OperationId Claimant Descriptor : Type) where
  /-- The exact durable logical generation in the associated authority. -/
  key : Key
  /-- The work class visible to the planner. -/
  kind : Snapshot.Kind
  /-- The current compatible worker alternatives, in preference order. -/
  placements : Array (Placement OperationId Claimant Descriptor)

/-- Supply a fresh correlation identity and a finite view of offered work. -/
structure Inventory (OperationId Claimant Descriptor : Type) where
  /-- Identity of this planning observation, scoped to the caller's planner. -/
  id : String
  /-- Current demand and eligible placements from the configured sources. -/
  work : Array (Work OperationId Claimant Descriptor)

/-- Read registered evaluation occurrences. The key mapping must identify
the same generation across readers and be disjoint from other allocations
in the receiving grant authority. The returned placements describe policy
eligibility at the observation. The admission authority checks again. -/
def evaluations {Scope Trigger Request Binding : Type}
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
def realizations {Attempt Name Selection Evidence : Type}
    (registry : RealizationHandoff.Registry Attempt Name Selection Evidence)
    (placements : Hydra.Realization.Registration.Intent Attempt Name Selection Evidence →
      IO (Array (Placement OperationId Claimant Descriptor))) :
    IO (Array (Work OperationId Claimant Descriptor)) := do
  (← registry.observe).mapM fun (intent, key) => do
    return ⟨key, .realization, ← placements intent⟩

/-- The exact first-grant call of a registered placement. -/
def Placement.firstCall (offer : Placement OperationId Claimant Descriptor) (key : Key) :
    Call OperationId Claimant Descriptor :=
  ⟨key, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩

section
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
  [Hashable OperationId] [Hashable Claimant] [Hashable Descriptor]

local instance : Hashable (Call OperationId Claimant Descriptor) :=
  ⟨fun c => hash (c.key, c.operation, c.request.claimant, c.request.expected, c.request.descriptor)⟩

/-- Share one lazy membership index per inventory. Index whole first calls,
not just operations: alternatives under duplicate keys must all survive. -/
def firstCalls (work : Array (Work OperationId Claimant Descriptor))
    (accept : Snapshot.Kind → Bool := fun _ => true) :
    Thunk (Std.HashSet (Call OperationId Claimant Descriptor)) := Thunk.mk fun _ =>
  work.foldl (init := ∅) fun calls row =>
    if accept row.kind then row.placements.foldl (fun s p => s.insert (p.firstCall row.key)) calls
    else calls

theorem firstCalls_eq (work : Array (Work OperationId Claimant Descriptor))
    (accept : Snapshot.Kind → Bool) (call : Call OperationId Claimant Descriptor) :
    (firstCalls work accept).get.contains call = work.any fun row => accept row.kind &&
      row.placements.any fun p => decide (p.firstCall row.key = call) := by
  let offered := (work.filter fun row => accept row.kind).flatMap fun row =>
    row.placements.map (·.firstCall row.key)
  have h := Std.HashSet.Equiv.contains_eq (m₁ := Std.HashSet.ofList offered.toList) (k := call)
    Std.HashSet.ofList_equiv_foldl
  simp only [offered, Array.foldl_toList, Array.foldl_flatMap, Array.foldl_map, Array.foldl_filter,
    Std.HashSet.contains_ofList, Array.contains_toList, Array.contains_flatMap, Array.contains_map,
    Array.any_filter, BEq.comm (a := call)] at h
  exact h.symm

/-- A takeover is never a first offer. Test this only *after* acquiring
an inventory: an unavailable source is not a negative enrollment answer. -/
@[inline] def offeredFirst (calls : Thunk (Std.HashSet (Call OperationId Claimant Descriptor)))
    (call : Call OperationId Claimant Descriptor) : Bool :=
  call.request.expected.isNone && calls.get.contains call

end

/-- A routing decision for each original grant call in one admission
scope. The caller must identify the intended executor from this call,
including any distinction between evaluation and realization. -/
abbrev Routes (OperationId Claimant Descriptor : Type) :=
  Call OperationId Claimant Descriptor → Bool

/-- A failed observation offers no routes. Existing holds are read separately. -/
def Routes.observe (routes : IO (Routes OperationId Claimant Descriptor)) :
    BaseIO (Routes OperationId Claimant Descriptor) := do
  return (← routes.toBaseIO).toOption.getD (fun _ => false)

/-- Check the route again before calling the existing authorization.
An unavailable route defers this exact call, including on pending retry. -/
def Routes.guard (routes : IO (Routes OperationId Claimant Descriptor))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor) :
    AdmissionLoop.Authorize OperationId Claimant Descriptor := fun call submit => do
  let ready ← Routes.observe routes
  if ready call then authorize call submit else return none

/-- Filter the original alternatives before looking up further eligibility.
Distinct alternatives for one call share its route decision. -/
def Work.routed (work : Work OperationId Claimant Descriptor)
    (available ready : Call OperationId Claimant Descriptor → Bool) :=
  work.placements.attach.filter fun offer =>
    let request := offer.val.firstCall work.key
    available request && ready request

/-- A planning capacity observation and the corresponding charges for an
original placement descriptor, in the supplied dimension order. -/
structure CapacityView (Descriptor : Type) where
  /-- Named limits and charged load read for this planning observation. -/
  resources : Array Snapshot.Resource
  /-- Align this offered descriptor to those resource dimensions. -/
  charge : Descriptor → Except String (Array Nat)

/-- A unit pool charges one slot per held assignment, irrespective of the descriptor. -/
def unitCapacity (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (resource : String) (limit : Nat) : IO (CapacityView Descriptor) := do
  return ⟨#[⟨resource, limit, (← authority.held).size⟩], fun _ => .ok #[1]⟩

/-- Form a planning observation from the supplied capacity view and the
original offered descriptors. Consult eligibility only for unassigned work.
Skip unavailable offers, work with a pending
proposal, and work that already has an assignment or decision. These reads
are advisory and may come from different states. The grant checks current
capacity and assignment in its own transaction. -/
def observeOffersUsing (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (capacity : IO (CapacityView Descriptor)) (inventory : Inventory OperationId Claimant Descriptor)
    (available : Call OperationId Claimant Descriptor → Bool := fun _ => true)
    (eligible : Option (Call OperationId Claimant Descriptor → IO Bool) := none)
    (ready : Call OperationId Claimant Descriptor → Bool := fun _ => true) :
    IO (Planning.Offers OperationId Claimant Descriptor) := do
  let view ← capacity
  let pending : Std.HashSet Key := (← journal.pending).foldl (fun m call => m.insert call.key) ∅
  let mut requests : Array (Planning.OfferedRequest OperationId Claimant Descriptor) := #[]
  for row in inventory.work.attach do
    let work := row.val
    if pending.contains work.key then continue
    let placements := work.routed available ready
    if placements.isEmpty then continue
    match ← authority.authority work.key with
    | .pending (some _) | .terminal .. => continue
    | .unknown | .pending none => pure ()
    let placements ← match eligible with
      | none => pure placements
      | some check => placements.filterM (fun offer => check (offer.val.firstCall work.key))
    if placements.isEmpty then continue
    let alternatives ← placements.mapM fun offer => do
      let offer := offer.val
      let charges ← IO.ofExcept (view.charge offer.descriptor)
      return (⟨⟨offer.id, offer.worker, charges⟩, offer.firstCall work.key, rfl⟩ :
        Planning.OfferedAlternative work.key OperationId Claimant Descriptor)
    requests := requests.push { key := work.key, kind := work.kind, alternatives }
  IO.ofExcept (Planning.Offers.capture inventory.id view.resources requests)

/-- Exact first calls from one inventory. Replanning refreshes capacity,
routing and eligibility but cannot add a placement to the source rows. -/
def Inventory.batch (frame : Inventory OperationId Claimant Descriptor)
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (capacity : IO (CapacityView Descriptor)) (planner : Snapshot → IO (Except String Snapshot.Plan))
    (observe : Option (Planning.Observer OperationId Claimant Descriptor String))
    (refine : Option (Planning.OfferedRefinement OperationId Claimant Descriptor))
    (eligible : Option (IO (Call OperationId Claimant Descriptor → IO Bool)))
    (routes : IO (Routes OperationId Claimant Descriptor))
    (batch : Nat) (available : Call OperationId Claimant Descriptor → Bool) :
    IO (Array (Call OperationId Claimant Descriptor)) := do
  let id := s!"{frame.id.length}/{frame.id}/{batch}"
  let eligible ← eligible.mapM (fun acquire => acquire)
  let ready ← Routes.observe routes
  let offers ← observeOffersUsing journal authority capacity { frame with id } available eligible ready
  if batch != 0 && offers.snapshot.requests.isEmpty then return #[]
  match ← Planning.candidates offers planner observe refine with
  | .ok calls => return calls
  | .error (.plannerIO cause) => throw cause
  | .error (.plannerRejected message) | .error (.invalidPlan message) =>
    throw (IO.userError message)
  | .error (.missingBinding id alternative) =>
    throw (IO.userError s!"no grant binding for {id}/{alternative}")

/-- Reconcile at startup and after each supplied wake. Recover original
receipts before selecting new work. The authorization encloses preparation,
an idempotent reserve and the guarded grant. Until this action runs no
generation is reserved by this runner. The caller keeps eligibility and
authorization valid through commit, or uses an authority that checks them
there. Reconsider the remaining offers against newly read holds after a
policy deferral or an authorization error. In the latter case exclude the
whole uncertain generation for this pass. Each planning batch has its own
correlation identity and reads fresh routes and eligibility,
even on a replan over the same inventory. The route reader runs again before
authorization, including on pending retry. A fresh offer never requests
takeover of an existing assignment. Only `Inventory.batch` supplies fresh
calls to `authorizeSelected`. Pending retries can outlive that capture and
always go through the full `authorize` policy. -/
def runUsing [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor) (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (capacity : IO (CapacityView Descriptor)) (inventory : IO (Inventory OperationId Claimant Descriptor))
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (authorize : AdmissionLoop.Authorize OperationId Claimant Descriptor) (waitNext : IO AdmissionLoop.Next)
    (observe : Array (AdmissionLoop.Observation OperationId Claimant Descriptor) → IO Unit)
    (observePlanning : Option (Planning.Observer OperationId Claimant Descriptor String) := none)
    (refine : Option (Planning.OfferedRefinement OperationId Claimant Descriptor) := none)
    (eligible : Option (IO (Call OperationId Claimant Descriptor → IO Bool)) := none)
    (routes : IO (Routes OperationId Claimant Descriptor) := pure fun _ => true)
    (authorizeSelected : AdmissionLoop.Authorize OperationId Claimant Descriptor := authorize) :
    IO AdmissionLoop.Exit := do
  let grantAfterReserve := { authority with grant := fun key operation request => do
    authority.reserve key
    authority.grant key operation request }
  AdmissionLoop.runPass journal grantAfterReserve (do
    let frame ← inventory
    if frame.id.trimAscii.isEmpty then throw (IO.userError "snapshot identifier is blank")
    let count := frame.work.foldl (fun n work => n + work.placements.size) 0
    return ⟨count + 1, frame.batch journal authority capacity planner observePlanning refine eligible routes⟩)
    (Routes.guard routes authorize) waitNext observe (Routes.guard routes authorizeSelected)

/-- Reconcile work against the shared unit pool through the same exact
preparation, grant, and receipt recovery used by other capacity views. -/
def run [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor) (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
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
