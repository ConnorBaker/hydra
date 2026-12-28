module

public import HydraCompletionApi.Reservation
public import HydraCompletionApi.ResourceReservation
public import HydraFoundation.Distinct

/-!
# Expressive blocking reasons for reservation and named-capacity admission

Rather than returning only a Boolean rejection, `State.diagnose` returns every
structural, authorization, eligibility, and per-resource capacity reason why a
proposed placement cannot currently be reserved. `diagnoseNamedDemand` does the
same for concrete `ResourceReservation.Load` / `Charge` arrays.
-/

namespace Hydra.Reservation

/-- Structured explanation of why a reservation proposal is blocked. -/
public inductive BlockingReason (Allocation Resource Quantity : Type*) where
  /-- The proposal lists at least one allocation identity more than once. -/
  | duplicateAllocations
  /-- At least one requested allocation is already in `state.held`. -/
  | alreadyHeld (conflicts : Finset Allocation)
  /-- The authorization policy declined the proposal at this state. -/
  | unauthorized
  /-- The eligibility policy declined the proposal at this state. -/
  | ineligible
  /-- The combined load on `resource` would exceed `limit`. -/
  | capacityExceeded (resource : Resource) (heldLoad proposedLoad limit : Quantity)
  deriving DecidableEq

namespace State

variable {Allocation Context Claim Resource Quantity : Type*}
variable [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)
variable [DecidableLE Quantity] [DecidableRel authorized] [DecidableRel eligible]

/-- Collect every active blocking reason across structural, policy, and the
supplied finite list of resource dimensions. -/
@[expose] public def diagnose (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    List (BlockingReason Allocation Resource Quantity) :=
  let conflicts := state.held ∩ proposal.allocations.toFinset
  let combined := state.held ∪ proposal.allocations.toFinset
  let structural : List (BlockingReason Allocation Resource Quantity) :=
    (if proposal.allocations.Nodup then [] else [.duplicateAllocations]) ++
    (if conflicts.Nonempty then [.alreadyHeld conflicts] else []) ++
    (if authorized state proposal then [] else [.unauthorized]) ++
    (if eligible state proposal then [] else [.ineligible])
  let capacity : List (BlockingReason Allocation Resource Quantity) :=
    resources.filterMap fun r =>
      let lim := limit state.context r
      let total := Capacity.load (charge state.context) combined r
      if total ≤ lim then none
      else some (.capacityExceeded r (Capacity.load (charge state.context) state.held r) total lim)
  structural ++ capacity

private theorem mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim)
    (reason : BlockingReason Allocation Resource Quantity) :
    reason ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      (reason = .duplicateAllocations ∧ ¬ proposal.allocations.Nodup) ∨
      (reason = .alreadyHeld (state.held ∩ proposal.allocations.toFinset) ∧
        (state.held ∩ proposal.allocations.toFinset).Nonempty) ∨
      (reason = .unauthorized ∧ ¬ authorized state proposal) ∨
      (reason = .ineligible ∧ ¬ eligible state proposal) ∨
      ∃ r ∈ resources,
        ¬ Capacity.load (charge state.context) (state.held ∪ proposal.allocations.toFinset) r ≤
          limit state.context r ∧
        BlockingReason.capacityExceeded r
          (Capacity.load (charge state.context) state.held r)
          (Capacity.load (charge state.context) (state.held ∪ proposal.allocations.toFinset) r)
          (limit state.context r) = reason := by
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq]
  by_cases h1 : proposal.allocations.Nodup <;>
    by_cases h2 : (state.held ∩ proposal.allocations.toFinset).Nonempty <;>
    by_cases h3 : authorized state proposal <;>
    by_cases h4 : eligible state proposal <;>
    simp [h1, h2, h3, h4, or_assoc]

/-- `duplicateAllocations` is reported iff the proposal contains duplicates. -/
public theorem duplicateAllocations_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .duplicateAllocations ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ proposal.allocations.Nodup := by
  simp [mem_diagnose_iff]

/-- `alreadyHeld` is reported iff the proposal overlaps `state.held`. -/
public theorem alreadyHeld_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim)
    (conflicts : Finset Allocation) :
    .alreadyHeld conflicts ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      conflicts = state.held ∩ proposal.allocations.toFinset ∧ conflicts.Nonempty := by
  rw [mem_diagnose_iff]; simp only [reduceCtorEq, false_and, false_or, or_false,
    BlockingReason.alreadyHeld.injEq, and_false, exists_false]
  exact ⟨fun ⟨h, hne⟩ => ⟨h, h ▸ hne⟩, fun ⟨h, hne⟩ => ⟨h, h ▸ hne⟩⟩

/-- `unauthorized` is reported iff authorization fails. -/
public theorem unauthorized_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .unauthorized ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ authorized state proposal := by
  simp [mem_diagnose_iff]

/-- `ineligible` is reported iff eligibility fails. -/
public theorem ineligible_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .ineligible ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ eligible state proposal := by
  simp [mem_diagnose_iff]

/-- A resource overload is reported iff the combined load exceeds its limit. -/
public theorem capacityExceeded_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim)
    (r : Resource) (heldLoad proposedLoad lim : Quantity) :
    .capacityExceeded r heldLoad proposedLoad lim ∈
        state.diagnose limit charge authorized eligible resources proposal ↔
      r ∈ resources ∧
      heldLoad = Capacity.load (charge state.context) state.held r ∧
      proposedLoad = Capacity.load (charge state.context)
        (state.held ∪ proposal.allocations.toFinset) r ∧
      lim = limit state.context r ∧
      ¬ (proposedLoad ≤ lim) := by
  rw [mem_diagnose_iff]
  simp only [reduceCtorEq, false_and, false_or, BlockingReason.capacityExceeded.injEq]
  constructor
  · rintro ⟨_, hr, hnot, rfl, rfl, rfl, rfl⟩; exact ⟨hr, rfl, rfl, rfl, hnot⟩
  · rintro ⟨hr, rfl, rfl, rfl, hnot⟩; exact ⟨r, hr, hnot, rfl, rfl, rfl, rfl⟩

/-- Diagnostics are empty exactly when the proposal is admissible, provided
`resources` covers every resource dimension. -/
public theorem diagnose_isEmpty_iff_admissible (resources : List Resource)
    (covers : ∀ r : Resource, r ∈ resources)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    (state.diagnose limit charge authorized eligible resources proposal).isEmpty = true ↔
      state.admissible limit charge authorized eligible proposal := by
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hempty
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; exact hempty _ ((duplicateAllocations_mem_diagnose_iff ..).mpr h)
    · rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra h
      exact hempty _ ((alreadyHeld_mem_diagnose_iff ..).mpr ⟨rfl, Finset.ne_empty_iff_nonempty.mp h⟩)
    · by_contra h; exact hempty _ ((unauthorized_mem_diagnose_iff ..).mpr h)
    · by_contra h; exact hempty _ ((ineligible_mem_diagnose_iff ..).mpr h)
    · intro r; by_contra h
      exact hempty _ ((capacityExceeded_mem_diagnose_iff ..).mpr ⟨covers r, rfl, rfl, rfl, h⟩)
  · rintro ⟨hnodup, hdisj, hauth, helig, hcap⟩ reason hmem
    have hnoConf : ¬ (state.held ∩ proposal.allocations.toFinset).Nonempty := by
      simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
    rw [mem_diagnose_iff] at hmem
    simp only [hnodup, hnoConf, hauth, helig, not_true_eq_false, and_false, false_or] at hmem
    obtain ⟨r, _, hnot, _⟩ := hmem
    exact hnot (hcap r)

/-- `reserve` succeeds iff `diagnose` emits no blocking reasons. -/
public theorem reserve_succeeds_iff_diagnose_isEmpty [Fintype Resource]
    (resources : List Resource) (covers : ∀ r : Resource, r ∈ resources)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    (state.reserve limit charge authorized eligible proposal).1 = true ↔
      (state.diagnose limit charge authorized eligible resources proposal).isEmpty = true := by
  rw [reserve_succeeds_iff, diagnose_isEmpty_iff_admissible limit charge authorized eligible resources covers]

end State

end Hydra.Reservation

namespace Hydra.Completion.ResourceReservation

/-- Structured blocking reason for a named-capacity demand against a committed
`Load` snapshot. -/
public inductive NamedBlockingReason where
  /-- The requested resource name is not configured in the pool snapshot. -/
  | unknownResource (name : String) (requested : Nat)
  /-- The pool has no remaining capacity in this dimension (`held ≥ limit`) and
  additional units were requested (`requested > 0`). -/
  | poolSaturated (name : String) (limit : Nat)
  /-- Some headroom remains (`held < limit`), but `held + requested > limit`. -/
  | insufficientHeadroom (name : String) (held requested limit : Nat)
  deriving DecidableEq, Repr

/-- Whether a single named charge fits within the supplied snapshot. -/
@[expose] public def chargeFits (loads : Array Load) (c : Charge) : Prop :=
  ∃ l ∈ loads, l.name = c.name ∧ l.held + c.units ≤ l.limit

/-- Test one charge against its first matching load, if any. -/
@[expose] public def Charge.blockedBy (c : Charge) : Option Load → Option NamedBlockingReason
  | none => some (.unknownResource c.name c.units)
  | some l =>
    if l.held + c.units ≤ l.limit then none
    else if l.held ≥ l.limit then some (.poolSaturated l.name l.limit)
    else some (.insufficientHeadroom l.name l.held c.units l.limit)

/-- Diagnose every named demand entry that cannot be satisfied by `loads`. -/
@[expose] public def diagnoseNamedDemand (loads : Array Load) (demand : Array Charge) :
    Array NamedBlockingReason :=
  let byName := loads.lookupByKey Load.name demand.size
  demand.filterMap fun c => c.blockedBy (byName.get c.name)

/-- Even malformed snapshots use the first matching load, in demand order. -/
public theorem diagnoseNamedDemand_eq (loads : Array Load) (demand : Array Charge) :
    diagnoseNamedDemand loads demand =
      demand.filterMap (fun c => c.blockedBy (loads.find? (·.name == c.name))) := by
  simp only [diagnoseNamedDemand, Array.lookupByKey_eq]

/-- Diagnostics are empty iff every requested charge matches a configured load
with sufficient remaining capacity (assuming unique load names). -/
public theorem diagnoseNamedDemand_isEmpty_iff (loads : Array Load) (demand : Array Charge)
    (uniqueNames : ∀ l₁ ∈ loads, ∀ l₂ ∈ loads, l₁.name = l₂.name → l₁ = l₂) :
    (diagnoseNamedDemand loads demand).isEmpty = true ↔ ∀ c ∈ demand, chargeFits loads c := by
  rw [diagnoseNamedDemand_eq, Array.isEmpty_iff, Array.filterMap_eq_empty_iff]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  cases h : loads.find? (·.name == c.name) with
  | none =>
    simp only [Array.find?_eq_none, beq_iff_eq] at h
    exact iff_of_false (by simp [Charge.blockedBy]) (fun ⟨l, hl, eq, _⟩ => h l hl eq)
  | some l =>
    have mem := Array.mem_of_find?_eq_some h
    have name : l.name = c.name := by simpa using Array.find?_some h
    have fits : c.blockedBy (some l) = none ↔ l.held + c.units ≤ l.limit := by
      simp only [Charge.blockedBy]; split_ifs <;> simp_all
    rw [fits]
    exact ⟨fun fit => ⟨l, mem, name, fit⟩, fun ⟨x, hx, eq, fit⟩ =>
      uniqueNames x hx l mem (eq.trans name.symm) ▸ fit⟩

end Hydra.Completion.ResourceReservation
