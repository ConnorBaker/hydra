module

public import HydraCompletionApi.Reservation
public import HydraCompletionApi.ResourceReservation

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

/-- `duplicateAllocations` is reported iff the proposal contains duplicates. -/
public theorem duplicateAllocations_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .duplicateAllocations ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ proposal.allocations.Nodup := by
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq, reduceCtorEq, and_false, exists_false, or_false]
  by_cases hnodup : proposal.allocations.Nodup <;>
    by_cases hconf : (state.held ∩ proposal.allocations.toFinset).Nonempty <;>
    by_cases hauth : authorized state proposal <;>
    by_cases helig : eligible state proposal <;>
    simp [hnodup, hconf, hauth, helig]

/-- `alreadyHeld` is reported iff the proposal overlaps `state.held`. -/
public theorem alreadyHeld_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim)
    (conflicts : Finset Allocation) :
    .alreadyHeld conflicts ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      conflicts = state.held ∩ proposal.allocations.toFinset ∧ conflicts.Nonempty := by
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq, reduceCtorEq, and_false, exists_false, or_false]
  have h1 : BlockingReason.alreadyHeld conflicts ∉
      (if proposal.allocations.Nodup then ([] : List (BlockingReason Allocation Resource Quantity))
       else [.duplicateAllocations]) := by
    by_cases h : proposal.allocations.Nodup <;> simp [h]
  have h3 : BlockingReason.alreadyHeld conflicts ∉
      (if authorized state proposal then ([] : List (BlockingReason Allocation Resource Quantity))
       else [.unauthorized]) := by
    by_cases h : authorized state proposal <;> simp [h]
  have h4 : BlockingReason.alreadyHeld conflicts ∉
      (if eligible state proposal then ([] : List (BlockingReason Allocation Resource Quantity))
       else [.ineligible]) := by
    by_cases h : eligible state proposal <;> simp [h]
  simp only [h1, h3, h4, false_or, or_false]
  by_cases h2 : (state.held ∩ proposal.allocations.toFinset).Nonempty
  · simp only [h2, ite_true, List.mem_singleton, BlockingReason.alreadyHeld.injEq]
    exact ⟨fun heq => ⟨heq, heq ▸ h2⟩, fun h => h.1⟩
  · simp only [h2, ite_false, List.not_mem_nil, false_iff]
    rintro ⟨heq, hne⟩
    exact h2 (heq ▸ hne)

/-- `unauthorized` is reported iff authorization fails. -/
public theorem unauthorized_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .unauthorized ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ authorized state proposal := by
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq, reduceCtorEq, and_false, exists_false, or_false]
  by_cases hnodup : proposal.allocations.Nodup <;>
    by_cases hconf : (state.held ∩ proposal.allocations.toFinset).Nonempty <;>
    by_cases hauth : authorized state proposal <;>
    by_cases helig : eligible state proposal <;>
    simp [hnodup, hconf, hauth, helig]

/-- `ineligible` is reported iff eligibility fails. -/
public theorem ineligible_mem_diagnose_iff (resources : List Resource)
    (state : State Allocation Context) (proposal : Proposal Allocation Claim) :
    .ineligible ∈ state.diagnose limit charge authorized eligible resources proposal ↔
      ¬ eligible state proposal := by
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq, reduceCtorEq, and_false, exists_false, or_false]
  by_cases hnodup : proposal.allocations.Nodup <;>
    by_cases hconf : (state.held ∩ proposal.allocations.toFinset).Nonempty <;>
    by_cases hauth : authorized state proposal <;>
    by_cases helig : eligible state proposal <;>
    simp [hnodup, hconf, hauth, helig]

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
  unfold diagnose
  simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
    Option.some.injEq]
  by_cases h1 : proposal.allocations.Nodup <;>
    by_cases h2 : (state.held ∩ proposal.allocations.toFinset).Nonempty <;>
    by_cases h3 : authorized state proposal <;>
    by_cases h4 : eligible state proposal <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, List.not_mem_nil, List.mem_singleton,
      reduceCtorEq, false_or, or_false]
  all_goals
    constructor
    · rintro ⟨r', hr', hnot, hinj⟩
      cases hinj
      exact ⟨hr', rfl, rfl, rfl, hnot⟩
    · rintro ⟨hr, rfl, rfl, rfl, hnot⟩
      exact ⟨r, hr, hnot, rfl⟩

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
    · by_contra h
      exact hempty _ ((duplicateAllocations_mem_diagnose_iff ..).mpr h)
    · rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra h
      have hne : (state.held ∩ proposal.allocations.toFinset).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp h
      exact hempty _ ((alreadyHeld_mem_diagnose_iff ..).mpr ⟨rfl, hne⟩)
    · by_contra h
      exact hempty _ ((unauthorized_mem_diagnose_iff ..).mpr h)
    · by_contra h
      exact hempty _ ((ineligible_mem_diagnose_iff ..).mpr h)
    · intro r
      by_contra h
      exact hempty _ ((capacityExceeded_mem_diagnose_iff ..).mpr ⟨covers r, rfl, rfl, rfl, h⟩)
  · rintro ⟨hnodup, hdisj, hauth, helig, hcap⟩ reason hmem
    unfold diagnose at hmem
    simp only [List.mem_append, List.mem_filterMap, Option.ite_none_left_eq_some,
      Option.some.injEq] at hmem
    have hnoConf : ¬ (state.held ∩ proposal.allocations.toFinset).Nonempty := by
      rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      simp [hdisj]
    simp only [hnodup, hnoConf, hauth, helig, ite_true, ite_false,
      List.not_mem_nil, false_or] at hmem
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

/-- Diagnose every named demand entry that cannot be satisfied by `loads`. -/
@[expose] public def diagnoseNamedDemand (loads : Array Load) (demand : Array Charge) :
    Array NamedBlockingReason :=
  demand.filterMap fun c =>
    match loads.find? (fun l => l.name == c.name) with
    | none => some (.unknownResource c.name c.units)
    | some l =>
      if l.held + c.units ≤ l.limit then none
      else if l.held ≥ l.limit then some (.poolSaturated l.name l.limit)
      else some (.insufficientHeadroom l.name l.held c.units l.limit)

/-- Diagnostics are empty iff every requested charge matches a configured load
with sufficient remaining capacity (assuming unique load names). -/
public theorem diagnoseNamedDemand_isEmpty_iff (loads : Array Load) (demand : Array Charge)
    (uniqueNames : ∀ l₁ ∈ loads, ∀ l₂ ∈ loads, l₁.name = l₂.name → l₁ = l₂) :
    (diagnoseNamedDemand loads demand).isEmpty = true ↔ ∀ c ∈ demand, chargeFits loads c := by
  rw [Array.isEmpty_iff]
  have : (diagnoseNamedDemand loads demand = #[]) ↔
      (diagnoseNamedDemand loads demand).toList = [] := by
    constructor
    · intro h; simp [h]
    · intro h; exact Array.toList_eq_nil_iff.mp h
  rw [this]
  unfold diagnoseNamedDemand
  rw [Array.toList_filterMap, List.eq_nil_iff_forall_not_mem]
  simp only [List.mem_filterMap, Array.mem_toList_iff]
  constructor
  · intro hempty c hc
    cases hfind : loads.find? (fun l => l.name == c.name) with
    | none =>
      exfalso
      exact hempty (.unknownResource c.name c.units) ⟨c, hc, by simp [hfind]⟩
    | some l =>
      have hl_mem : l ∈ loads := Array.mem_of_find?_eq_some hfind
      have hl_eq : l.name = c.name := by
        simpa [beq_iff_eq] using Array.find?_some hfind
      by_cases hfit : l.held + c.units ≤ l.limit
      · exact ⟨l, hl_mem, hl_eq, hfit⟩
      · exfalso
        by_cases hsat : l.held ≥ l.limit
        · exact hempty (.poolSaturated l.name l.limit) ⟨c, hc, by simp [hfind, hfit, hsat]⟩
        · exact hempty (.insufficientHeadroom l.name l.held c.units l.limit)
            ⟨c, hc, by simp [hfind, hfit, hsat]⟩
  · intro hall reason ⟨c, hc, hopt⟩
    obtain ⟨l, hl_mem, hl_name, hfit⟩ := hall c hc
    cases hfind : loads.find? (fun x => x.name == c.name) with
    | none =>
      have hnot := Array.find?_eq_none.mp hfind l hl_mem
      simp [hl_name] at hnot
    | some found =>
      have hf_mem : found ∈ loads := Array.mem_of_find?_eq_some hfind
      have hf_name : found.name = c.name := by
        simpa [beq_iff_eq] using Array.find?_some hfind
      have heq : found = l := uniqueNames found hf_mem l hl_mem (hf_name.trans hl_name.symm)
      subst heq
      simp [hfind, hfit] at hopt

end Hydra.Completion.ResourceReservation
