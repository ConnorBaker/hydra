module

public import HydraCompletionApi.Reservation
import all HydraCompletionApi.Reservation

/-!
An advisory placement selects distinct work identities from supplied
alternatives. Its choices replay in order through the reservation relation
against one observation. The intermediate states represent a simulation.
-/

namespace Hydra.Scheduler.Placement

open Hydra.Reservation

/-- One logical work identity and its candidate reservation proposals. -/
public structure WorkItem (Work Allocation Claim : Type*) where
  /-- The identity used to avoid placing the same work twice in a batch. -/
  work : Work
  /-- Candidate placements in caller-supplied order. -/
  alternatives : List (Proposal Allocation Claim)

/-- The selected proposals and their simulated final reservation state. -/
public structure Plan (Work Allocation Claim Context : Type*) where
  /-- Accepted proposals in the order in which the simulation checked them. -/
  choices : List (Work × Proposal Allocation Claim)
  /-- The reservation snapshot after simulating those proposals. -/
  simulated : State Allocation Context

variable {Work Allocation Context Claim Resource Quantity : Type*}
variable [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)

/-- Each selected proposal is admissible in the state left by its predecessors. -/
public inductive Feasible :
    State Allocation Context → List (Work × Proposal Allocation Claim) →
      State Allocation Context → Prop
  /-- An empty sequence leaves the starting state in place. -/
  | nil (state) : Feasible state [] state
  /-- An admissible choice adds its allocations before checking the tail. -/
  | cons {state final work proposal rest}
      (allowed : state.admissible limit charge authorized eligible proposal)
      (remaining : Feasible
        { state with held := state.held ∪ proposal.allocations.toFinset } rest final) :
      Feasible state ((work, proposal) :: rest) final

/-- A valid plan chooses listed alternatives, uses each work identity at most
once, and passes the same cumulative adjudication used by reservation. -/
public structure Valid (items : List (WorkItem Work Allocation Claim))
    (initial : State Allocation Context) (result : Plan Work Allocation Claim Context) : Prop where
  /-- The simulated replay follows the reservation rules. -/
  feasible : Feasible limit charge authorized eligible initial result.choices result.simulated
  /-- Selected work identities are distinct. -/
  unique : (result.choices.map Prod.fst).Nodup
  /-- Every choice came from a supplied item with the matching identity. -/
  offered : ∀ choice ∈ result.choices, ∃ item ∈ items,
    item.work = choice.1 ∧ choice.2 ∈ item.alternatives

/-- A feasible replay preserves the capacity bound from a starting state
that fits, including for an infinite resource type. -/
public theorem Feasible.withinCapacity
    {initial final : State Allocation Context} {choices : List (Work × Proposal Allocation Claim)}
    (replay : Feasible limit charge authorized eligible initial choices final)
    (within : Capacity.withinCapacity (limit initial.context) (charge initial.context) initial.held) :
    Capacity.withinCapacity (limit final.context) (charge final.context) final.held := by
  induction replay with
  | nil => exact within
  | cons allowed _ ih =>
    obtain ⟨_, _, _, _, fits⟩ := allowed
    exact ih fits

/-- A sequence of reservation choices is feasible exactly when its two
segments are feasible through the same intermediate reservation state. -/
public theorem feasible_append_iff {Allocation Context Claim Work Resource Quantity : Type*}
    [DecidableEq Allocation] [AddCommMonoid Quantity] [LE Quantity]
    (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible : State Allocation Context → Proposal Allocation Claim → Prop)
    (initial final : State Allocation Context)
    (first second : List (Work × Proposal Allocation Claim)) :
    Feasible limit charge authorized eligible initial (first ++ second) final ↔
      ∃ middle, Feasible limit charge authorized eligible initial first middle ∧
        Feasible limit charge authorized eligible middle second final := by
  induction first generalizing initial with
  | nil =>
    constructor
    · intro complete
      exact ⟨initial, .nil initial, complete⟩
    · rintro ⟨_, segment, remaining⟩
      cases segment
      exact remaining
  | cons item first ih =>
    obtain ⟨work, proposal⟩ := item
    constructor
    · intro complete
      cases complete with
      | cons allowed rest =>
        obtain ⟨middle, firstSegment, suffix⟩ := (ih _).mp rest
        exact ⟨middle, .cons allowed firstSegment, suffix⟩
    · rintro ⟨middle, firstSegment, suffix⟩
      cases firstSegment with
      | cons allowed rest => exact .cons allowed ((ih _).mpr ⟨middle, rest, suffix⟩)

end Hydra.Scheduler.Placement
