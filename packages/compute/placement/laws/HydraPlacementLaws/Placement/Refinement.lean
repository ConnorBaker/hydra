module

public import HydraPlacementLaws.Execution.PlacementAuthority
public import HydraPlacement.Placement.Validation
public import HydraPlacement.Placement
import all HydraCompletionApi.Capacity
import all HydraCompletionApi.Reservation
import all HydraPlacement.Placement

/-! Connect the executable placement validator to the reservation authority and
record planner sensitivity to offer order. -/

namespace Hydra.PlacementAuthority

open Hydra.Completion
open Hydra.GrantProposal (Call)
open Hydra.ReservedGrant (State Placement)

/-- A singleton accepted by the validator supplies the placement premise of
a fresh grant when the validator sees the authority's current reservation
state and the assignment comparison succeeds there. -/
public theorem fresh_grant_of_validated_choice
    {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type*}
    [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
    [DecidableEq Claim] [DecidableEq Descriptor]
    [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
    (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
    (authorized eligible :
      Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (call : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (offers : List (Scheduler.Placement.WorkItem Key Allocation (Key × Claimant × Claim)))
    (simulated : Reservation.State Allocation Context)
    (assignment : Authorized.Assignment)
    (validated : Scheduler.Placement.validate limit charge authorized eligible state.reservation offers
      [(call.key, State.reservationProposal call.key call.request)] = some simulated)
    (fresh : state.completion.records (call.key, call.operation) = none)
    (assigned : (state.completion.authority.assign call.key call.request.expected).1 = some assignment) :
    (state.reserveGrant limit charge authorized eligible call.key call.operation call.request).1 =
      .grant (.recorded (.granted assignment)) :=
  fresh_grant_of_valid_choice limit charge authorized eligible state call offers simulated assignment
    ((Scheduler.Placement.validate_iff limit charge authorized eligible _ _ _ _).mp validated)
    fresh assigned

end Hydra.PlacementAuthority

namespace Hydra.Scheduler.Placement

open Hydra.Reservation

/-- Two one-slot workers can run both jobs. The flexible job tries the first
worker before the second. When considered first it blocks the job that can
only use the first worker. -/
public theorem reordered_plans_admit_different_work :
    let limit (_ : Unit) (_ : Bool) : ℕ := 1
    let charge (_ : Unit) (allocation : Bool × Bool) (machine : Bool) : ℕ :=
      if allocation.2 = machine then 1 else 0
    let allowed (_ : State (Bool × Bool) Unit) (_ : Proposal (Bool × Bool) Unit) : Prop := True
    letI : DecidableRel allowed := fun _ _ => isTrue trivial
    let initial : State (Bool × Bool) Unit := ⟨∅, ()⟩
    let flexible : WorkItem Bool (Bool × Bool) Unit :=
      ⟨false, [⟨(), [(false, false)]⟩, ⟨(), [(false, true)]⟩]⟩
    let restricted : WorkItem Bool (Bool × Bool) Unit := ⟨true, [⟨(), [(true, false)]⟩]⟩
    (plan limit charge allowed allowed initial [flexible, restricted]).choices.map Prod.fst = [false] ∧
      (plan limit charge allowed allowed initial [restricted, flexible]).choices.map Prod.fst =
        [true, false] := by
  intro limit charge allowed initial flexible restricted
  simp [plan, planFrom, firstAlternative, State.reserve, allowed, charge, flexible, restricted,
    initial, limit, List.findSome?, Finset.sum_insert, Capacity.checkWithinCapacity_eq_true_iff,
    Capacity.withinCapacity, Capacity.load]

end Hydra.Scheduler.Placement
