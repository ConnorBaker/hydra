module

public import HydraAuthority.ProposalRetirement
import all HydraAuthority.ProposalRetirement

/-!
A prepared placement is an outstanding obligation until the caller recovers
its comparison or an exact retirement. Current policy tells the caller what
to do with an unrecorded proposal. Historical observations determine what
the caller can settle, even when readiness changes.
-/

namespace Hydra.PreparedPlacement

open Hydra.Completion
open Hydra.GrantProposal (Call)
open Hydra.ProposalRetirement

/-- The caller's current treatment of an exact proposal with no visible record. -/
public inductive Policy where
  /-- The caller may submit while the current eligibility guard holds. -/
  | retry
  /-- A temporary deferral leaves the original proposal recoverable. -/
  | wait
  /-- Ask the authority to permanently withdraw this particular operation. -/
  | withdraw
  deriving DecidableEq, Repr

/-- Authoritative evidence that settles one exact prepared operation. -/
public inductive Resolution where
  /-- Its original grant comparison, including a rejected comparison. -/
  | comparison (receipt : GrantRecovery.Receipt)
  /-- A retained authority record fences the operation from acquiring a hold. -/
  | retired
  deriving DecidableEq, Repr

/-- What the caller can do after examining the authoritative history. -/
public inductive Recovery where
  | retry
  | wait
  | requestRetirement
  | conflict
  | settled (result : Resolution)
  deriving DecidableEq, Repr

/-- An unavailable history read differs from a successful observation that
the authority currently has no record. -/
public abbrev Read (Failure : Type*) := Except Failure (Option ProposalRetirement.Observation)

/-- Consult policy only for a successful read with no visible record. A
permanent withdrawal requests an authority transition. Settling needs the
response to that transition or a later read of its durable record. -/
public def recover {Failure : Type*} (policy : Policy) (read : Read Failure) : Recovery :=
  match read with
  | .error _ => .wait
  | .ok (some .retired) => .settled .retired
  | .ok (some (.comparison (.recorded receipt))) => .settled (.comparison receipt)
  | .ok (some _) => .conflict
  | .ok none =>
    match policy with
    | .retry => .retry
    | .wait => .wait
    | .withdraw => .requestRetirement

/-- One caller's retained binding and any historical settlement it knows. -/
public structure Caller (Operation Claimant Descriptor : Type*) where
  /-- Exact original proposal, preserved after settlement. -/
  call : Call Operation Claimant Descriptor
  /-- The exact authoritative decision learned by this caller. -/
  resolution : Option Resolution

namespace Caller

variable {Operation Claimant Descriptor Failure : Type*}

/-- An existing grant journal supplies either an unsettled preparation or an
already known comparison, independently of current worker eligibility. -/
public def ofGrant : GrantProposal.State Operation Claimant Descriptor → Option (Caller Operation Claimant Descriptor)
  | .unprepared => none
  | .pending call => some ⟨call, none⟩
  | .settled call receipt => some ⟨call, some (.comparison receipt)⟩

/-- The exact pending proposal still prevents a fresh alternative from being
considered for its generation. Current assignment is checked independently. -/
public def pending (caller : Caller Operation Claimant Descriptor) : Option (Call Operation Claimant Descriptor) :=
  if caller.resolution.isSome then none else some caller.call

variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Keep the first exact settlement supplied by the trusted authority. A
reply attributed to a competing operation cannot settle this proposal. -/
public def observe (caller : Caller Operation Claimant Descriptor)
    (call : Call Operation Claimant Descriptor) (read : Read Failure) : Caller Operation Claimant Descriptor :=
  if call = caller.call then
    match recover .wait read with
    | .settled decision => { caller with resolution := caller.resolution.or (some decision) }
    | _ => caller
  else caller

/-- An absent receipt or an unavailable read retains the caller's obligation.
At this boundary a permanent policy withdrawal alone supplies no evidence. -/
public theorem unobserved_preserves (caller : Caller Operation Claimant Descriptor)
    (call : Call Operation Claimant Descriptor) (failure : Failure) :
    caller.observe call (.ok none : Read Failure) = caller ∧
      caller.observe call (.error failure) = caller := by
  by_cases exactCall : call = caller.call <;> simp [observe, recover, exactCall]

/-- An established settlement survives delayed, missing, or differently
attributed observations. -/
public theorem observes_preserve_resolution (caller : Caller Operation Claimant Descriptor)
    (resolved : Resolution) (known : caller.resolution = some resolved)
    (submitted : Call Operation Claimant Descriptor) (read : Read Failure) :
    caller.observe submitted read = caller := by
  unfold observe
  split
  · split
    · cases caller
      simp_all
    · rfl
  · rfl

end Caller

section AuthorityCuts

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}

local notation "Authority" => ProposalRetirement.State Allocation Context Operation Claimant Claim Work
local notation "Offer" => Call Operation Claimant (ReservedGrant.Placement Allocation Claim Work)
local notation "Local" => Caller Operation Claimant (ReservedGrant.Placement Allocation Claim Work)

variable [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]
variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
variable (authorize eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorize] [DecidableRel eligible]

/-- If an earlier submission won authority, changing policy cannot turn its
receipt into a withdrawal. A replacement caller can recover the comparison
with a read, even after losing the retirement response. The hold remains
charged and the exact dispatch is still the original winner. -/
public theorem committed_offer_recovers_after_withdrawal (state : Authority) (offer : Offer)
    (assignment : Authorized.Assignment) (missing : ProposalRetirement.lookup state offer = none)
    (ready : state.authority.reservation.admissible limit charge authorize eligible
      (ReservedGrant.State.reservationProposal offer.key offer.request))
    (assigned : (state.authority.completion.authority.assign offer.key offer.request.expected).1 = some assignment)
    (permitted : Bool) :
    let committed := (ProposalRetirement.submit limit charge authorize eligible state offer).2
    let retirement := ProposalRetirement.retire committed offer permitted
    let localCaller : Local := ⟨offer, none⟩
    let recovered := localCaller.observe offer (.ok (ProposalRetirement.lookup retirement.2 offer) : Read Unit)
    recovered.resolution = some (.comparison (.granted assignment)) ∧
      retirement.2.authority.reservation.held =
        state.authority.reservation.held ∪ offer.request.descriptor.allocations.toFinset ∧
      retirement.2.authority.completion.pendingDispatch offer.key =
        some ⟨offer.operation, offer.request.claimant, assignment, offer.request.descriptor⟩ := by
  intro committed retirement localCaller recovered
  obtain ⟨_, retires, held, dispatch⟩ := grant_then_retire limit charge authorize eligible state offer
    assignment missing ready assigned
  have same : retirement.2 = committed := congrArg Prod.snd (retires permitted)
  have found : ProposalRetirement.lookup committed offer = some (.comparison (.recorded (.granted assignment))) := by
    have closed := congrArg Prod.fst (retires false)
    change (ProposalRetirement.retire committed offer false).1 =
      .observed (.comparison (.recorded (.granted assignment))) at closed
    cases lookup : ProposalRetirement.lookup committed offer with
    | some decision =>
      have := ProposalRetirement.retire_of_lookup_some committed offer false lookup
      rw [this] at closed
      exact congrArg some (by injection closed)
    | none =>
      rw [ProposalRetirement.retirement_declined committed offer lookup] at closed
      cases closed
  exact ⟨by simp [recovered, localCaller, Caller.observe, recover, same, found],
    same ▸ held, same ▸ dispatch⟩

/-- If withdrawal wins authority, a later read of the fence settles the
pending obligation even after a lost retirement response. A separately keyed
alternative can win, and the old operation stays fenced under later policy. -/
public theorem withdrawn_offer_unblocks_alternative (state : Authority) (old replacement : Offer)
    (oldMissing : ProposalRetirement.lookup state old = none)
    (replacementMissing : ProposalRetirement.lookup state replacement = none)
    (sameGeneration : replacement.key = old.key)
    (differentOperation : replacement.operation ≠ old.operation)
    (assignment : Authorized.Assignment)
    (ready : state.authority.reservation.admissible limit charge authorize eligible
      (ReservedGrant.State.reservationProposal replacement.key replacement.request))
    (assigned : (state.authority.completion.authority.assign
      replacement.key replacement.request.expected).1 = some assignment) :
    let withdrawn := (ProposalRetirement.retire state old true).2
    let localCaller : Local := ⟨old, none⟩
    let lost := localCaller.observe old (.error () : Read Unit)
    let recovered := lost.observe old (.ok (ProposalRetirement.lookup withdrawn old) : Read Unit)
    let next := ProposalRetirement.submit limit charge authorize eligible withdrawn replacement
    lost.pending = some old ∧ recovered.pending = none ∧ recovered.resolution = some .retired ∧
      next.1 = .grant (.grant (.recorded (.granted assignment))) ∧
      ProposalRetirement.submit limit charge authorize eligible next.2 old = (.retired, next.2) := by
  intro withdrawn localCaller lost recovered next
  obtain ⟨_, accepted, after, _, _⟩ := retire_then_alternative limit charge authorize eligible state
    old replacement oldMissing replacementMissing sameGeneration differentOperation assignment ready assigned
  have fence := (retire_fresh state old oldMissing).2.1
  have observed : recovered.resolution = some .retired := by
    simp [recovered, lost, localCaller, Caller.observe, recover, withdrawn, fence]
  exact ⟨by simp [lost, localCaller, Caller.observe, recover, Caller.pending],
    by simp [Caller.pending, observed], observed, accepted,
    submit_retired limit charge authorize eligible _ old after⟩

end AuthorityCuts

end Hydra.PreparedPlacement
