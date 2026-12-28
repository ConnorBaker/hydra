module

public import HydraAuthority.GrantProposal
public import HydraSessions.AuthorityCall

/-!
A planner sends one immutable proposal to reservation authority. A reservation
refusal reports the current capacity or policy decision. An observed grant reply
reports a comparison receipt or a conflict in recovering one. A transport cut
leaves the result uncertain. Retrying either an uncertain call or a refused
reservation uses the same proposal within this session.

The session assumes the proposal is available on retry. Retaining it before a
send, authenticating the caller, and starting and settling physical work are
separate obligations.
-/

namespace Hydra.Protocol.ReservationGrant

open Hydra.GrantProposal (Call)
open Hydra.Completion (Key)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.ReservedGrant (Placement Result State)

/-- Retry a cut or a refusal before comparison, never a grant result. -/
@[expose] public def retryable (_ : Input) : Option Result → Bool
  | none | some .reservationRefused => true
  | _ => false

section AtomicModel

variable {Allocation Context OperationId Claimant Claim Descriptor Resource Quantity : Type}
variable [DecidableEq Allocation] [DecidableEq OperationId] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Descriptor]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity) (charge : Context → Allocation → Resource → Quantity)
variable (authorized eligible :
  Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]

/-- A reply computed by the atomic reference operation at the authority's
given state. Relating a runtime reply to that state is an adapter obligation. -/
public def observes (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (proposal : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (result : Result) : Prop :=
  (state.reserveGrant limit charge authorized eligible proposal.key proposal.operation proposal.request).1 = result

/-- When the original comparison survives a lost reply, an exact retry
recovers its recorded decision without changing the held allocations or grant
history. The corresponding planner trace distinguishes the cut from the reply. -/
public theorem replay_after_cut
    (state : State Allocation Context OperationId Claimant Claim Descriptor)
    (proposal : Call OperationId Claimant (Placement Allocation Claim Descriptor))
    (receipt : Receipt)
    (recorded : state.completion.records (proposal.key, proposal.operation) =
      some ⟨proposal.request, receipt⟩) :
    state.reserveGrant limit charge authorized eligible proposal.key proposal.operation proposal.request =
      (.grant (.recorded receipt), state) ∧
    (AuthorityCall.caller proposal (observes limit charge authorized eligible state) retryable).MTr .ready
      [.call proposal, .cut proposal, .call proposal, .response proposal (.grant (.recorded receipt))]
      (.answered (.grant (.recorded receipt))) := by
  have replay := state.replay limit charge authorized eligible proposal.key proposal.operation
    proposal.request receipt recorded
  exact ⟨replay, (AuthorityCall.retry_iff rfl).mpr (congrArg Prod.fst replay)⟩

end AtomicModel

end Hydra.Protocol.ReservationGrant
