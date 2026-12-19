module

public import HydraAuthority.GrantProposal

/-! Pure planner-side proposal phases and events for reservation grant calls. -/

namespace Hydra.Protocol.ReservationGrant

open Hydra.Completion (Key)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.ReservedGrant (Placement Result State)

/-- Exactly the inputs of a reserved grant call in its configured authority scope. -/
public abbrev Proposal (OperationId Claimant Descriptor : Type*) :=
  Hydra.GrantProposal.Call OperationId Claimant Descriptor

/-- The planner's observations for one proposal. -/
public inductive Phase (Input : Type) where
  /-- The proposal is ready to send. -/
  | ready (proposal : Input)
  /-- The planner attempted the call and awaits an observation. -/
  | awaiting (proposal : Input)
  /-- The outcome is unknown, including whether comparison took place. -/
  | uncertain (proposal : Input)
  /-- Reservation refused this call before a comparison was recorded. -/
  | reservationRefused (proposal : Input)
  /-- The planner observed a grant result from the authority. -/
  | answered (proposal : Input) (answer : Hydra.Completion.GrantRecovery.Result)

variable {Input : Type}

/-- Every phase retains the complete proposal. -/
@[expose] public def Phase.proposal : Phase Input → Input
  | .ready proposal | .awaiting proposal | .uncertain proposal | .reservationRefused proposal
  | .answered proposal _ => proposal


/-- The visible planner events of a typed exchange. -/
public inductive Event (Input : Type) where
  /-- The planner attempted to submit the whole proposal. -/
  | call (proposal : Input)
  /-- A transport cut left the result uncertain. -/
  | transportCut (proposal : Input)
  /-- The planner received an authoritative response. -/
  | response (proposal : Input) (result : Result)

/-- The original proposal associated with an observed event. -/
@[expose] public def Event.proposal : Event Input → Input
  | .call proposal | .transportCut proposal | .response proposal _ => proposal


end Hydra.Protocol.ReservationGrant
