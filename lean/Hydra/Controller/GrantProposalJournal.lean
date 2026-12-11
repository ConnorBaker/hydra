module

public import Hydra.Denotation.GrantProposal
public import Init.System.IO

/-! Durable observations of the caller's grant operations in one configured
scope. A caller prepares an exact submission before sending it and can recover
that submission after losing its process-local state. -/

namespace Hydra.Controller.GrantProposalJournal

open Hydra.Completion

/-- The committed observation of a prepare, including its exact replay. -/
public inductive Preparation where
  /-- This exact call is prepared and has no locally known receipt. -/
  | pending
  /-- The exact call was already settled with this recorded receipt. -/
  | settled (receipt : GrantRecovery.Receipt)
  /-- The generation and operation identify a different prepared call. -/
  | conflict
  deriving DecidableEq, Repr

/-- The observation of an attempt to record an authoritative reply. -/
public inductive Settlement where
  /-- The exact call and receipt are now both known, including on replay. -/
  | settled
  /-- No preparation exists for the generation and operation. -/
  | unknown
  /-- The call or a previously recorded receipt differs. -/
  | conflict
  /-- This reply contains no recorded comparison for the submitted call. -/
  | notRecorded
  deriving DecidableEq, Repr

/-- A caller journal for exact grant recovery. The scope and operation
identities are supplied by the caller. Write errors can leave the local
commit uncertain, and an exact retry recovers the committed observation.
Journal entries say whether a receipt is known, independently of current
dispatch authority. -/
public structure Journal (OperationId Claimant Descriptor : Type) where
  /-- Atomically bind a fresh call or recover the disposition of its exact
  preparation. A different call at the same generation and operation conflicts. -/
  prepare : GrantProposal.Call OperationId Claimant Descriptor → IO Preparation
  /-- Recover the original call and any known receipt at one identity. -/
  lookup : Key → OperationId → IO (GrantProposal.State OperationId Claimant Descriptor)
  /-- Read the entire configured scope's pending calls from one committed view. -/
  pending : IO (Array (GrantProposal.Call OperationId Claimant Descriptor))
  /-- Settle an exact prepared call only with a recorded receipt. The calling
  protocol authenticates the authority and associates its reply with this call.
  Reservation refusal, a conflicting grant request, and claimant mismatch
  leave the journal unchanged. -/
  settle : GrantProposal.Call OperationId Claimant Descriptor → ReservedGrant.Result →
    IO Settlement

end Hydra.Controller.GrantProposalJournal
