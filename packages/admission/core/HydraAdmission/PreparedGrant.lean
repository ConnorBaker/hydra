module

public import HydraAdmission.GrantProposalJournal
public import HydraAdmission.ReservationGrantTrace
import all Init.System.IO
import all Init.System.ST

/-! Prepare an exact caller submission before invoking reservation authority. -/

namespace Hydra.Controller.PreparedGrant

open Hydra.Completion (ReservedStore)
open Hydra.Completion.GrantRecovery (Receipt)
open Hydra.Controller.GrantProposalJournal (Journal Settlement)
open Hydra.GrantProposal (Call)

variable {OperationId Claimant Descriptor Decision Read : Type}

/-- The observations made by one preparation and possible submission. -/
public inductive Result (call : Call OperationId Claimant Descriptor) where
  /-- The preparation raised an error, leaving its local commit uncertain.
  The authority call has not been attempted by this invocation. -/
  | preparationUncertain (cause : IO.Error)
  /-- The operation identity already binds a different call in the journal. -/
  | preparationConflict
  /-- A local settlement already records the exact call's historical receipt. -/
  | historicalReceipt (receipt : Receipt)
  /-- The authority call was attempted. A settlement is attempted only for a
  recorded comparison. Its I/O error leaves the local commit uncertain. -/
  | submitted (trace : ReservationGrantTrace.Run call)
      (settlement : Option (Except IO.Error Settlement))

/-- Prepare once, then submit only after confirming the exact pending call.
The caller associates this journal with the same logical authority across
process replacement and supplies the protocol that correlates responses.
A pending call can make the first grant if an interruption preceded authority
acceptance. This is one explicit submission, and its authorization must hold
through commit or be rechecked there. The unit-slot authority checks its pool
capacity and the expected assignment. The deployment supplies any additional
request authorization or eligibility required by its policy.

A fresh process can pass a call returned by `Journal.pending`. Preparing it
again detects settlement since enumeration. Use this operation again to recover
and settle a reply. `ReservationGrantTrace.Run.retry` only calls the authority.
The historical receipt describes the original comparison. -/
public def run (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (call : Call OperationId Claimant Descriptor) : BaseIO (Result call) := do
  match ← (journal.prepare call).toBaseIO with
  | .error cause => return .preparationUncertain cause
  | .ok .conflict => return .preparationConflict
  | .ok (.settled receipt) => return .historicalReceipt receipt
  | .ok .pending =>
    let trace ← ReservationGrantTrace.run authority call
    match trace.result with
    | .ok result@(.grant (.recorded _)) =>
      let settlement ← (journal.settle call result).toBaseIO
      return .submitted trace (some settlement)
    | _ => return .submitted trace none

/-- Observations from recovering the original receipt of a prepared call. -/
public inductive ReceiptRecovery where
  | journalReadFailed (cause : IO.Error)
  | unprepared
  | preparationConflict
  | historicalReceipt (receipt : Receipt)
  /-- The exact lookup result and, for a recorded comparison, the local
  settlement result. An error during settlement leaves its commit uncertain. -/
  | lookedUp (reply : Except IO.Error (Option Hydra.Completion.GrantRecovery.Result))
      (settlement : Option (Except IO.Error Settlement))

/-- Read the exact preparation and recover its comparison from the original
logical authority. A recorded receipt can settle the caller journal. An
empty authority lookup means no receipt was visible at that read. A delayed
submission can still commit later. The receipt describes a past comparison. -/
public def recoverReceipt [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (journal : Journal OperationId Claimant Descriptor)
    (authority : ReservedStore OperationId Claimant Descriptor Decision Read)
    (call : Call OperationId Claimant Descriptor) : BaseIO ReceiptRecovery := do
  match ← (journal.lookup call.key call.operation).toBaseIO with
  | .error cause => return .journalReadFailed cause
  | .ok .unprepared => return .unprepared
  | .ok (.settled stored receipt) =>
    return if stored = call then .historicalReceipt receipt else .preparationConflict
  | .ok (.pending stored) =>
    if stored ≠ call then return .preparationConflict
    let reply ← (authority.lookupGrantReceipt call.key call.operation call.request).toBaseIO
    match reply with
    | .ok (some result@(.recorded _)) =>
      let settlement ← (journal.settle call (.grant result)).toBaseIO
      return .lookedUp reply (some settlement)
    | _ => return .lookedUp reply none

private theorem bind_apply (x : BaseIO α) (f : α → BaseIO β) (s : ST.Internal.Void IO.RealWorld) :
    (x >>= f) s = f (x s).val (x s).state := rfl

/-- A recorded lookup invokes settlement with exactly that receipt. The
settlement result is carried separately, including any I/O failure. -/
public theorem recoverReceipt_recorded [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {journal : Journal OperationId Claimant Descriptor}
    {authority : ReservedStore OperationId Claimant Descriptor Decision Read}
    {call : Call OperationId Claimant Descriptor} {receipt : Receipt} {s a b}
    (pending : journal.lookup call.key call.operation s = .ok (.pending call) a)
    (found : authority.lookupGrantReceipt call.key call.operation call.request a =
      .ok (some (.recorded receipt)) b) :
    let saved := (journal.settle call (.grant (.recorded receipt))).toBaseIO b
    recoverReceipt journal authority call s =
      ⟨.lookedUp (.ok (some (.recorded receipt))) (some saved.val), saved.state⟩ := by
  have lookup : (journal.lookup call.key call.operation).toBaseIO s = ⟨.ok (.pending call), a⟩ := by
    simp [EIO.toBaseIO, pending]
  have read : (authority.lookupGrantReceipt call.key call.operation call.request).toBaseIO a =
      ⟨.ok (some (.recorded receipt)), b⟩ := by
    simp [EIO.toBaseIO, found]
  simp [recoverReceipt, bind_apply, lookup, read]
  rfl

end Hydra.Controller.PreparedGrant
