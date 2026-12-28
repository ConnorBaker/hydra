module

public import HydraCompletionApi.Reserved
public import HydraAuthority.GrantProposal

/-! Observe actual calls to reservation authority in the planner's session. -/

public section

namespace Hydra.Controller.ReservationGrantTrace

open Hydra.Completion (ReservedStore)
open Hydra.GrantProposal (Call)
open Hydra.ReservedGrant (Result)

/-- An observation after which this planner can repeat its original proposal. -/
inductive RetryReason where
  | uncertain (cause : IO.Error)
  | reservationRefused

private def RetryReason.result : RetryReason → Except IO.Error Result
  | .uncertain cause => .error cause
  | .reservationRefused => .ok .reservationRefused

variable {OperationId Claimant Descriptor Decision Read : Type}

private structure RunData (proposal : Call OperationId Claimant Descriptor) where
  /-- Reissue the original grant without retaining access to completion or settlement. -/
  action : IO Result
  retries : Array RetryReason
  result : Except IO.Error Result

-- A private constructor alone still permits construction by field types.
private opaque representation (proposal : Call OperationId Claimant Descriptor) :
    Σ carrier : Type, RunData proposal ≃ carrier := ⟨_, Equiv.refl _⟩

/-- A planner's finite sequence of calls in one authority scope. Each submission
uses the indexed proposal and the store supplied to the initial call. Errors
retain the original I/O cause and leave the operation's effect uncertain. -/
def Run (proposal : Call OperationId Claimant Descriptor) := (representation proposal).1

variable {proposal : Call OperationId Claimant Descriptor}

private def data (trace : Run proposal) : RunData proposal :=
  (representation proposal).2.symm trace

/-- Why each call before the last one was retried, in order. -/
def Run.retries (trace : Run proposal) : Array RetryReason := (data trace).retries

/-- The exact return value or I/O error from the most recent call. -/
def Run.result (trace : Run proposal) : Except IO.Error Result := (data trace).result

private def submit (action : IO Result)
    (proposal : Call OperationId Claimant Descriptor) (retries : Array RetryReason) :
    BaseIO (Run proposal) := do
  let result ← action.toBaseIO
  return (representation proposal).2 ⟨action, retries, result⟩

/-- Submit the full proposal once through the supplied store. -/
def run (store : ReservedStore OperationId Claimant Descriptor Decision Read)
    (proposal : Call OperationId Claimant Descriptor) : BaseIO (Run proposal) :=
  submit (store.grant proposal.key proposal.operation proposal.request) proposal #[]

/-- Retry under the bound authority after a refused reservation or uncertain
call. An observed comparison or conflict ends this session. The caller arranges
any wait or change in capacity before choosing to retry. -/
def Run.retry (previous : Run proposal) : BaseIO (Option (Run proposal)) := do
  let reason ← match previous.result with
    | .error cause => pure (.uncertain cause)
    | .ok .reservationRefused => pure .reservationRefused
    | .ok (.grant _) => return none
  return some (← submit (data previous).action proposal (previous.retries.push reason))

end Hydra.Controller.ReservationGrantTrace
