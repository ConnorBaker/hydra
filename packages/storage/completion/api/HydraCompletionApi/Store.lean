module

public import HydraCompletionApi.Completion
public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.EvidencedCompletion
public import Init.System.IO

namespace Hydra.Completion

/-- Commands on authoritative completion history. An I/O failure leaves the
caller uncertain about any effects of the command. -/
public structure Store where
  /-- Create a pending entry for a generation, preserving an existing entry. -/
  reserve : Key → IO Unit
  /-- Record the first terminal decision or classify its replay. -/
  resolve : Key → Outcome → IO ResolveResult
  /-- Read the committed observation for this generation. -/
  read : Key → IO Observation

/-- Commands on completion history whose first decisions require current
assignment authority. The coordinator controls access to assignment. An I/O
failure leaves the caller uncertain about the effects of the command. -/
public structure GuardedStore where
  /-- Reserve a generation without granting an assignment. -/
  reserve : Key → IO Unit
  /-- Compare the expected assignment and grant its successor while pending.
  An expectation of `none` matches pending without an assignment. -/
  assign : Key → Option Authorized.Assignment → IO (Option Authorized.Assignment)
  /-- Check assignment and resolve within the same operation. Exact replay
  uses the assignment and outcome recorded with the first decision. -/
  resolve : Key → Authorized.Assignment → Outcome → IO Authorized.ResolveResult
  /-- Read the committed observation, omitting assignment state. -/
  read : Key → IO Observation

/-- Completion with durable grant receipts and recoverable dispatch. The
calling protocol supplies the authenticated claimant. A lost reply can be
recovered by repeating the same grant for its generation and operation. The
calling protocol chooses the operation and claimant identifiers and the work
descriptor type. The terminal decision can carry immutable evidence. Then
successful resolution binds the exact accepted reference, not only a status;
separate evidence storage must preserve access under the same recovery contract.
Callers validate the evidence. A historical read does not establish current
availability, retention or authority at a mutable destination. -/
public structure RecoverableStore (OperationId : Type := UInt64) (Claimant : Type := UInt64)
    (Descriptor : Type := String) (Decision : Type := Outcome) where
  /-- Reserve a generation while preserving all earlier receipts. -/
  reserve : Key → IO Unit
  /-- Record or replay an operation, including an unsuccessful comparison. -/
  grant : Key → OperationId → GrantRecovery.Request Claimant Descriptor → IO GrantRecovery.Result
  /-- Read the recoverable dispatch at the time of observation. A subsequent
  resolution still checks the claimant and assignment. -/
  dispatch : Key → IO (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))
  /-- Resolve or replay a decision using the recorded claimant and assignment. -/
  resolve : Key → Claimant → Authorized.Assignment → Decision → IO Authorized.ResolveResult
  /-- Read the caller's completion observation. -/
  read : Key → IO (Observation Decision)

end Hydra.Completion
