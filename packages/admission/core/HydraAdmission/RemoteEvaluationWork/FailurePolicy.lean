module

public import HydraAdmission.RemoteEvaluationWork

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Completion Hydra.Evaluator

/-- An attributed evaluator seal recording a failed command. -/
public abbrev CommandFailure :=
  { evidence : Seal // ∃ code diagnostic, evidence.terminal.outcome = .commandFailed code diagnostic }

/-- The command failure belongs to the exact receipt whose effects are being checked. -/
public structure FailureAt (call : GrantCall) (assignment : Authorized.Assignment) where
  /-- The attributed command and its terminal observation. -/
  failure : CommandFailure
  /-- The report carries the original full grant call. -/
  call_eq : failure.val.call = call
  /-- The report carries the receipt's assignment. -/
  assignment_eq : failure.val.assignment = assignment

/-- The accepted policy can authorize a failure proposal or abstain. -/
public inductive FailureDecision where
  | definitive
  | abstain
  deriving DecidableEq

/-- Interpret a confirmed failure using the acceptance rule bound to this grant. -/
public abbrev FailurePolicy (call : GrantCall) (assignment : Authorized.Assignment) :=
  FailureAt call assignment → IO FailureDecision

end Hydra.Controller.RemoteEvaluationWork
