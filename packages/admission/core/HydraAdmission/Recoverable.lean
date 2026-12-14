module

public import HydraCompletionApi.Execution

/-!
Run the recovered dispatch for one known request generation. The worker supplies
evidence and the caller supplies the policy for interpreting it. The runner
submits the policy's terminal decision through the supplied completion authority.
-/

namespace Hydra.Controller.Recoverable

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The observed stages of an attempt to run one recovered dispatch. -/
public inductive Result (Work Evidence : Type) where
  /-- The store returned no pending dispatch for the generation. -/
  | noDispatch
  /-- The dispatch observation failed. -/
  | pollFailed (cause : IO.Error)
  /-- The worker callback raised an I/O error. -/
  | workFailed (dispatch : Work) (cause : IO.Error)
  /-- The worker returned without supplying evidence for a decision. -/
  | missingEvidence (dispatch : Work)
  /-- The policy callback raised an I/O error while interpreting evidence. -/
  | checkFailed (dispatch : Work) (evidence : Evidence) (cause : IO.Error)
  /-- The caller's policy proposed no terminal decision for the evidence. -/
  | rejectedEvidence (dispatch : Work) (evidence : Evidence)
  /-- The store's guarded response, or an I/O error leaving the decision uncertain. -/
  | resolutionAttempted (dispatch : Work) (evidence : Evidence)
      (receipt : Except IO.Error Authorized.ResolveResult)

/-- A classified run reports the chosen decision when it invokes resolution.
This result is returned to the caller in process. Recovering a lost command
after controller failure requires separate durable evidence of that command. -/
public structure ClassifiedResult (Work Evidence : Type) (Decision : Type := Outcome) where
  /-- The observed work stage or the guarded receipt. -/
  result : Result Work Evidence
  /-- The decision passed to the guard, including for a stale or uncertain receipt. -/
  outcome : match result with
    | .resolutionAttempted .. => Decision
    | _ => Unit

private def runDecision {OperationId Claimant Descriptor Evidence Decision : Type}
    (execution : Execution OperationId Claimant Descriptor Decision) (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (classify : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO (Option Decision)) :
    BaseIO (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence Decision) := do
  match ← (execution.dispatch key).toBaseIO with
  | .error cause => return ⟨.pollFailed cause, ()⟩
  | .ok none => return ⟨.noDispatch, ()⟩
  | .ok (some dispatch) =>
    match ← (work key dispatch).toBaseIO with
    | .error cause => return ⟨.workFailed dispatch cause, ()⟩
    | .ok none => return ⟨.missingEvidence dispatch, ()⟩
    | .ok (some evidence) =>
      match ← (classify key dispatch evidence).toBaseIO with
      | .error cause => return ⟨.checkFailed dispatch evidence cause, ()⟩
      | .ok none => return ⟨.rejectedEvidence dispatch evidence, ()⟩
      | .ok (some outcome) =>
        let receipt ← (execution.resolve key dispatch.claimant dispatch.assignment outcome).toBaseIO
        return ⟨.resolutionAttempted dispatch evidence receipt, outcome⟩

/-- Poll one generation and submit the terminal decision chosen by the caller's
policy for its evidence. The policy can abstain. Work or policy
I/O failures submit no decision. The caller authorizes the worker to act for the
recorded claimant. Resolution checks that claimant and assignment again, so a
replacement can make the decision stale. Concurrent runs or retries can repeat
physical effects. The caller handles any separate capacity settlement. -/
public def runClassified {OperationId Claimant Descriptor Evidence : Type}
    (execution : Execution OperationId Claimant Descriptor) (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (classify : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO (Option Outcome)) :
    BaseIO (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence) :=
  runDecision execution key work classify

/-- Submit the full evidenced decision under the current assignment. For a
success the classifier supplies the immutable reference it accepted. A read
from the authority can recover that exact reference after an uncertain commit.
Current availability and retention have their own observations. -/
public def runEvidenced {OperationId Claimant Descriptor Evidence Reference : Type}
    (store : EvidenceStore OperationId Claimant Descriptor Reference) (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (classify : Key → Dispatch OperationId Claimant Descriptor → Evidence →
      IO (Option (Evidenced.Decision Reference))) :
    BaseIO (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence
      (Evidenced.Decision Reference)) :=
  runDecision store.execution key work classify

/-- Poll one generation and propose success when the caller accepts the worker's
evidence. The caller supplies the publication or other success policy. -/
public def runWith {OperationId Claimant Descriptor Evidence : Type}
    (execution : Execution OperationId Claimant Descriptor) (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Result (Dispatch OperationId Claimant Descriptor) Evidence) := do
  let classified ← runClassified execution key work fun key dispatch evidence => do
    let accepted ← accept key dispatch evidence
    return if accepted then some .succeeded else none
  return classified.result

/-- Run one generation through the ordinary recoverable completion store. -/
public def runOne {OperationId Claimant Descriptor Evidence : Type}
    (store : RecoverableStore OperationId Claimant Descriptor) (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Result (Dispatch OperationId Claimant Descriptor) Evidence) :=
  runWith store.execution key work accept

end Hydra.Controller.Recoverable
