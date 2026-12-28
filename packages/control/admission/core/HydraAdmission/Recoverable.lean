module

public import HydraCompletionApi.DispatchHandle
public import HydraCompletionApi.Execution

/-!
Run the recovered dispatch for one known request generation. The worker supplies
evidence and the caller supplies the policy for interpreting it. The runner
submits the policy's terminal decision through the supplied completion authority.
-/

public section

namespace Hydra.Controller.Recoverable

open Hydra.Agent.ExecutionAuthority (Handle)
open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- The observed stages of an attempt to run one recovered dispatch. -/
inductive Result (Work Evidence : Type) where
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
structure ClassifiedResult (Work Evidence : Type) (Decision : Type := Outcome) where
  /-- The observed work stage or the guarded receipt. -/
  result : Result Work Evidence
  /-- The decision passed to the guard, including for a stale or uncertain receipt. -/
  outcome : match result with
    | .resolutionAttempted .. => Decision
    | _ => Unit

private def step {α β : Type} (action : IO (Option α))
    (onError : IO.Error → β) (onNone : β) : ExceptT β BaseIO α := ExceptT.mk do
  match ← action.toBaseIO with
  | .error cause => return .error (onError cause)
  | .ok none => return .error onNone
  | .ok (some value) => return .ok value

/-- Poll one generation and submit the terminal decision chosen by the caller's
policy for its evidence. The policy can abstain. Work or policy
I/O failures submit no decision. The caller authorizes the worker to act for the
recorded claimant. Resolution checks that claimant and assignment again, so a
replacement can make the decision stale. Concurrent runs or retries can repeat
physical effects. The caller handles any separate capacity settlement. -/
def runClassified {OperationId Claimant Descriptor Evidence Decision : Type}
    (execution : Execution OperationId Claimant Descriptor Decision) (key : Key)
    (work : Handle OperationId Claimant Descriptor → IO (Option Evidence))
    (classify : Handle OperationId Claimant Descriptor → Evidence → IO (Option Decision)) :
    BaseIO (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence Decision) := do
  let outcome ← show BaseIO (Except (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence Decision)
      (ClassifiedResult (Dispatch OperationId Claimant Descriptor) Evidence Decision)) from ExceptT.run do
    let dispatch ← step (execution.dispatch key)
      (fun cause => ⟨.pollFailed cause, ()⟩) ⟨.noDispatch, ()⟩
    let handle : Handle OperationId Claimant Descriptor := ⟨key, dispatch⟩
    let evidence ← step (work handle)
      (fun cause => ⟨.workFailed dispatch cause, ()⟩) ⟨.missingEvidence dispatch, ()⟩
    let outcome ← step (classify handle evidence)
      (fun cause => ⟨.checkFailed dispatch evidence cause, ()⟩) ⟨.rejectedEvidence dispatch evidence, ()⟩
    let receipt ← liftM (m := BaseIO) (execution.resolve handle.key handle.claimant handle.assignment outcome).toBaseIO
    return ⟨.resolutionAttempted dispatch evidence receipt, outcome⟩
  match outcome with
  | .error result | .ok result => return result

/-- Poll one generation and propose success when the caller accepts the worker's
evidence. The caller supplies the publication or other success policy. -/
def runWith {OperationId Claimant Descriptor Evidence : Type}
    (execution : Execution OperationId Claimant Descriptor) (key : Key)
    (work : Handle OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Handle OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Result (Dispatch OperationId Claimant Descriptor) Evidence) := do
  let classified ← runClassified execution key work fun handle evidence => do
    let accepted ← accept handle evidence
    return if accepted then some .succeeded else none
  return classified.result

/-- Run one generation through the ordinary recoverable completion store. -/
def runOne {OperationId Claimant Descriptor Evidence : Type}
    (store : RecoverableStore OperationId Claimant Descriptor) (key : Key)
    (work : Handle OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Handle OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Result (Dispatch OperationId Claimant Descriptor) Evidence) :=
  runWith store.execution key work accept

end Hydra.Controller.Recoverable
