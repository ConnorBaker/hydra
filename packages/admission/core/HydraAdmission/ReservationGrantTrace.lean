module

public import HydraCompletionApi.Reserved
public import HydraAuthority.Protocol.ReservationGrant
import all HydraAuthority.Protocol.ReservationGrant

/-! Observe actual calls to reservation authority in the planner's session. -/

namespace Hydra.Controller.ReservationGrantTrace

open Cslib
open Hydra.Completion (ReservedStore)
open Hydra.Protocol.ReservationGrant (Proposal Event Phase planner)
open Hydra.ReservedGrant (Result)

/-- An observation after which this planner can repeat its original proposal. -/
public inductive RetryReason where
  | uncertain (cause : IO.Error)
  | reservationRefused

private def RetryReason.result : RetryReason → Except IO.Error Result
  | .uncertain cause => .error cause
  | .reservationRefused => .ok .reservationRefused

variable {OperationId Claimant Descriptor Decision Read : Type}

private structure RunData (proposal : Proposal OperationId Claimant Descriptor) where
  /-- Reissue the original grant without retaining access to completion or settlement. -/
  action : IO Result
  retries : Array RetryReason
  result : Except IO.Error Result

-- A private constructor alone still permits construction by field types.
private opaque representation (proposal : Proposal OperationId Claimant Descriptor) :
    Σ carrier : Type, RunData proposal ≃ carrier := ⟨_, Equiv.refl _⟩

/-- A planner's finite sequence of calls in one authority scope. Each submission
uses the indexed proposal and the store supplied to the initial call. Errors
retain the original I/O cause and leave the operation's effect uncertain. -/
public def Run (proposal : Proposal OperationId Claimant Descriptor) := (representation proposal).1

variable {proposal : Proposal OperationId Claimant Descriptor}

private def data (trace : Run proposal) : RunData proposal :=
  (representation proposal).2.symm trace

/-- Why each call before the last one was retried, in order. -/
public def Run.retries (trace : Run proposal) : Array RetryReason := (data trace).retries

/-- The exact return value or I/O error from the most recent call. -/
public def Run.result (trace : Run proposal) : Except IO.Error Result := (data trace).result

private def submit (action : IO Result)
    (proposal : Proposal OperationId Claimant Descriptor) (retries : Array RetryReason) :
    BaseIO (Run proposal) := do
  let result ← action.toBaseIO
  return (representation proposal).2 ⟨action, retries, result⟩

/-- Submit the full proposal once through the supplied store. -/
public def run (store : ReservedStore OperationId Claimant Descriptor Decision Read)
    (proposal : Proposal OperationId Claimant Descriptor) : BaseIO (Run proposal) :=
  submit (store.grant proposal.key proposal.operation proposal.request) proposal #[]

/-- Retry under the bound authority after a refused reservation or uncertain
call. An observed comparison or conflict ends this session. The caller arranges
any wait or change in capacity before choosing to retry. -/
public def Run.retry (previous : Run proposal) : BaseIO (Option (Run proposal)) := do
  let reason ← match previous.result with
    | .error cause => pure (.uncertain cause)
    | .ok .reservationRefused => pure .reservationRefused
    | .ok (.grant _) => return none
  return some (← submit (data previous).action proposal (previous.retries.push reason))

variable {Input : Type}

private def resultEvent (input : Input) : Except IO.Error Result → Event Input
  | .ok answer => .response input answer
  | .error _ => .transportCut input

private def resultPhase (input : Input) : Except IO.Error Result → Phase Input
  | .ok (.grant answer) => .answered input answer
  | .ok .reservationRefused => .reservationRefused input
  | .error _ => .uncertain input

private def eventsAfterCall (input : Input) (retries : List RetryReason)
    (result : Except IO.Error Result) : List (Event Input) :=
  retries.flatMap (fun reason => [resultEvent input reason.result, .call input]) ++
    [resultEvent input result]

/-- Project the attempted calls and their visible replies or uncertain outcomes.
The original I/O diagnostics remain available on the run. -/
public def Run.events (trace : Run proposal) : List (Event (Proposal OperationId Claimant Descriptor)) :=
  .call proposal :: eventsAfterCall proposal trace.retries.toList trace.result

/-- The planner phase following the last observation. -/
public def Run.phase (trace : Run proposal) : Phase (Proposal OperationId Claimant Descriptor) :=
  resultPhase proposal trace.result

private theorem observedResult (Observed : Input → Result → Prop) (input : Input)
    (result : Except IO.Error Result)
    (heard : ∀ answer, result = .ok answer → Observed input answer) :
    (planner Observed).MTr (.awaiting input) [resultEvent input result] (resultPhase input result) := by
  cases result with
  | error cause =>
    exact .stepL ⟨.transportCut input, rfl⟩ .refl
  | ok result =>
    cases result with
    | reservationRefused =>
      exact .stepL ⟨.refused input (heard .reservationRefused rfl), rfl⟩ .refl
    | grant answer =>
      exact .stepL ⟨.reply input answer (heard (.grant answer) rfl), rfl⟩ .refl

private theorem observedRetries (Observed : Input → Result → Prop) (input : Input)
    (retries : List RetryReason) (result : Except IO.Error Result)
    (heard : ∀ answer, .response input answer ∈ eventsAfterCall input retries result →
      Observed input answer) :
    (planner Observed).MTr (.awaiting input) (eventsAfterCall input retries result)
      (resultPhase input result) := by
  induction retries with
  | nil =>
    apply observedResult Observed input result
    intro answer observation
    exact heard answer (by simp [eventsAfterCall, observation, resultEvent])
  | cons reason later laterTrace =>
    have tail := laterTrace (fun answer member => heard answer
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))
    cases reason with
    | uncertain cause =>
      exact .stepL ⟨.transportCut input, rfl⟩ (.stepL ⟨.retryUncertain input, rfl⟩ tail)
    | reservationRefused =>
      have refusal := heard .reservationRefused (by simp [eventsAfterCall, RetryReason.result, resultEvent])
      exact .stepL ⟨.refused input refusal, rfl⟩ (.stepL ⟨.retryReservation input, rfl⟩ tail)

/-- The observed sequence follows the planner session given a justification
for each returned response. A transport cut needs no response witness. This
argument makes no claim about when the store committed relative to a cut. -/
public theorem Run.plannerTrace (trace : Run proposal)
    (Observed : Proposal OperationId Claimant Descriptor → Result → Prop)
    (heard : ∀ answer, .response proposal answer ∈ trace.events → Observed proposal answer) :
    (planner Observed).MTr (.ready proposal) trace.events trace.phase :=
  .stepL ⟨.request proposal, rfl⟩ <|
    observedRetries Observed proposal trace.retries.toList trace.result fun answer member =>
      heard answer (List.mem_cons_of_mem _ member)

end Hydra.Controller.ReservationGrantTrace
