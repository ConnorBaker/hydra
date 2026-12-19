module

public import HydraAdmission.ReservationGrantTrace
public import HydraAuthoritySession.Protocol.ReservationGrant
import all HydraAdmission.ReservationGrantTrace
import all HydraAuthoritySession.Protocol.ReservationGrant

namespace Hydra.Controller.ReservationGrantTrace

open Cslib
open Hydra.Completion (ReservedStore)
open Hydra.Protocol.ReservationGrant (Proposal Event Phase planner)
open Hydra.ReservedGrant (Result)

variable {OperationId Claimant Descriptor Decision Read Input : Type}
variable {proposal : Proposal OperationId Claimant Descriptor}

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
