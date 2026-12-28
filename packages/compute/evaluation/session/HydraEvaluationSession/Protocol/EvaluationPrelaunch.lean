module

public import HydraEvaluationApi.Prelaunch.Model
public import HydraEvaluationApi.Prelaunch
public import HydraSessions.AuthorityCall
import Mathlib.Logic.Function.Basic

/-!
One authorized bind-and-seal request to a fixed evaluator journal. The
caller can cut the connection before or after the atomic operation. While
disconnected, another command such as a delayed Start can win an unused
attempt. We assume correlated replies and serialize each call against one
authority snapshot. A replacement authority must retain every winner. We use the
two-role request and correlated reply choreography from AuthorityCall,
with the controller as sender and the evaluator as authority.

These traces start after profile and token validation. Missing support,
refusal before arbitration and transport failure provide no positive
receipt. Physical quiescence of a producer that won remains independent.
-/

namespace Hydra.Protocol.EvaluationPrelaunch

open Hydra.Evaluation.Prelaunch
open Hydra.Evaluator.Journal (Attempt PrelaunchResult)
open Hydra.Evaluator.Prelaunch (Request encodedOutcome)

/-- Only the first binding matters for this protocol. -/
public abbrev History := Attempt → Option (Winner ByteArray ByteArray)

/-- A covered journal change can bind other attempts and fill unused ones. -/
public def Preserves (before after : History) : Prop :=
  ∀ attempt, Extends (before attempt) (after attempt)

/-- Apply the reference operation to the precise attempt and attributed
source used by the provider. -/
public def perform (before : History) (request : Request) : PrelaunchResult × History :=
  let (answer, next) := prelaunch (before request.attempt) request.source encodedOutcome
  (answer, Function.update before request.attempt next)

/-- Authority application is hidden and only a delivered reply confirms it. -/
public abbrev network (request : Request) := AuthorityCall.network perform request Preserves

variable {request : Request} {events : List (Option (AuthorityCall.Event Request (fun _ => PrelaunchResult)))}

variable {before after : History} {answer : PrelaunchResult}

/-- Each delivered reply has a linearization producing the actual final
history. At that point the projected synchronous endpoints can communicate
the same request and reply for any initial evaluator value. -/
public theorem exchange_trace
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (initial : AuthorityCall.Value Request (fun _ => PrelaunchResult)) :
    ∃ prior, perform prior request = (answer, after) ∧
      AuthorityCall.Exchange (fun q r => (perform prior q).1 = r) request answer initial := by
  obtain ⟨prior, _, step⟩ := AuthorityCall.delivered_at trace (.inl rfl)
  refine ⟨prior, step, ?_⟩
  simpa only [step] using AuthorityCall.exchange_trace (perform := perform) prior request initial

end Hydra.Protocol.EvaluationPrelaunch
