module

public import HydraEvaluationApi.Prelaunch.Model
public import HydraEvaluationApi.Prelaunch
public import HydraSessions.AuthorityCall
import all HydraSessions.AuthorityCall
import all Init.System.IO
import all Init.System.ST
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

open Cslib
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

/-- On a validated request the actual provider passes precisely the
attempt, source and outcome of the reference transition to the supplied
journal. This equation leaves its I/O effects and failures intact. -/
public theorem apply_validated (commit : Hydra.Evaluator.Journal.Prelaunch ByteArray ByteArray)
    (request : Request) (valid : request.validate = .ok ()) :
    Hydra.Evaluator.Prelaunch.apply commit request =
      commit request.attempt request.source encodedOutcome := by
  rw [Hydra.Evaluator.Prelaunch.apply, valid]
  rfl

/-- The caller's knowledge after submitting one immutable request. -/
public inductive Phase where
  /-- The controller can submit the original request. -/
  | ready
  /-- The request is outstanding. -/
  | awaiting
  /-- A cut left the authority effect unknown. -/
  | uncertain
  /-- The unused-attempt seal won. -/
  | excluded
  /-- An ordinary begin had already acquired this attempt. -/
  | occupied
  /-- The existing binding or prelaunch outcome differs. -/
  | conflict

/-- Only an original or replayed prelaunch win excludes a producer. -/
public inductive Message : Phase → Phase → Type where
  /-- Submit the request for the first time. -/
  | submit : Message .ready .awaiting
  /-- Lose the connection before receiving a reply. -/
  | cut : Message .awaiting .uncertain
  /-- Repeat the exact request. -/
  | retry : Message .uncertain .awaiting
  /-- Observe the atomic binding and zero-report seal. -/
  | created : Message .awaiting .excluded
  /-- Recover the same winning prelaunch decision. -/
  | replayed : Message .awaiting .excluded
  /-- Observe that an ordinary begin won for this source. -/
  | occupied : Message .awaiting .occupied
  /-- Observe an incompatible retained decision. -/
  | conflict : Message .awaiting .conflict

/-- Every visible event retains the complete original request. -/
public abbrev Event := AuthorityCall.Event Request PrelaunchResult

private def Message.event (request : Request) {s t : Phase} : Message s t → Event
  | .submit | .retry => .call request
  | .cut => .cut request
  | .created => .response request .created
  | .replayed => .response request .replayed
  | .occupied => .response request .occupied
  | .conflict => .response request .conflict

/-- The controller's local session for this request. -/
public def caller (request : Request) : LTS Phase Event :=
  ⟨fun s event t => ∃ message : Message s t, message.event request = event⟩

/-- Authority application is hidden and only a delivered reply confirms it. -/
public abbrev network (request : Request) := AuthorityCall.network perform request Preserves

/-- Forget which physical step is pending and distinguish the two sorts
of negative replies. -/
public def phase : AuthorityCall.Phase PrelaunchResult → Phase
  | .ready => .ready
  | .awaiting => .awaiting
  | .uncertain => .uncertain
  | .answered .created | .answered .replayed => .excluded
  | .answered .occupied => .occupied
  | .answered .conflict => .conflict

variable {request : Request} {events : List (Option Event)}

/-- Every finite asynchronous exchange projects to a controller session.
Neither side of a cut can change the request carried by a retry. -/
public theorem project_trace {s t : AuthorityCall.World perform request}
    (trace : (network request).MTr s events t) :
    (caller request).MTr (phase s.2.phase) (events.filterMap id) (phase t.2.phase) := by
  have sim : (AuthorityCall.caller request (AuthorityCall.Supports perform request)).IsSimulationMap
      (caller request) phase := by
    rintro _ _ _ ⟨msg, rfl⟩
    cases msg with
    | request => exact ⟨.submit, rfl⟩
    | transportCut => exact ⟨.cut, rfl⟩
    | retry => exact ⟨.retry, rfl⟩
    | response reply _ =>
      cases reply with
      | created => exact ⟨.created, rfl⟩
      | replayed => exact ⟨.replayed, rfl⟩
      | occupied => exact ⟨.occupied, rfl⟩
      | conflict => exact ⟨.conflict, rfl⟩
  exact sim.sim_trace (AuthorityCall.trace_projection trace)

variable {before after : History} {answer : PrelaunchResult}

/-- Each delivered reply has a linearization producing the actual final
history. At that point the projected synchronous endpoints can communicate
the same request and reply for any initial evaluator value. -/
public theorem exchange_trace
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (initial : AuthorityCall.Value Request PrelaunchResult) :
    ∃ prior, perform prior request = (answer, after) ∧
      ∃ final, (AuthorityCall.endpointLts (Request := Request) (Reply := PrelaunchResult)).MTr
        (AuthorityCall.initial (fun q answer => (perform prior q).1 = answer) request initial)
        [.com .client .service (.request request : AuthorityCall.Value Request PrelaunchResult),
         .com .service .client (.response request answer : AuthorityCall.Value Request PrelaunchResult)] final ∧
        final.store .client () = .response request answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨prior, _, step⟩ := AuthorityCall.delivered_at trace (.inl rfl)
  refine ⟨prior, step, ?_⟩
  simpa only [step] using AuthorityCall.exchange_trace (perform := perform) prior request initial


end Hydra.Protocol.EvaluationPrelaunch
