module

public import Hydra.Denotation.Prelaunch
public import Hydra.Evaluator.Prelaunch
public import Hydra.Protocol.ShardDelegation
import all Hydra.Protocol.ShardDelegation
import all Init.System.IO
import all Init.System.ST
import Mathlib.Logic.Function.Basic

/-!
One authorized bind-and-seal request to a fixed evaluator journal. The
caller can cut the connection before or after the atomic operation. While
disconnected, another command such as a delayed Start can win an unused
attempt. We assume correlated replies and serialize each call against one
authority snapshot. A replacement authority must retain every winner. We use the
two-role request and correlated reply choreography from ShardDelegation,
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
public abbrev Event := ShardDelegation.Event Request PrelaunchResult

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
public abbrev network (request : Request) := ShardDelegation.network perform request Preserves

/-- Forget which physical step is pending and distinguish the two sorts
of negative replies. -/
public def phase : ShardDelegation.Phase PrelaunchResult → Phase
  | .ready => .ready
  | .awaiting => .awaiting
  | .uncertain => .uncertain
  | .answered .created | .answered .replayed => .excluded
  | .answered .occupied => .occupied
  | .answered .conflict => .conflict

variable {request : Request} {events : List (Option Event)}

/-- Every finite asynchronous exchange projects to a controller session.
Neither side of a cut can change the request carried by a retry. -/
public theorem project_trace {s t : ShardDelegation.World perform request}
    (trace : (network request).MTr s events t) :
    (caller request).MTr (phase s.2.phase) (events.filterMap id) (phase t.2.phase) := by
  induction trace with
  | refl => exact .refl
  | stepL first _ ih =>
    cases first with
    | send => exact .stepL ⟨.submit, rfl⟩ ih
    | retry => exact .stepL ⟨.retry, rfl⟩ ih
    | cutBefore | cutAfter => exact .stepL ⟨.cut, rfl⟩ ih
    | apply | disconnected => exact ih
    | deliver _ answer _ =>
      cases answer with
      | created => exact .stepL ⟨.created, rfl⟩ ih
      | replayed => exact .stepL ⟨.replayed, rfl⟩ ih
      | occupied => exact .stepL ⟨.occupied, rfl⟩ ih
      | conflict => exact .stepL ⟨.conflict, rfl⟩ ih

-- A bare connection's support witness need not mention the actual final
-- history. Reachability gives the stronger correspondence at delivery.
private def Linked (state : ShardDelegation.World perform request) : Prop :=
  match state.2 with
  | .computed reply _ | .answered reply => ∃ before, perform before request = (reply, state.1)
  | _ => True

private theorem linked_trace {s t : ShardDelegation.World perform request}
    (trace : (network request).MTr s events t) (initial : Linked s) : Linked t := by
  induction trace with
  | refl => exact initial
  | stepL first _ ih =>
    apply ih
    cases first with
    | apply performed => exact ⟨_, performed⟩
    | deliver => exact initial
    | _ => trivial

variable {before after : History} {answer : PrelaunchResult}

/-- Each delivered reply has a linearization producing the actual final
history. At that point the projected synchronous endpoints can communicate
the same request and reply for any initial evaluator value. -/
public theorem exchange_trace
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (initial : ShardDelegation.Value Request PrelaunchResult) :
    ∃ prior, perform prior request = (answer, after) ∧
      ∃ final, (ShardDelegation.endpointLts perform prior).MTr (ShardDelegation.initial request initial)
        [.com .worker .parent (.request request), .com .parent .worker (.response request answer)] final ∧
        final.store .worker () = .response request answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨prior, step⟩ := linked_trace trace trivial
  refine ⟨prior, step, ?_⟩
  simpa only [step] using ShardDelegation.exchange_trace (perform := perform) prior request initial

/-- Both positive observations and only those observations correspond to
the exact unused-attempt seal in the history reached by the exchange. -/
public theorem excluded_iff_stopped
    (trace : (network request).MTr (before, .ready) events (after, .answered answer)) :
    phase (.answered answer) = .excluded ↔
      after request.attempt = some (.stopped request.source encodedOutcome) := by
  obtain ⟨prior, step⟩ := linked_trace trace trivial
  have classification : phase (.answered answer) = .excluded ↔
      answer = .created ∨ answer = .replayed := by cases answer <;> simp [phase]
  rw [classification, ← (show (perform prior request).1 = answer from congrArg Prod.fst step),
    ← (show (perform prior request).2 = after from congrArg Prod.snd step)]
  simp only [perform, Function.update_self, prelaunch_won_iff]

/-- After a confirmed exclusion even a different delayed source cannot
acquire launch permission. The matching Start observes an existing binding. -/
public theorem confirmed_fences_start
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (confirmed : phase (.answered answer) = .excluded)
    {recovered : History} (covered : Preserves after recovered) :
    (begin (recovered request.attempt) request.source).1 = .replayed ∧
      ∀ source, (begin (recovered request.attempt) source).1 ≠ .created := by
  rw [covered request.attempt _ ((excluded_iff_stopped trace).mp confirmed)]
  constructor
  · simp [begin]
  · simp [begin_created_iff]

/-- Two confirmed exclusions of one attempt across a preserved history
identify the very same validated profile, binding and operation token. -/
public theorem confirmed_unique
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (confirmed : phase (.answered answer) = .excluded)
    {other : Request} {prior later : History} {reply : PrelaunchResult} {more}
    (second : (network other).MTr (prior, .ready) more (later, .answered reply))
    (again : phase (.answered reply) = .excluded)
    (covered : Preserves after later)
    (same : request.attempt = other.attempt)
    (valid : request.validate = .ok ()) (validOther : other.validate = .ok ()) :
    request = other := by
  have old := covered request.attempt _ ((excluded_iff_stopped trace).mp confirmed)
  rw [same, (excluded_iff_stopped second).mp again] at old
  exact Request.eq_of_source valid validOther same (Winner.stopped.inj (Option.some.inj old.symm)).1

/-- Preserve the entire caller request, including the operation token,
across a cut. Recover a committed exclusion without another state change. -/
public theorem lost_reply_replayed (request : Request) (before recovered : History)
    (unused : before request.attempt = none)
    (covered : Preserves (perform before request).2 recovered) :
    perform recovered request = (.replayed, recovered) ∧
    ∃ events : List (Option Event),
      events.filterMap id = [.call request, .cut request, .call request, .response request .replayed] ∧
      (network request).MTr (before, .ready) events (recovered, .answered .replayed) := by
  have created : perform before request = (.created, (perform before request).2) := by
    simp [perform, unused, prelaunch]
  have recorded : recovered request.attempt = some (.stopped request.source encodedOutcome) := by
    apply covered
    simp [perform, unused, prelaunch]
  have repeated : perform recovered request = (.replayed, recovered) := by
    simp only [perform, recorded, prelaunch, and_self, ↓reduceIte]
    rw [← recorded, Function.update_eq_self]
  exact ⟨repeated, ShardDelegation.recovered_reply_trace before _ recovered _ _ created covered repeated⟩

/-- Two executions with identical controller observations through the cut.
A delayed matching Start can create a producer after a cut before application.
It can only replay after a cut following application. The retry distinguishes
these cases even if the creator never launched a process. -/
public theorem cut_race (request : Request) (before : History) (unused : before request.attempt = none) :
    let committed := (perform before request).2
    let started := Function.update before request.attempt (begin (before request.attempt) request.source).2
    (begin (before request.attempt) request.source).1 = .created ∧
    (begin (committed request.attempt) request.source).1 = .replayed ∧
    (∃ events : List (Option Event),
      events.filterMap id = [.call request, .cut request, .call request, .response request .occupied] ∧
      (network request).MTr (before, .ready) events (started, .answered .occupied)) ∧
    (∃ events : List (Option Event),
      events.filterMap id = [.call request, .cut request, .call request, .response request .replayed] ∧
      (network request).MTr (before, .ready) events (committed, .answered .replayed)) := by
  intro committed started
  have covered : Preserves before started := by
    intro attempt
    by_cases same : attempt = request.attempt
    · subst attempt
      simpa only [started, Function.update_self] using
        (begin_extends (before request.attempt) request.source)
    · simp [started, Function.update_of_ne same, Extends]
  have occupied : perform started request = (.occupied, started) := by
    simp [perform, started, unused, begin, prelaunch]
  refine ⟨(begin_created_iff ..).mpr unused, by simp [committed, perform, unused, prelaunch, begin], ?_,
    (lost_reply_replayed request before committed unused (fun _ _ stored => stored)).2⟩
  refine ⟨[some (.call request), some (.cut request), none, some (.call request), none,
    some (.response request .occupied)], rfl, ?_⟩
  exact .stepL (.send before) (.stepL (.cutBefore before)
    (.stepL (.disconnected covered) (.stepL (.retry started)
    (.stepL (.apply occupied) (.stepL (.deliver started PrelaunchResult.occupied ⟨started, started, occupied⟩) .refl)))))

end Hydra.Protocol.EvaluationPrelaunch
