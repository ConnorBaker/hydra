module

public import HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraEvaluationLaws.Prelaunch
import all HydraEvaluationSession.Protocol.EvaluationPrelaunch
import HydraFoundationProof.WP

namespace Hydra.Protocol.EvaluationPrelaunch

open Hydra.Evaluation.Prelaunch
open Hydra.Evaluator.Journal (Attempt PrelaunchResult)
open Hydra.Evaluator.Prelaunch (Request encodedOutcome)

variable {before after : History} {answer : PrelaunchResult} {request : Request} {events : List (Option Event)}

/-- Both positive observations and only those observations correspond to
the exact unused-attempt seal in the history reached by the exchange. -/
public theorem excluded_iff_stopped
    (trace : (network request).MTr (before, .ready) events (after, .answered answer)) :
    phase (.answered answer) = .excluded ↔
      after request.attempt = some (.stopped request.source encodedOutcome) := by
  obtain ⟨prior, _, step⟩ := AuthorityCall.delivered_at trace (.inl rfl)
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
  exact ⟨repeated, AuthorityCall.recovered_reply_trace before _ recovered _ _ created covered repeated⟩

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

/-- On a validated request the actual provider passes precisely the
attempt, source and outcome of the reference transition to the supplied
journal. This equation leaves its I/O effects and failures intact. -/
public theorem apply_validated (commit : Hydra.Evaluator.Journal.Prelaunch ByteArray ByteArray)
    (request : Request) (valid : request.validate = .ok ()) :
    Hydra.Evaluator.Prelaunch.apply commit request =
      commit request.attempt request.source encodedOutcome := by
  rw [Hydra.Evaluator.Prelaunch.apply, valid]
  change (IO.ofExcept (Except.ok () : Except String Unit) >>=
    fun _ => commit request.attempt request.source encodedOutcome) = _
  rw [Hydra.WP.IO.ofExcept_ok_eq, pure_bind]

end Hydra.Protocol.EvaluationPrelaunch
