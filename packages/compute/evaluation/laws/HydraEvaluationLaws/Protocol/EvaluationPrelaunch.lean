module

public import HydraEvaluationSession.Protocol.EvaluationPrelaunch
public import HydraEvaluationLaws.Prelaunch
public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraSessions.AuthorityCall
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
  rw [show phase (.answered answer) = .excluded ↔ answer = .created ∨ answer = .replayed by cases answer <;> simp [phase],
    ← (show (perform prior request).1 = answer from congrArg Prod.fst step),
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
  exact ⟨by simp [begin], by simp [begin_created_iff]⟩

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
  have created : perform before request = (.created, (perform before request).2) := by simp [perform, unused, prelaunch]
  have recorded : recovered request.attempt = some (.stopped request.source encodedOutcome) :=
    covered _ _ (by simp [perform, unused, prelaunch])
  have repeated : perform recovered request = (.replayed, recovered) := by
    simp only [perform, recorded, prelaunch, and_self, ↓reduceIte]; rw [← recorded, Function.update_eq_self]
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
  have covered : Preserves before started := fun attempt => by
    by_cases same : attempt = request.attempt
    · subst attempt; simpa only [started, Function.update_self] using begin_extends (before request.attempt) request.source
    · simp [started, Function.update_of_ne same, Extends]
  have occupied : perform started request = (.occupied, started) := by simp [perform, started, unused, begin, prelaunch]
  refine ⟨(begin_created_iff ..).mpr unused, by simp [committed, perform, unused, prelaunch, begin],
    ⟨[some (.call request), some (.cut request), none, some (.call request), none, some (.response request .occupied)], rfl,
      .stepL (.send before) (.stepL (.cutBefore before) (.stepL (.disconnected covered) (.stepL (.retry started)
        (.stepL (.apply occupied) (.stepL (.deliver started PrelaunchResult.occupied ⟨started, started, occupied⟩) .refl)))))⟩,
    (lost_reply_replayed request before committed unused (fun _ _ stored => stored)).2⟩

/-- On a validated request the actual provider passes precisely the
attempt, source and outcome of the reference transition to the supplied
journal. This equation leaves its I/O effects and failures intact. -/
public theorem apply_validated (commit : Hydra.Evaluator.Journal.Prelaunch ByteArray ByteArray)
    (request : Request) (valid : request.validate = .ok ()) :
    Hydra.Evaluator.Prelaunch.apply commit request =
      commit request.attempt request.source encodedOutcome := by
  rw [Hydra.Evaluator.Prelaunch.apply, valid]; rw [show (IO.ofExcept (Except.ok () : Except String Unit) >>=
    fun _ => commit request.attempt request.source encodedOutcome) = _ from rfl, Hydra.WP.IO.ofExcept_ok_eq, pure_bind]

end Hydra.Protocol.EvaluationPrelaunch

/-! Shard settlement specializes the retryable authority call. The operation
includes any successors that the settlement would create. -/

namespace Hydra.Protocol.ShardDelegation

open AuthorityCall Hydra.Evaluation.ShardAuthority

variable {Operation Id Worker Scope Evidence Name : Type} [DecidableEq Operation] [DecidableEq Id]

/-- The operation identity and all original command arguments from one
parent invocation. -/
public abbrev Submission (Operation Id Worker Scope Evidence : Type) :=
  Operation × Command Id Worker Scope Evidence

/-- Apply the reference shard authority operation delivered in a submission. -/
public noncomputable def applySubmission (policy : Policy Id Worker Scope Evidence Name)
    (state : State Operation Id Worker Scope Evidence Name)
    (submission : Submission Operation Id Worker Scope Evidence) :
    Hydra.Evaluation.ShardAuthority.Reply Worker × State Operation Id Worker Scope Evidence Name :=
  state.perform policy submission.1 submission.2

/-- Any finite sequence of subsequent parent operations preserves the record
for a previous submission. This supplies the retention premise when the
intervening state changes consist entirely of modeled operations. -/
public theorem record_survives_commands (policy : Policy Id Worker Scope Evidence Name)
    (before : State Operation Id Worker Scope Evidence Name)
    (commands : List (Submission Operation Id Worker Scope Evidence))
    (operation : Operation) (record : Record Id Worker Scope Evidence)
    (stored : before.records operation = some record) :
    (commands.foldl (fun state submission => (applySubmission policy state submission).2)
      before).records operation = some record := by
  induction commands generalizing before with
  | nil => exact stored
  | cons s _ ih => exact ih _ (before.perform_preserves_record policy s.1 operation s.2 record stored)

/-- A first parent application records the original reply even if delivery
fails. Any covered authority change that retains that record permits an
exact retry with the original receipt and no second change. This includes
recorded refusals and settlements with delegated successors. -/
public theorem exact_receipt_after_cut (policy : Policy Id Worker Scope Evidence Name)
    (submission : Submission Operation Id Worker Scope Evidence)
    (before recovered : State Operation Id Worker Scope Evidence Name)
    (advance : State Operation Id Worker Scope Evidence Name →
      State Operation Id Worker Scope Evidence Name → Prop)
    (fresh : before.records submission.1 = none)
    (cover : advance (applySubmission policy before submission).2 recovered)
    (retained : ∀ record, (applySubmission policy before submission).2.records submission.1 = some record →
      recovered.records submission.1 = some record) :
    ∃ receipt events, (applySubmission policy before submission).1 = .recorded receipt ∧
      applySubmission policy recovered submission = (.recorded receipt, recovered) ∧
      events.filterMap id = [.call submission, .cut submission, .call submission,
        .response submission (.recorded receipt)] ∧
      (network (applySubmission policy) submission advance).MTr (before, .ready) events
        (recovered, .answered (.recorded receipt)) := by
  obtain ⟨receipt, original, stored⟩ := before.perform_remembers policy submission.1 submission.2 fresh
  have performed : applySubmission policy before submission =
      (.recorded receipt, (applySubmission policy before submission).2) := Prod.ext original rfl
  have replayed := recovered.perform_replay policy submission.1 submission.2 receipt (retained _ stored)
  obtain ⟨events, visible, trace⟩ := recovered_reply_trace before
    (applySubmission policy before submission).2 recovered _ _ performed cover replayed
  exact ⟨receipt, events, original, replayed, visible, trace⟩

end Hydra.Protocol.ShardDelegation
