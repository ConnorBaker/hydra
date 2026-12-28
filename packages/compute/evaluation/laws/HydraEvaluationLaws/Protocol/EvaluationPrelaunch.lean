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

variable {before after : History} {answer : PrelaunchResult} {request : Request}
  {events : List (Option (AuthorityCall.Event Request (fun _ => PrelaunchResult)))}

/-- Both positive observations and only those observations correspond to
the exact unused-attempt seal in the history reached by the exchange. -/
private theorem excluded_iff_stopped
    (trace : (network request).MTr (before, .ready) events (after, .answered answer)) :
    (answer = .created ∨ answer = .replayed) ↔
      after request.attempt = some (.stopped request.source encodedOutcome) := by
  obtain ⟨prior, _, step⟩ := AuthorityCall.delivered_at trace (.inl rfl)
  rw [← (show (perform prior request).1 = answer from congrArg Prod.fst step),
    ← (show (perform prior request).2 = after from congrArg Prod.snd step)]
  simp only [perform, Function.update_self, prelaunch_won_iff]

/-- After a confirmed exclusion even a different delayed source cannot
acquire launch permission. The matching Start observes an existing binding. -/
public theorem confirmed_fences_start
    (trace : (network request).MTr (before, .ready) events (after, .answered answer))
    (confirmed : answer = .created ∨ answer = .replayed)
    {recovered : History} (covered : Preserves after recovered) :
    (begin (recovered request.attempt) request.source).1 = .replayed ∧
      ∀ source, (begin (recovered request.attempt) source).1 ≠ .created := by
  rw [covered request.attempt _ ((excluded_iff_stopped trace).mp confirmed)]
  exact ⟨by simp [begin], by simp [begin_created_iff]⟩

/-- Preserve the entire caller request, including the operation token,
across a cut. Recover a committed exclusion without another state change. -/
public theorem lost_reply_replayed (request : Request) (before recovered : History)
    (unused : before request.attempt = none)
    (covered : Preserves (perform before request).2 recovered) :
    perform recovered request = (.replayed, recovered) ∧
    ∃ events : List (Option (AuthorityCall.Event Request (fun _ => PrelaunchResult))),
      events.filterMap id = [.call request, .cut request, .call request, .response request .replayed] ∧
      (network request).MTr (before, .ready) events (recovered, .answered .replayed) := by
  have created : perform before request = (.created, (perform before request).2) := by simp [perform, unused, prelaunch]
  have recorded : recovered request.attempt = some (.stopped request.source encodedOutcome) :=
    covered _ _ (by simp [perform, unused, prelaunch])
  have repeated : perform recovered request = (.replayed, recovered) := by
    simp only [perform, recorded, prelaunch, and_self, ↓reduceIte]; rw [← recorded, Function.update_eq_self]
  exact ⟨repeated, AuthorityCall.recovered_reply_trace before _ recovered _ _ created covered repeated⟩

/-- The same visible cut can precede application. An ordinary Start for the
same source may then acquire launch permission; retry observes occupancy,
not a replayed exclusion. -/
public theorem cut_before_start_wins (request : Request) (before : History)
    (unused : before request.attempt = none) :
    let started := begin (before request.attempt) request.source
    let recovered := Function.update before request.attempt started.2
    started.1 = .created ∧ perform recovered request = (.occupied, recovered) ∧
    ∃ events : List (Option (AuthorityCall.Event Request (fun _ => PrelaunchResult))),
      events.filterMap id = [.call request, .cut request, .call request, .response request .occupied] ∧
      (network request).MTr (before, .ready) events (recovered, .answered .occupied) := by
  intro started recovered
  have covered : Preserves before recovered := by
    intro attempt
    by_cases same : attempt = request.attempt
    · subst attempt; rw [show recovered request.attempt = started.2 from Function.update_self ..]
      exact begin_extends (before request.attempt) request.source
    · rw [show recovered attempt = before attempt from Function.update_of_ne same ..]
      exact fun _ h => h
  have won : recovered request.attempt = some (.producer request.source) := by
    simp [recovered, started, unused, begin]
  have retry : perform recovered request = (.occupied, recovered) := by
    simp only [perform, won, prelaunch, ↓reduceIte]; rw [← won, Function.update_eq_self]
  refine ⟨(begin_created_iff ..).mpr unused, retry,
    [some (.call request), some (.cut request), none, some (.call request), none,
      some (.response request .occupied)], rfl, ?_⟩
  exact AuthorityCall.interrupted_retry_trace covered retry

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
