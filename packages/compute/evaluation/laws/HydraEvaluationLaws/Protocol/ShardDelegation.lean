module

public import HydraEvaluationLaws.Execution.ShardAuthority
public import HydraSessions.AuthorityCall

/-! Shard settlement specializes the retryable authority call. The operation
includes any successors that the settlement would create. -/

namespace Hydra.Protocol.ShardDelegation

open AuthorityCall

section ShardAuthority

open Hydra.Evaluation.ShardAuthority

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
  | cons submission _ ih =>
    exact ih _ (before.perform_preserves_record policy submission.1 operation submission.2 record stored)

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
  have replayed : applySubmission policy recovered submission = (.recorded receipt, recovered) :=
    recovered.perform_replay policy submission.1 submission.2 receipt (retained _ stored)
  obtain ⟨events, visible, trace⟩ := recovered_reply_trace before
    (applySubmission policy before submission).2 recovered _ _ performed cover replayed
  exact ⟨receipt, events, original, replayed, visible, trace⟩

end ShardAuthority

end Hydra.Protocol.ShardDelegation
