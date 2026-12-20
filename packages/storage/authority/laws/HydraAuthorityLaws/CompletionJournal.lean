module

public import HydraAuthority.CompletionJournal
public import HydraAuthorityLaws.Execution.GrantRecovery
import HydraCompletionApi.AuthorizedCompletion
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion

/-! Step-relation and failover replay laws for `Hydra.Completion.Journal`. -/

namespace Hydra.Completion.Journal

open Authorized (Assignment)
open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

public theorem Command.step (state : State OperationId Claimant Descriptor)
    (command : Command OperationId Claimant Descriptor) : State.Step state (command.run state).2 := by
  cases command with
  | reserve key => exact .reserve state key
  | grant key operation request => exact .grant state key operation request
  | resolve key claimant assignment outcome => exact .resolve state key claimant assignment outcome

public theorem steps_of_replay (state : State OperationId Claimant Descriptor)
    (commands : List (Command OperationId Claimant Descriptor)) :
    Relation.ReflTransGen State.Step state (replayFrom state commands) := by
  induction commands generalizing state with
  | nil => exact .refl
  | cons head tail ih =>
    exact (Relation.ReflTransGen.single (head.step state)).trans (ih (head.run state).2)

/-- The suffix extends the history recovered from the prefix by legal steps. -/
public theorem steps_of_append (earlier later : Journal OperationId Claimant Descriptor) :
    Relation.ReflTransGen State.Step earlier.recover (recover (earlier ++ later)) := by
  simpa only [recover, replayFrom_append] using steps_of_replay earlier.recover later

/-- Recovery yields the original descriptor for every current pending assignment. -/
public theorem pending_dispatch_of_recover (journal : Journal OperationId Claimant Descriptor)
    (key : Key) (assignment : Assignment)
    (pending : journal.recover.authority key = .pending (some assignment)) :
    ∃ (operation : OperationId) (request : Request Claimant Descriptor),
      journal.recover.records (key, operation) = some ⟨request, .granted assignment⟩ ∧
      journal.recover.pendingDispatch key =
        some ⟨operation, request.claimant, assignment, request.descriptor⟩ :=
  State.pending_dispatch_of_steps (steps_of_replay .empty journal) key assignment pending

/-- A query for the same grant returns its original receipt after recovery and
any extension of the committed journal. This includes refused comparisons. -/
public theorem replay_grant_of_append (earlier later : Journal OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : earlier.recover.records (key, operation) = some ⟨request, receipt⟩) :
    (recover (earlier ++ later)).grant key operation request =
      (.recorded receipt, recover (earlier ++ later)) :=
  State.replay _ key operation request receipt
    (State.records_survive_steps (steps_of_append earlier later) recorded)

/-- Replaying a superseded grant after restart recovers the received assignment
but leaves a resolution under that assignment stale. -/
public theorem replay_superseded_of_append (earlier later : Journal OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (outcome : Outcome)
    {old newer : Assignment}
    (recorded : earlier.recover.records (key, operation) = some ⟨request, .granted old⟩)
    (assigned : (earlier.recover.authority key).assignment = some newer) (superseded : old < newer) :
    let state := recover (earlier ++ later)
    state.grant key operation request = (.recorded (.granted old), state) ∧
    state.resolve key request.claimant old outcome = (.stale, state) :=
  State.replay_superseded (steps_of_append earlier later) key operation request outcome
    recorded assigned superseded

/-- Forgetting a refused comparison preserves the pending view but changes its retry reply. -/
public theorem forgetting_refusals_changes_retry :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let retry : Command Unit Unit Unit := .grant key () request
    let retained : Journal Unit Unit Unit := [retry, .reserve key]
    let omitted : Journal Unit Unit Unit := [.reserve key]
    retained.recover.authority key = .pending none ∧
      omitted.recover.authority key = .pending none ∧
      retained.recover.pendingDispatch key = none ∧
      omitted.recover.pendingDispatch key = none ∧
      (retained.commit retry).1 = .grant (.recorded .rejected) ∧
      (omitted.commit retry).1 = .grant (.recorded (.granted 0)) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [recover, replayFrom, Command.run, GrantRecovery.State.grant,
      GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty, Function.update_self]
  · simp [recover, replayFrom, Command.run, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      Authorized.State.reserve, Authorized.State.empty, Function.update_self]
  · simp [commit, recover, replayFrom, Command.run, GrantRecovery.State.grant,
      GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      GrantRecovery.Record.classify, Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty,
      Semantics.WithReceipts.updateKey]
  · simp [commit, recover, replayFrom, Command.run, GrantRecovery.State.grant,
      GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty,
      Function.update_self]

end Hydra.Completion.Journal
