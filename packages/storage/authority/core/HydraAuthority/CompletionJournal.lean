module

public import HydraCompletionApi.GrantRecovery
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionApi.Completion

/-!
# Completion from a committed journal

An ordered journal can represent the authority state and its immutable grant
receipts. Recovery executes the same commands from the empty state in commit
order. In particular, a first comparison that refuses a grant must be
represented, since it fixes the answer to retries of that operation.

The journal is given as a committed sequence. A storage implementation must
establish that its appends, durability, and concurrent observations preserve
that sequence under its supported faults. The implementation chooses its
physical storage format and how to order independent requests.
-/

namespace Hydra.Completion

open Authorized (Assignment)
open GrantRecovery (Dispatch Receipt Request State)

namespace Journal

/-- A state-changing command or a replay of an earlier command. -/
public inductive Command (OperationId Claimant Descriptor : Type*) where
  /-- Reserve a request generation. -/
  | reserve (key : Key)
  /-- Compare and assign, retaining the original result for this operation. -/
  | grant (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)
  /-- Submit a terminal decision under assignment authority. -/
  | resolve (key : Key) (claimant : Claimant) (assignment : Assignment) (outcome : Outcome)

/-- The response to one journaled command, in command order. -/
public inductive Reply where
  /-- Confirmation of the reservation operation. -/
  | reserved
  /-- A grant response or replay receipt. -/
  | grant (result : GrantRecovery.Result)
  /-- A guarded resolution response. -/
  | resolve (result : Authorized.ResolveResult)
  deriving DecidableEq, BEq, Repr

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Execute a command in the recoverable authority model. -/
@[expose] public def Command.run (command : Command OperationId Claimant Descriptor)
    (state : State OperationId Claimant Descriptor) : Reply × State OperationId Claimant Descriptor :=
  match command with
  | .reserve key => (.reserved, state.reserve key)
  | .grant key operation request => (state.grant key operation request).map .grant id
  | .resolve key claimant assignment outcome =>
    (state.resolve key claimant assignment outcome).map .resolve id

private theorem Command.step (state : State OperationId Claimant Descriptor)
    (command : Command OperationId Claimant Descriptor) : State.Step state (command.run state).2 := by
  cases command with
  | reserve key => exact .reserve state key
  | grant key operation request => exact .grant state key operation request
  | resolve key claimant assignment outcome => exact .resolve state key claimant assignment outcome

/-- Apply a committed sequence to a checkpoint state. -/
@[expose] public def replayFrom (state : State OperationId Claimant Descriptor)
    (commands : List (Command OperationId Claimant Descriptor)) : State OperationId Claimant Descriptor :=
  commands.foldl (fun current command => (command.run current).2) state

/-- Reconstruct each command's response by replaying from the supplied checkpoint. -/
@[expose] public def repliesFrom (state : State OperationId Claimant Descriptor) :
    List (Command OperationId Claimant Descriptor) → List Reply
  | [] => []
  | command :: rest =>
    let (reply, state') := command.run state
    reply :: repliesFrom state' rest

/-- Replay may start from a state recovered for the committed prefix. -/
public theorem replayFrom_append (state : State OperationId Claimant Descriptor)
    (earlier later : List (Command OperationId Claimant Descriptor)) :
    replayFrom state (earlier ++ later) = replayFrom (replayFrom state earlier) later := by
  exact List.foldl_append

/-- Restarting after the prefix preserves all responses to the suffix, including
the original classifications of retried commands. -/
public theorem repliesFrom_append (state : State OperationId Claimant Descriptor)
    (earlier later : List (Command OperationId Claimant Descriptor)) :
    repliesFrom state (earlier ++ later) =
      repliesFrom state earlier ++ repliesFrom (replayFrom state earlier) later := by
  induction earlier generalizing state with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append, repliesFrom, replayFrom, List.foldl_cons]
    exact congrArg (List.cons (head.run state).1) (ih (head.run state).2)

private theorem steps_of_replay (state : State OperationId Claimant Descriptor)
    (commands : List (Command OperationId Claimant Descriptor)) :
    Relation.ReflTransGen State.Step state (replayFrom state commands) := by
  induction commands generalizing state with
  | nil => exact .refl
  | cons head tail ih =>
    exact (Relation.ReflTransGen.single (head.step state)).trans (ih (head.run state).2)

end Journal

/-- A finite ordered journal of committed completion commands. -/
public abbrev Journal (OperationId Claimant Descriptor : Type*) :=
  List (Journal.Command OperationId Claimant Descriptor)

namespace Journal

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Interpret the committed command log as recoverable completion state. -/
@[expose] public def recover (journal : Journal OperationId Claimant Descriptor) : State OperationId Claimant Descriptor :=
  replayFrom .empty journal

/-- Model a committed append and its reply. A backend returns that reply when
the append satisfies the service's durability contract. -/
@[expose] public def commit (journal : Journal OperationId Claimant Descriptor)
    (command : Command OperationId Claimant Descriptor) : Reply × Journal OperationId Claimant Descriptor :=
  ((command.run journal.recover).1, journal ++ [command])

/-- Interpreting a journal append gives the same response and next state as
executing the command on the interpreted state. -/
public theorem commit_refines (journal : Journal OperationId Claimant Descriptor)
    (command : Command OperationId Claimant Descriptor) :
    (journal.commit command).map id recover = command.run journal.recover := by
  apply Prod.ext
  · rfl
  · exact replayFrom_append _ journal [command]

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
      Function.update_self]
  · simp [commit, recover, replayFrom, Command.run, GrantRecovery.State.grant,
      GrantRecovery.State.remember, GrantRecovery.State.reserve, GrantRecovery.State.empty,
      Authorized.State.assign, Authorized.State.reserve, Authorized.State.empty,
      Function.update_self]

end Journal

end Hydra.Completion
