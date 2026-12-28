module

public import HydraCompletionApi.GrantRecovery
public import HydraFoundationAlgebras.MealyLog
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
open GrantRecovery (Request State)

namespace Journal

/-- A state-changing command or a replay of an earlier command, parameterized
over the terminal outcome type. -/
public inductive Command (OperationId Claimant Descriptor : Type*)
    (Outcome : Type* := by exact Hydra.Completion.Outcome) where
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

variable {OperationId Claimant Descriptor Outcome : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Execute a command in the recoverable authority model parameterized by outcome. -/
@[expose] public def Command.run [DecidableEq Outcome]
    (command : Command OperationId Claimant Descriptor Outcome)
    (state : State OperationId Claimant Descriptor Outcome) :
    Reply × State OperationId Claimant Descriptor Outcome :=
  match command with
  | .reserve key => (.reserved, state.reserve key)
  | .grant key operation request => (state.grant key operation request).map .grant id
  | .resolve key claimant assignment outcome =>
    (state.resolve key claimant assignment outcome).map .resolve id

end Journal

/-- A finite ordered journal of committed completion commands parameterized by outcome. -/
public abbrev Journal (OperationId Claimant Descriptor : Type*)
    (Outcome : Type* := by exact Hydra.Completion.Outcome) :=
  List (Journal.Command OperationId Claimant Descriptor Outcome)

namespace Journal

variable {OperationId Claimant Descriptor Outcome : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor] [DecidableEq Outcome]

/-- The recoverable completion state machine parameterized by outcome. -/
@[expose] public def machine :
    Hydra.Semantics.MealyLog.Machine
      (Journal.Command OperationId Claimant Descriptor Outcome)
      (State OperationId Claimant Descriptor Outcome)
      Journal.Reply :=
  ⟨.empty, Journal.Command.run⟩

/-- Replay `commands` starting from an arbitrary authority `state`. -/
public abbrev replayFrom (state : State OperationId Claimant Descriptor Outcome)
    (commands : List (Journal.Command OperationId Claimant Descriptor Outcome)) :
    State OperationId Claimant Descriptor Outcome :=
  Hydra.Semantics.MealyLog.replayFrom Journal.Command.run state commands

/-- Collect replies emitted while replaying `commands` starting from `state`. -/
public abbrev repliesFrom (state : State OperationId Claimant Descriptor Outcome)
    (commands : List (Journal.Command OperationId Claimant Descriptor Outcome)) : List Journal.Reply :=
  Hydra.Semantics.MealyLog.repliesFrom Journal.Command.run state commands

/-- Replay may start from a state recovered for the committed prefix. -/
public theorem replayFrom_append (state : State OperationId Claimant Descriptor Outcome)
    (earlier later : List (Journal.Command OperationId Claimant Descriptor Outcome)) :
    replayFrom state (earlier ++ later) = replayFrom (replayFrom state earlier) later :=
  Hydra.Semantics.MealyLog.replayFrom_append Journal.Command.run state earlier later

/-- Restarting after the prefix preserves all responses to the suffix, including
the original classifications of retried commands. -/
public theorem repliesFrom_append (state : State OperationId Claimant Descriptor Outcome)
    (earlier later : List (Journal.Command OperationId Claimant Descriptor Outcome)) :
    repliesFrom state (earlier ++ later) =
      repliesFrom state earlier ++ repliesFrom (replayFrom state earlier) later :=
  Hydra.Semantics.MealyLog.repliesFrom_append Journal.Command.run state earlier later

/-- Interpret the committed command log as recoverable completion state. -/
public abbrev recover (journal : Journal OperationId Claimant Descriptor Outcome) :
    State OperationId Claimant Descriptor Outcome :=
  machine.replay journal

/-- Model a committed append and its reply. A backend returns that reply when
the append satisfies the service's durability contract. -/
public abbrev commit (journal : Journal OperationId Claimant Descriptor Outcome)
    (command : Journal.Command OperationId Claimant Descriptor Outcome) :
    Journal.Reply × Journal OperationId Claimant Descriptor Outcome :=
  machine.commit journal command

/-- Interpreting a journal append gives the same response and next state as
executing the command on the interpreted state. -/
public theorem commit_refines (journal : Journal OperationId Claimant Descriptor Outcome)
    (command : Journal.Command OperationId Claimant Descriptor Outcome) :
    (journal.commit command).map id recover = command.run journal.recover :=
  machine.commit_refines journal command

end Journal

end Hydra.Completion
