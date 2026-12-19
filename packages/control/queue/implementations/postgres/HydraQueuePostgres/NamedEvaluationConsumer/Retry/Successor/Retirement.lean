module

public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

/-- Either the journal excluded every begin, or the original producer's
terminal was attributed and its entire occurrence was independently joined. -/
public inductive Evidence where
  | fenced
  | joined

/-- The attempt and complete source that a matching Start would bind. -/
public def request (work : Descriptor) : Prelaunch.Request :=
  ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩

/-- The attributed terminal used to confirm the prelaunch winner. Its
contents must be paired with the arbiter's reply. -/
public def sealedUnused (evidence : Seal) : Bool :=
  evidence.terminal.reportCount == 0 && decide (evidence.terminal.outcome = Prelaunch.outcome) &&
    evidence.joined.isNone

/-- The already-started producer has a command outcome and a joined
marker. Whole-attempt quiescence still has to be confirmed by the caller. -/
public def sealedJoined (evidence : Seal) : Bool :=
  evidence.joined.isSome && match evidence.terminal.outcome with
  | .completed | .commandFailed .. => true
  | .prelaunchRejected _ => false

/-- Compete with Begin on the selected journal, then reread the exact
attributed terminal. A lost or conflicting fence reply cannot authorize a
release. If Begin won, require the whole-execution check independently. -/
public def confirm {id : JournalAuthority.Id} (route : Protected ε id)
    (work : Descriptor) (authority : work.authority = id.val)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (call : GrantCall) (assignment : Authorized.Assignment) : IO (Option Evidence) := OptionT.run do
  let attempt := request work
  OptionT.lift (IO.ofExcept attempt.validate)
  let reply ← OptionT.mk (Except.toOption <$> route.prelaunch attempt)
  let report ← OptionT.mk ((fun r => r.toOption.join) <$>
    observeSeal decode (.bound route authority) call assignment)
  match reply.value with
  | .created | .replayed =>
    guard (sealedUnused report)
    return .fenced
  | .occupied =>
    guard (sealedJoined report)
    guard (← quiescent report)
    return .joined
  | .conflict => failure

/-- A caller sees either a refusal or the exact cancellation response.
Only a confirmed cancellation can return a release result. -/
public inductive Result where
  | refused
  | denied (decision : Authorized.ResolveResult)
  | retired (evidence : Evidence)
      (decision : { d : Authorized.ResolveResult // d = .committed ∨ d = .alreadyCommitted }) (released : Bool)

private def transaction (source writer : Tx) (c : Config) : Tx :=
  let scope := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer scope) scope

/-- Cancel the exact explicitly retried assignment when the operator
authorizes cancellation and the producer boundary confirms retirement.
The original request may remain held if the decision changed or a reply
was lost. A cold cancel can finish release after losing its original reply. -/
public def cancel (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (authorized : GrantCall → Authorized.Assignment → IO Bool)
    (intent : JoinedRetry.Intent) (row : HeldRound.Grant (role routes) c.pin) : IO Result := do
  let some history ← recover source writer c intent | return .refused
  let some (.bound (authority := id) route) := select routes history row | return .refused
  unless ← authorized row.call row.assignment do return .refused
  let store ← ResourceReservedPostgres.reopen (transaction source writer c) c.pool c.limits c.pin.identity
  let .ok (work, stamp) ← NamedCapacity.confirm store (.bound route) row.call | return .refused
  unless stamp == row.assignment do return .refused
  if exact : work.authority = id.val then
    let some evidence ← confirm route work exact decode quiescent row.call row.assignment
      | return .refused
    let decision ← store.authority.resolve row.call.key route.claimant row.assignment .cancelled
    if permitted : decision = .committed ∨ decision = .alreadyCommitted then
      return .retired evidence ⟨decision, permitted⟩ (← store.authority.release row.call.key row.assignment)
    return .denied decision
  else return .refused

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement
