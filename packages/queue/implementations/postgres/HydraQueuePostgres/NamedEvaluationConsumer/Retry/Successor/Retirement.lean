module

public import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Config" => PostgresAdmission.Identity.Config
local notation "Token" => ST.Internal.Void IO.RealWorld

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
    (call : GrantCall) (assignment : Authorized.Assignment) : IO (Option Evidence) := do
  let attempt := request work
  IO.ofExcept attempt.validate
  let .ok reply ← route.prelaunch attempt | return none
  let .ok (some report) ← observeSeal decode (.bound route authority) call assignment | return none
  match reply.value with
  | .created | .replayed =>
    return if sealedUnused report then some .fenced else none
  | .occupied =>
    unless sealedJoined report do return none
    unless ← quiescent report do return none
    return some .joined
  | .conflict => return none

/-- Trace a positive retirement observation to the exact prelaunch
response and attributed terminal. An occupied attempt additionally needs
the independent whole-attempt check. -/
public theorem confirmed {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s t : Token}
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    ∃ reply report u v,
      (request work).validate = .ok () ∧
      route.prelaunch (request work) s = .ok (.ok reply) u ∧
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      (match evidence with
      | .fenced => (reply.value = .created ∨ reply.value = .replayed) ∧ sealedUnused report = true ∧ v = t
      | .joined => reply.value = .occupied ∧ sealedJoined report = true ∧ quiescent report v = .ok true t) := by
  unfold confirm at ok
  obtain ⟨⟨⟩, _, validates, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨valid, rfl⟩ := PostgresCursor.ofExcept_ok.mp validates
  obtain ⟨reply, u, prelaunch, ok⟩ := EST.bind_ok.mp ok
  cases reply with
  | error => cases ok
  | ok reply =>
    obtain ⟨observed, v, observedAt, ok⟩ := EST.bind_ok.mp ok
    cases observed with
    | error => cases ok
    | ok observed =>
      cases observed with
      | none => cases ok
      | some report =>
        dsimp only at ok
        cases answer : reply.value with
        | conflict => rw [answer] at ok; cases ok
        | created | replayed =>
          rw [answer] at ok
          cases unused : sealedUnused report
          · simp [unused] at ok
            cases ok
          · simp [unused] at ok
            obtain ⟨rfl, rfl⟩ := ok
            exact ⟨reply, report, u, t, valid, prelaunch, observedAt, by simp [answer, unused]⟩
        | occupied =>
          rw [answer] at ok
          cases joined : sealedJoined report
          · simp [joined] at ok
            cases ok
          · simp only [joined, ↓reduceIte] at ok
            obtain ⟨quiet, w, checked, ok⟩ := EST.bind_ok.mp ok
            cases quiet
            · cases ok
            · cases ok
              exact ⟨reply, report, u, v, valid, prelaunch, observedAt, answer, joined, checked⟩

/-- If Begin won, the same response cannot witness an unused fence.
A positive retirement has to observe whole-attempt quiescence. -/
public theorem occupied_requires_join {id : JournalAuthority.Id} {route : Protected ε id}
    {work authority decode quiescent call assignment evidence} {s u t : Token} {reply}
    (observed : route.prelaunch (request work) s = .ok (.ok reply) u)
    (occupied : reply.value = .occupied)
    (ok : confirm route work authority decode quiescent call assignment s = .ok (some evidence) t) :
    evidence = .joined ∧ ∃ report v,
      observeSeal decode (.bound route authority) call assignment u = .ok (.ok (some report)) v ∧
      sealedJoined report = true ∧ quiescent report v = .ok true t := by
  obtain ⟨actual, report, a, v, _, same, terminal, facts⟩ := confirmed ok
  cases observed.symm.trans same
  cases evidence with
  | fenced => simp [occupied] at facts
  | joined => exact ⟨rfl, report, v, terminal, facts.2⟩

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

/-- Every release follows a checked exact successor, an independently
authorized cancellation, confirmed retirement, and the exact cancellation
decision. The physical and ledger callbacks must serve their protected histories. -/
public theorem retired {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent authorized intent} {row : HeldRound.Grant (role routes) c.pin}
    {s t : Token} {evidence decision released}
    (ok : cancel source writer c routes decode quiescent authorized intent row s =
      .ok (.retired evidence decision released) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history id, ∃ (route : Protected ε id) (work : Descriptor),
      ∃ (exact : work.authority = id.val), ∃ store a b d e f g,
      recover source writer c intent s = .ok (some history) a ∧
      select routes history row = some (.bound route) ∧
      authorized row.call row.assignment a = .ok true b ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity b = .ok store d ∧
      NamedCapacity.confirm store (.bound route) row.call d = .ok (.ok (work, row.assignment)) e ∧
      confirm route work exact decode quiescent row.call row.assignment e = .ok (some evidence) f ∧
      store.authority.resolve row.call.key route.claimant row.assignment .cancelled f = .ok decision.val g ∧
      store.authority.release row.call.key row.assignment g = .ok released t := by
  unfold cancel at ok
  obtain ⟨saved, a, retained, ok⟩ := EST.bind_ok.mp ok
  cases saved with
  | none => cases ok
  | some history =>
    dsimp only at ok
    cases chosen : select routes history row with
    | none => rw [chosen] at ok; cases ok
    | some endpoint =>
      rw [chosen] at ok
      cases endpoint with
      | legacy => cases ok
      | bound route =>
        obtain ⟨allowed, b, permitted, ok⟩ := EST.bind_ok.mp ok
        cases allowed
        · cases ok
        · obtain ⟨store, d, opened, ok⟩ := EST.bind_ok.mp ok
          obtain ⟨recorded, e, exactCall, ok⟩ := EST.bind_ok.mp ok
          cases recorded with
          | error => cases ok
          | ok recorded =>
            obtain ⟨work, stamp⟩ := recorded
            dsimp only at ok
            split at ok
            next same =>
              have stamped : stamp = row.assignment := eq_of_beq same
              subst stamp
              split at ok
              next exact =>
                obtain ⟨candidate, f, quiet, ok⟩ := EST.bind_ok.mp ok
                cases candidate with
                | none => cases ok
                | some candidate =>
                  obtain ⟨answer, g, cancelled, ok⟩ := EST.bind_ok.mp ok
                  split at ok
                  next accepted =>
                    obtain ⟨freed, _, releasedAt, ok⟩ := EST.bind_ok.mp ok
                    cases ok
                    exact ⟨history, _, route, work, exact, store, a, b, d, e, f, g, retained,
                      chosen, permitted, opened, exactCall, quiet, cancelled, releasedAt⟩
                  next => cases ok
              next => cases ok
            next => cases ok

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement
