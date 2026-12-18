module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraCompletionPostgres.ResourceReserved.Decision
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! From one original scheduled trigger to its evaluator enrollment and
first managed realization. The caller supplies independently pinned histories,
an authenticated journal route and the original trigger snapshot. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Ledger Link)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Registry" => JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
local notation "Run" => JobsetRunRegistry.Run ByteArray ByteArray
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The exact submitted trigger in one scope. Keep the entire registry row,
including placement fields omitted by a typed jobset display. -/
public structure Trigger where
  /-- Encoded registration scope from the evaluator roster. -/
  scope : String
  /-- Original retry identity. -/
  token : ByteArray
  /-- Original request, launch bytes and allocated attempt. -/
  run : Run

/-- Reopen the dedicated trigger registry without provisioning. Recheck the
pinned pair and allocation in every source transaction, including Ensure.
A working ledger is required when opening the handle. -/
public def registry (e : Ledger) : IO Registry := do
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  let guarded : Hydra.Sql.Postgres.Transaction := fun sql ro => do
    e.source (← IO.ofExcept (PostgresAdmission.Identity.command e.config sql)) ro
  let stored ← match e.config.allocation with
    | none => PostgresJobsetRunRegistry.recoverWith guarded
    | some assignment => PostgresJobsetRunRegistry.recoverAssigned guarded assignment
  return {stored with ensure := fun scope token request launch => do
    unless e.config.scopes.any (·.toUTF8 == scope) do throw (IO.userError "unserved trigger scope")
    stored.ensure scope token request launch}

/-- A point read must reproduce the full row at the original token before
any proposal is derived. A trigger retry need not resolve its inputs again. -/
public def lookup (e : Ledger) (trigger : Trigger) : IO Run := do
  unless e.config.scopes.contains trigger.scope do throw (IO.userError "unserved evaluator scope")
  let source ← registry e
  let some run ← source.lookup trigger.scope.toUTF8 trigger.token
    | throw (IO.userError "missing scheduled trigger")
  unless run.attempt = trigger.run.attempt ∧ run.request = trigger.run.request ∧
      run.binding = trigger.run.binding do throw (IO.userError "scheduled trigger changed")
  return run

/-- A successful comparison used the exact scope and token and retained
the full registration. The source must authenticate its point lookup. -/
public theorem lookedUp {e : Ledger} {trigger s run t}
    (ok : lookup e trigger s = .ok run t) :
    run = trigger.run ∧ ∃ source u, registry e s = .ok source u ∧
      source.lookup trigger.scope.toUTF8 trigger.token u = .ok (some run) t := by
  unfold lookup at ok
  split at ok
  case isFalse => contradiction
  obtain ⟨_, _, opened, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_ | saved, _, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  refine ⟨?_, _, _, opened, found⟩
  change JobsetRunRegistry.Run.mk run.request run.binding run.attempt = _
  rw [same.1, same.2.1, same.2.2]

private def offerFor (l : ManagedWarm.Transfer grouped) (scope : String) (run : Run) :
    IO (LiveAdmission.Placement UInt64 UInt64 String) := do
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let json ← IO.ofExcept (Lean.Json.parse text)
  let .single _ ← IO.ofExcept (EvaluationEnrollment.Schedule.decode json)
    | throw (IO.userError "expected one scheduled evaluator")
  IO.ofExcept (verifySelections run.binding #[l.rule])
  let entry := PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt
  let offers ← entry.offers l.evaluator.config.limits
  let [offer] := offers.toList | throw (IO.userError "missing scheduled offer")
  return offer

private theorem offered {l : ManagedWarm.Transfer grouped} {scope run s offer t}
    (ok : offerFor l scope run s = .ok offer t) :
    ∃ u, (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
      l.evaluator.config.limits u = .ok #[offer] t := by
  unfold offerFor at ok
  cases txt : String.fromUTF8? run.binding <;> simp only [txt] at ok
  case none => contradiction
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case h_2 => contradiction
  obtain ⟨_, _, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨rows, _, seen, done⟩ := Hydra.EST.bind_ok.mp ok
  rcases h : rows.toList with _ | ⟨o, _ | _⟩ <;> simp only [h] at done <;> try contradiction
  have eq : rows = #[o] := Array.toList_inj.mp h
  subst rows
  cases done
  exact ⟨_, seen⟩

/-- Reconstruct the first comparison for one protected authority and
claimant. No evaluator transport or Start capability is needed. -/
public def proposalAt (l : ManagedWarm.Transfer grouped) (trigger : Trigger) (id : JournalAuthority.Id)
    (claimant : UInt64) : IO (Call × PostgresAdmission.Expected) := do
  let run ← lookup l.evaluator trigger
  let offer ← offerFor l trigger.scope run
  let call : Call := ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
    ⟨offer.claimant, none, offer.descriptor⟩⟩
  let work ← IO.ofExcept (PostgresEnrollment.evaluationWork call)
  unless work.authority == id.val && offer.claimant == claimant &&
      work.authority == l.rule.authority && work.profile == l.rule.profile do
    throw (IO.userError "changed scheduled evaluator policy")
  let entry := PostgresEnrollment.Entry.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt
  return (call, ⟨entry, offer.id, offer.worker⟩)

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposedAt {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {claimant}
    {s call original t} (ok : proposalAt l trigger id claimant s = .ok (call, original) t) :
    let run := trigger.run
    (call.request.claimant = claimant ∧ ∃ work, PostgresEnrollment.evaluationWork call = .ok work ∧
      work.authority = id.val ∧ work.authority = l.rule.authority ∧ work.profile = l.rule.profile) ∧
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ := by
  unfold proposalAt at ok
  obtain ⟨run, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨same, _⟩ := lookedUp read
  subst run
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, parsed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨work, rfl⟩ := PostgresCursor.ofExcept_ok.mp parsed
  split at ok
  case isFalse => contradiction
  rename_i policy
  simp only [Bool.and_eq_true, beq_iff_eq] at policy
  cases ok
  obtain ⟨_, seen⟩ := offered decoded
  exact ⟨⟨policy.1.1.2, _, work, policy.1.1.1, policy.1.2, policy.2⟩,
    ⟨_, read⟩, _, _, _, seen, rfl, rfl⟩

/-- Use the exact protected endpoint selected for subsequent admission. -/
public def proposal (l : ManagedWarm.Transfer grouped) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Call × PostgresAdmission.Expected) :=
  proposalAt l trigger id route.claimant

/-- The caller cannot substitute a launch, generation or parent after
the trigger comparison. The exact registration is the expectation. -/
public theorem proposed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s call original t} (ok : proposal l trigger route s = .ok (call, original) t) :
    let run := trigger.run
    (∃ u, lookup l.evaluator trigger s = .ok run u) ∧
    ∃ offer v w, original.entry.offers l.evaluator.config.limits v = .ok #[offer] w ∧
      call = ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation,
        ⟨offer.claimant, none, offer.descriptor⟩⟩ ∧
      original = ⟨.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt,
        offer.id, offer.worker⟩ :=
  (proposedAt ok).2

/-- Retain the evaluator expectation on its original ledger before ordinary
admission. This operation neither compares a grant nor starts a producer. -/
public def enroll (l : ManagedWarm.Transfer grouped) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO Call := do
  let (call, original) ← proposal l trigger route
  let e := l.evaluator
  PostgresAdmission.Identity.retain e.source e.writer e.config call original
  return call

/-- Read the original successful comparison even after release. A missing
grant conveys no producer authority. A different winner cannot be substituted. -/
public def observe (l : ManagedWarm.Transfer grouped) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Option Grant) := do
  let (call, original) ← proposal l trigger route
  let e := l.evaluator
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read
    (PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c))
    c.pin c.pool c.limits call
  if view.winner.isNone then return none
  unless view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some call ∧
      (← PostgresAdmission.Identity.recover e.source e.writer c call) = some original do
    throw (IO.userError "unconfirmed scheduled evaluator grant")
  return some ⟨call, 0, id.val⟩

/-- A positive observation uses the exact proposal derived from this trigger,
the corresponding original winner and the independently retained enrollment. -/
public theorem observed {l : ManagedWarm.Transfer grouped} {trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s grant t} (ok : observe l trigger route s = .ok (some grant) t) :
    let e := l.evaluator
    let c := e.config
    grant.authority = id.val ∧ grant.assignment = 0 ∧
    ∃ original u view v, proposal l trigger route s = .ok (grant.call, original) u ∧
      ResourceReservedPostgres.Decision.read
        (PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer c))
        c.pin c.pool c.limits grant.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some grant.call ∧
      PostgresAdmission.Identity.recover e.source e.writer c grant.call v = .ok (some original) t := by
  unfold observe at ok
  obtain ⟨⟨_, _⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isTrue => cases ok
  obtain ⟨_, _, recovered, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i same
  cases ok
  rw [same.2.2] at recovered
  exact ⟨rfl, rfl, _, _, _, _, proposed, seen, same.1, same.2.1, recovered⟩

/-- Transfer the first selected answer under the exact evaluator grant.
The existing managed adapter alone registers and enrolls a realization. -/
public def deliver (l : Link) (render : Render) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some grant ← observe l trigger route | throw (IO.userError "scheduled evaluator not granted")
  ManagedWarm.deliver l render grant route

/-- One successful delivery contains an observation and the managed transfer
for exactly that same grant and protected route. -/
public theorem delivered {l : Link} {render trigger} {id : JournalAuthority.Id} {route : Protected ε id}
    {s result t} (ok : deliver l render trigger route s = .ok result t) :
    ∃ grant u, observe l trigger route s = .ok (some grant) u ∧
      ManagedWarm.deliver l render grant route u = .ok result t := by
  unfold deliver at ok
  obtain ⟨_ | grant, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  · contradiction
  exact ⟨_, _, seen, ok⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled
