module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraCompletionPostgres.ResourceReserved.Decision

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

/-- Decode and require a single scheduled evaluator placement from raw binding bytes. -/
public def decodePlacement (binding : ByteArray) :
    Except String (Lean.Json × EvaluationEnrollment.Placement) := do
  let some text := String.fromUTF8? binding | throw "invalid scheduled binding"
  let json ← Lean.Json.parse text
  let .single enrolled ← EvaluationEnrollment.Schedule.decode json
    | throw "expected one scheduled evaluator"
  return (json, enrolled)

/-- Look up a scheduled trigger, decode its single placement and verify it against
the expected placement. -/
public def lookupPlacement (e : Ledger) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) : IO (Run × Lean.Json) := do
  let source ← registry e
  let some run ← source.lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let (registration, enrolled) ← IO.ofExcept (decodePlacement run.binding)
  unless Lean.toJson enrolled == Lean.toJson placement do
    throw (IO.userError "changed scheduled evaluation placement")
  return (run, registration)

private def offerFor (l : ManagedWarm.Transfer grouped) (scope : String) (run : Run) :
    IO (LiveAdmission.Placement UInt64 UInt64 String) := do
  let _ ← IO.ofExcept (decodePlacement run.binding)
  IO.ofExcept (verifySelections run.binding #[l.rule])
  let entry := PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt
  let offers ← entry.offers l.evaluator.config.limits
  let [offer] := offers.toList | throw (IO.userError "missing scheduled offer")
  return offer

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

/-- Use the exact protected endpoint selected for subsequent admission. -/
public def proposal (l : ManagedWarm.Transfer grouped) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (Call × PostgresAdmission.Expected) :=
  proposalAt l trigger id route.claimant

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
  let view ← ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  unless view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some call ∧
      (← PostgresAdmission.Identity.recover e.source e.writer c call) = some original do
    throw (IO.userError "unconfirmed scheduled evaluator grant")
  return some ⟨call, 0, id.val⟩

/-- Transfer the first selected answer under the exact evaluator grant.
The existing managed adapter alone registers and enrolls a realization. -/
public def deliver (l : Link) (render : Render) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some grant ← observe l trigger route | throw (IO.userError "scheduled evaluator not granted")
  ManagedWarm.deliver l render grant route

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scheduled
