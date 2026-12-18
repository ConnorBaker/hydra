module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import HydraRegistryPostgres.JobsetRunRegistry

/-! One admission journal and one held cursor for the entire managed group.
Availability filters the planner snapshot, never the retained set. -/

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Decision.Call
local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

/-- One owner per original placement in rule order and a shared fleet store. -/
public structure Group where
  /-- Co-located realization registry and managed ledger. -/
  writer : Tx
  /-- Protected registration origins, pool and native history. -/
  config : Identity.Config
  /-- Wire history of the managed fleet. -/
  history : String
  /-- Execution scope shared by the ordered alternatives. -/
  scope : String
  /-- Complete selection and placement rule. -/
  rule : Rule
  /-- Worker command ports in original rule order. -/
  owners : Array Consumer
  /-- Compare the installed transfer policy and fleet. -/
  verifyPolicy : IO Unit
  /-- Recover the evaluator grant and original child association. -/
  authenticate : RealizationHandoff.SelectedIntent → Key → IO Unit
  /-- Open reservation and capacity operations through the guarded writer. -/
  attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
    IO (Array ResourceReservation.Load))
  /-- Optional admission-only availability check per claimant. When `none`,
  admission requires the live `owner.challenge`. Cold grouped fleets supply a
  non-disabled route check here while dispatch keeps live verification. -/
  admissible : Option (UInt64 → IO Bool) := none
  /-- Optional dormant-route predicate for cold grouped visits. When `some p`,
  a pending held grant whose claimant satisfies `p` is deferred without
  failing the pass or contacting the worker; terminal grants still settle. -/
  deferCold : Option (UInt64 → IO Bool) := none

namespace Group

open NamedEvaluationMaterialization.Postgres in
/-- Recover the evaluator trigger by the exact invocation, then check the
protected checkpoint and resulting child. A local registration alone
does not authorize a transfer. -/
public def authenticateTransfer (link : Postgres.ManagedWarm.GroupLink)
    (render : Render) (scope : String) (placement : EvaluationEnrollment.Placement)
    (item : RealizationHandoff.SelectedIntent) (key : Key) : IO Unit := do
  let e := link.evaluator
  let n := item.origin.attempt.invocation
  unless n > 0 do throw (IO.userError "invalid grouped invocation")
  let [(token, run)] := (← PostgresJobsetRunRegistry.pageThroughUsing
      (Identity.read e.source e.config) scope.toUTF8 (n - 1) n 1 e.config.allocation).toList
    | throw (IO.userError "missing grouped trigger")
  unless run.attempt = item.origin.attempt do throw (IO.userError "changed grouped attempt")
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority)
  let some (_, some (expected, address)) ←
      ScheduledObservation.inspectGroup link render scope token placement id
    | throw (IO.userError "missing grouped transfer")
  unless expected = item ∧ address = key do throw (IO.userError "changed grouped transfer")


private def role (g : Group) : HeldRound.Role :=
  .realization firstRealization lastRealization (g.rule.placements.map (·.claimant))

private def cursor (g : Group) : HeldRound.Postgres.Cursor.Scope :=
  ⟨g.role, g.config.pin, g.config.pool, g.config.limits, .managedWarm⟩

private def ownerFor (g : Group) (call : Call) : IO Consumer := do
  let some owner := g.owners.find? (·.claimant == call.request.claimant)
    | throw (IO.userError "unconfigured managed claimant")
  return owner

-- Recover the original selection by this exact proposal address. The
-- registration and the full protected enrollment must agree even for
-- pending work outside the current page.
private def comparison (g : Group) (call : Call) : IO (Option Decision.View) := do
  let c := g.config
  let s := Identity.scope g.writer g.writer c .managedWarm
  let orig := ManagedObservation.originalCall call
  let some expected ← Enrollment.recover (Identity.ledger g.writer s) s orig | return none
  let .realization item := expected.entry | throw (IO.userError "expected a realization")
  g.authenticate item call.key
  let o ← ManagedObservation.observe (g.writer · true) c g.history g.scope g.rule item call.key
  let some i := Fin.find? (n := g.rule.placements.size)
      (fun i => decide ((o.inputs i).call.operation = call.operation)) | throw (IO.userError "unknown placement")
  unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do
    throw (IO.userError "changed managed alternative")
  return some (o.views i)

/-- Repeated for the selected call, including pending retry and after reserve.
Durable replies are acknowledged before the loop checks eligibility. -/
public def eligible (g : Group) (call : Call) : IO Bool := do
  if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
  let some view ← g.comparison call | return false
  unless view.winner.isNone && view.receipt.isNone do return false
  let owner ← g.ownerFor call
  let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor
    | return false
  unless owner.supports work do return false
  match g.admissible with
  | none => owner.challenge
  | some check => check owner.claimant

public def eligibility (g : Group) : RegistrationAdmission.Eligibility :=
  ⟨pure g.eligible, g.eligible, none⟩

public def port (g : Group) (limit : Nat) : RegistrationAdmission.Port :=
  let s := Identity.scope g.writer g.writer g.config .managedWarm
  Enrollment.port (Identity.ledger g.writer s) s (Identity.read g.writer g.config) limit

/-- The protected point read and the live group check precede each grant. -/
public theorem granted {g : Group} {call : Call} {limit a b result}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    (ok : (((g.port limit).admission g.eligibility).guardedUsing store).grant
        call.key call.operation call.request a = .ok result b) :
    ∃ u v, (g.port limit).check call a = .ok true u ∧
      g.eligible call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result b :=
  RegistrationAdmission.Port.grantedEligible (call := call) ok

private def current (g : Group) (row : HeldPage.Row) : IO Unit := do
  let some v ← g.comparison row.call | throw (IO.userError "missing held enrollment")
  unless v.entry == .pending (some row.assignment) && decide (v.winner = some ⟨row, true⟩) do
    throw (IO.userError "changed held placement")

/-- Install the same enrolled-winner check on connection and on every
worker command. The underlying owner still verifies the serving actor. -/
public def checkedOwner (g : Group) (owner : Consumer) : Consumer :=
  {owner with verify := fun held => g.current held *> owner.verify held}

private def visit (g : Group) (grant : HeldRound.Grant g.role g.config.pin) : IO Unit := do
  let owner ← g.ownerFor grant.call
  let window := HeldPage.window g.config.pin g.config.pool g.config.limits
    firstRealization lastRealization .managedWarm
  let charges ← IO.ofExcept (chargeVector window.limits grant.call.request.descriptor)
  let row : HeldPage.Row := ⟨grant.call, grant.assignment, charges⟩
  -- Verify the terminal fast path too, without requiring a live route.
  g.current row
  if let some isDormant := g.deferCold then
    if let .pending ← owner.store.read row.call.key then
      if ← isDormant owner.claimant then return
  discard <| NamedRealizationConsumer.Postgres.ManagedWarm.visit (g.checkedOwner owner) g.config.pin row

/-- Refuse a missing shared observer before making a fresh proposal. -/
public def verify (g : Group) (batch : Nat) : IO Unit := do
  let _ ← IO.ofExcept (PlacementSet.validate g.rule)
  unless g.rule.placements.size > 1 && g.config.scopes.isEmpty && g.config.policy.isNone &&
      g.owners.map (·.claimant) == g.rule.placements.map (·.claimant) do
    throw (IO.userError "invalid grouped admission roster")
  g.verifyPolicy
  discard <| HeldRound.Postgres.Cursor.openSource g.writer g.cursor batch

/-- Recover pending proposals before considering fresh alternatives. -/
public def admit (g : Group) (limit : Nat)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) : IO Unit := do
  unless 0 < limit && limit ≤ 256 do throw (IO.userError "invalid admission batch")
  let .stopped ← runAttached g.writer g.writer g.config g.attach (g.port limit)
      (pure fun _ => true) "managed-group" planner observe (some g.eligibility)
    | throw (IO.userError "interrupted managed group admission")

/-- One cursor for every claimant. Each charged row is considered even
if a different owner is unavailable. -/
public def visitPage (g : Group) (batch : Nat) : IO Unit := do
  g.verifyPolicy
  let page ← HeldRound.Postgres.Cursor.openSource g.writer g.cursor batch
  HeldRound.run page g.visit g.config.pin.verify true

end Group
end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
