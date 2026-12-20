module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.GroupObservation
public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraCompletionPostgres.ResourceReserved
import HydraFoundation.Distinct
import HydraRegistryPostgres.JobsetRunRegistry
import Lean.Data.Json

/-! One admission journal and one held cursor for an ordered managed fleet,
serving either one jobset lane or multiple independent jobset lanes keyed by
their embedded report policy bytes. Availability filters the planner snapshot,
never the retained set. -/

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Decision.Call
local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

/-- One enrolled jobset lane attached to a managed destination fleet. -/
public structure Lane where
  /-- Complete selection and placement rule for this jobset. -/
  rule : Rule
  /-- Exact report policy bytes pinned on this jobset's evaluator ledger when sharing a fleet. -/
  policyBytes : Option ByteArray := none
  /-- Compare the installed transfer policy and fleet for this lane. -/
  verifyPolicy : IO Unit
  /-- Recover the evaluator grant and original child association. -/
  authenticate : SelectedIntent → Key → IO Unit

/-- One managed destination fleet (single-jobset or shared multi-jobset) with
one owner per claimant in fleet order. -/
public structure Group where
  /-- Co-located realization registry and managed ledger. -/
  writer : Tx
  /-- Protected registration origins, pool and native history. -/
  config : Identity.Config
  /-- Wire history of the managed fleet. -/
  history : String
  /-- Execution scope shared by the ordered alternatives. -/
  scope : String
  /-- Ordered worker claimants in the managed fleet. -/
  claimants : Array UInt64
  /-- Worker command ports in claimant order. -/
  owners : Array Consumer
  /-- Enrolled jobset lanes targeting this fleet (one for single-jobset, ≥ 2 for shared). -/
  lanes : Array Lane
  /-- Open reservation and capacity operations through the guarded writer. -/
  attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
    IO (Array ResourceReservation.Load))
  /-- Optional admission-only availability check per claimant. When `none`,
  admission requires the live `owner.challenge`. -/
  admissible : Option (UInt64 → IO Bool) := none
  /-- Optional dormant-route predicate for cold grouped visits; terminal grants still settle. -/
  deferCold : Option (UInt64 → IO Bool) := none

namespace Group

open NamedEvaluationMaterialization.Postgres in
/-- Recover the evaluator trigger by the exact invocation, then check the
protected checkpoint and resulting child. A local registration alone
does not authorize a transfer. -/
public def authenticateTransfer (link : Postgres.ManagedWarm.GroupLink)
    (render : Render) (scope : String) (placement : EvaluationEnrollment.Placement)
    (item : SelectedIntent) (key : Key) : IO Unit := do
  let e := link.evaluator
  let n := item.origin.attempt.invocation
  unless n > 0 do throw (IO.userError "invalid grouped invocation")
  let [(token, run)] := (← PostgresJobsetRunRegistry.pageThroughUsing
      (Identity.read e.source e.config) scope.toUTF8 (n - 1) n 1 e.config.allocation).toList
    | throw (IO.userError "missing grouped trigger")
  unless run.attempt = item.origin.attempt do throw (IO.userError "changed grouped attempt")
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority)
  let some (_, some (expected, address)) ←
      Successor.Observation.inspectAnyGroup link render scope token placement id
    | throw (IO.userError "missing grouped transfer")
  unless expected = item ∧ address = key do throw (IO.userError "changed grouped transfer")

/-- Extract the hexadecimal report policy bytes embedded by `ManagedWarm.classify`
in `item.evidence`'s `managedEvaluation` tuple. -/
public def policyHex (item : SelectedIntent) : Except String String := do
  let some text := String.fromUTF8? item.evidence | throw "invalid managed citation UTF-8"
  let json ← Lean.Json.parse text
  let arr ← json.getObjValAs? (Array Lean.Json) "managedEvaluation"
  let some first := arr[0]? | throw "missing managedEvaluation policy"
  first.getStr?

/-- Select the configured lane for `item`. A single-lane group selects its sole
lane directly; a shared fleet matches `item.evidence`'s embedded report policy
bytes uniquely across `lanes`. -/
public def selectLane (lanes : Array Lane) (item : SelectedIntent) : Except String Lane := do
  match lanes.toList with
  | [lane] => pure lane
  | _ =>
    let hex ← policyHex item
    match (lanes.filter fun lane =>
        lane.policyBytes.any (fun bytes => Hydra.Sql.encodeBlob bytes == hex)).toList with
    | [lane] => pure lane
    | [] => throw "realization belongs to an unconfigured jobset lane"
    | _ => throw "ambiguous jobset lane policy"

private def role (g : Group) : HeldRound.Role :=
  .realization firstRealization lastRealization g.claimants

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
  let lane ← IO.ofExcept (selectLane g.lanes item)
  lane.authenticate item call.key
  let o ← ManagedObservation.observe (g.writer · true) c g.history g.scope lane.rule item call.key
  let some i := Fin.find? (n := lane.rule.placements.size)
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

/-- Refuse a missing shared observer, mismatched roster, or colliding lane
policies before making a fresh proposal. -/
public def verify (g : Group) (batch : Nat) : IO Unit := do
  unless g.claimants.size > 1 && g.config.scopes.isEmpty && g.config.policy.isNone &&
      g.owners.map (·.claimant) == g.claimants && !g.lanes.isEmpty do
    throw (IO.userError "invalid grouped admission roster")
  if g.lanes.size > 1 then
    let some policies := g.lanes.mapM (·.policyBytes.map Hydra.Sql.encodeBlob)
      | throw (IO.userError "shared grouped lanes require report policy bytes")
    unless policies.allDistinct do
      throw (IO.userError "shared grouped lanes must have distinct report policies")
  for lane in g.lanes do
    let _ ← IO.ofExcept (PlacementSet.validate lane.rule)
    unless lane.rule.placements.map (·.claimant) == g.claimants do
      throw (IO.userError "grouped lane claimants differ from fleet order")
    lane.verifyPolicy
  discard <| HeldRound.Postgres.Cursor.openSource g.writer g.cursor batch

/-- Recover pending proposals before considering fresh alternatives. -/
public def admit (g : Group) (limit : Nat)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) : IO Unit := do
  unless 0 < limit && limit ≤ 256 do throw (IO.userError "invalid admission batch")
  let label := if g.lanes.size > 1 then "managed-shared-group" else "managed-group"
  let .stopped ← runAttached g.writer g.writer g.config g.attach (g.port limit)
      (pure fun _ => true) label planner observe (some g.eligibility)
    | throw (IO.userError s!"interrupted {label} admission")

/-- One cursor for every claimant. Each charged row is considered even
if a different owner is unavailable. -/
public def visitPage (g : Group) (batch : Nat) : IO Unit := do
  for lane in g.lanes do lane.verifyPolicy
  let page ← HeldRound.Postgres.Cursor.openSource g.writer g.cursor batch
  HeldRound.run page g.visit g.config.pin.verify true

end Group
end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm