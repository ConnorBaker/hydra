module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraCompletionPostgres.ResourceReserved
import HydraFoundation.Distinct
import Lean.Data.Json

/-! One shared managed warm fleet serving multiple independent jobset lanes.
Each jobset keeps its own trigger registry (with a disjoint invocation range)
and evaluator ledger/report policy, while enrolling realization children into
the shared destination fleet. Each realization's immutable citation embeds its
originating report policy bytes, uniquely selecting the lane to authenticate
and observe without crossing jobset receipts. -/

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization

open NamedRealizationConsumer.Postgres

open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Decision.Call

local notation "Consumer" => NamedRealizationConsumer.Postgres.ManagedWarm.Owner

/-- One jobset lane attached to a shared managed destination fleet. -/
public structure SharedLane where
  /-- Selection and ordered placement rule for this jobset. -/
  rule : Rule
  /-- Exact report policy bytes pinned on this jobset's evaluator ledger. -/
  policyBytes : ByteArray
  /-- Check the installed group policy on this jobset's evaluator ledger. -/
  verifyPolicy : IO Unit
  /-- Authenticate a realization selection against this jobset's source and ledger. -/
  authenticate : SelectedIntent → Key → IO Unit

/-- One shared destination fleet serving two or more independent jobset lanes. -/
public structure Shared where
  /-- Co-located realization registry and managed ledger for the shared fleet. -/
  writer : Tx
  /-- Protected registration origins, pool and native history of the shared fleet. -/
  config : Identity.Config
  /-- Wire history of the managed fleet. -/
  history : String
  /-- Execution scope shared by the ordered worker alternatives. -/
  scope : String
  /-- Ordered worker claimants in the shared fleet. -/
  claimants : Array UInt64
  /-- Worker command ports in claimant order. -/
  owners : Array Consumer
  /-- Independent jobset lanes enrolled against this shared fleet. -/
  lanes : Array SharedLane
  /-- Open reservation and capacity operations through the guarded writer. -/
  attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
    IO (Array ResourceReservation.Load))
  /-- Optional admission-only availability check per claimant for cold reservations. -/
  admissible : Option (UInt64 → IO Bool) := none
  /-- Optional dormant-route predicate for cold visits; terminal grants still settle. -/
  deferCold : Option (UInt64 → IO Bool) := none

namespace Shared

/-- Extract the hexadecimal report policy bytes embedded by `ManagedWarm.classify`
in `item.evidence`'s `managedEvaluation` tuple. -/
public def policyHex (item : SelectedIntent) : Except String String := do
  let some text := String.fromUTF8? item.evidence | throw "invalid managed citation UTF-8"
  let json ← Lean.Json.parse text
  let arr ← json.getObjValAs? (Array Lean.Json) "managedEvaluation"
  let some first := arr[0]? | throw "missing managedEvaluation policy"
  first.getStr?

/-- Select the unique configured lane whose `policyBytes` match `item.evidence`.
Unknown or duplicate policies are refused. -/
public def laneFor (lanes : Array SharedLane) (item : SelectedIntent) : Except String SharedLane := do
  let hex ← policyHex item
  let matched := lanes.filter fun lane => Hydra.Sql.encodeBlob lane.policyBytes == hex
  match matched.toList with
  | [lane] => pure lane
  | [] => throw "realization belongs to an unconfigured jobset lane"
  | _ => throw "ambiguous jobset lane policy"

private def role (s : Shared) : HeldRound.Role :=
  .realization firstRealization lastRealization s.claimants

private def cursor (s : Shared) : HeldRound.Postgres.Cursor.Scope :=
  ⟨s.role, s.config.pin, s.config.pool, s.config.limits, .managedWarm⟩

private def ownerFor (s : Shared) (call : Call) : IO Consumer := do
  let some owner := s.owners.find? (·.claimant == call.request.claimant)
    | throw (IO.userError "unconfigured managed claimant")
  return owner

private def comparison (s : Shared) (call : Call) : IO (Option Decision.View) := do
  let c := s.config
  let sc := Identity.scope s.writer s.writer c .managedWarm
  let orig := ManagedObservation.originalCall call
  let some expected ← Enrollment.recover (Identity.ledger s.writer sc) sc orig | return none
  let .realization item := expected.entry | throw (IO.userError "expected a realization")
  let lane ← IO.ofExcept (laneFor s.lanes item)
  lane.authenticate item call.key
  let o ← ManagedObservation.observe (s.writer · true) c s.history s.scope lane.rule item call.key
  let some i := Fin.find? (n := lane.rule.placements.size)
      (fun i => decide ((o.inputs i).call.operation = call.operation)) | throw (IO.userError "unknown placement")
  unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do
    throw (IO.userError "changed managed alternative")
  return some (o.views i)

/-- Eligibility check across all attached jobset lanes sharing this fleet. -/
public def eligible (s : Shared) (call : Call) : IO Bool := do
  if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
  let some view ← s.comparison call | return false
  unless view.winner.isNone && view.receipt.isNone do return false
  let owner ← s.ownerFor call
  let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor
    | return false
  unless owner.supports work do return false
  match s.admissible with
  | none => owner.challenge
  | some check => check owner.claimant

public def eligibility (s : Shared) : RegistrationAdmission.Eligibility :=
  ⟨pure s.eligible, s.eligible, none⟩

public def port (s : Shared) (limit : Nat) : RegistrationAdmission.Port :=
  let sc := Identity.scope s.writer s.writer s.config .managedWarm
  Enrollment.port (Identity.ledger s.writer sc) sc (Identity.read s.writer s.config) limit

private def current (s : Shared) (row : HeldPage.Row) : IO Unit := do
  let some v ← s.comparison row.call | throw (IO.userError "missing held enrollment")
  unless v.entry == .pending (some row.assignment) && decide (v.winner = some ⟨row, true⟩) do
    throw (IO.userError "changed held placement")

/-- Recheck the originating jobset lane's enrollment, authentication, grouped
decision, and live worker verification before every worker command. -/
public def checkedOwner (s : Shared) (owner : Consumer) : Consumer :=
  {owner with verify := fun held => s.current held *> owner.verify held}

private def visit (s : Shared) (grant : HeldRound.Grant s.role s.config.pin) : IO Unit := do
  let owner ← s.ownerFor grant.call
  let window := HeldPage.window s.config.pin s.config.pool s.config.limits
    firstRealization lastRealization .managedWarm
  let charges ← IO.ofExcept (chargeVector window.limits grant.call.request.descriptor)
  let row : HeldPage.Row := ⟨grant.call, grant.assignment, charges⟩
  s.current row
  if let some isDormant := s.deferCold then
    if let .pending ← owner.store.read row.call.key then
      if ← isDormant owner.claimant then return
  discard <| NamedRealizationConsumer.Postgres.ManagedWarm.visit (s.checkedOwner owner) s.config.pin row

/-- Verify fleet consistency, distinct jobset policy bytes, every lane's
installed policy, and the shared held cursor before admitting work. -/
public def verify (s : Shared) (batch : Nat) : IO Unit := do
  unless s.lanes.size ≥ 2 && s.claimants.size > 1 && s.config.scopes.isEmpty &&
      s.config.policy.isNone && s.owners.map (·.claimant) == s.claimants do
    throw (IO.userError "invalid shared grouped fleet roster")
  unless s.lanes.allDistinctBy (fun l => Hydra.Sql.encodeBlob l.policyBytes) do
    throw (IO.userError "shared grouped lanes must have distinct report policies")
  for lane in s.lanes do
    let _ ← IO.ofExcept (PlacementSet.validate lane.rule)
    unless lane.rule.placements.map (·.claimant) == s.claimants do
      throw (IO.userError "shared grouped lane claimants differ from fleet order")
    lane.verifyPolicy
  discard <| HeldRound.Postgres.Cursor.openSource s.writer s.cursor batch

/-- Place and admit pending realizations from all attached jobset lanes together
in one planner snapshot against the shared worker fleet. -/
public def admit (s : Shared) (limit : Nat)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) : IO Unit := do
  unless 0 < limit && limit ≤ 256 do throw (IO.userError "invalid admission batch")
  let .stopped ← runAttached s.writer s.writer s.config s.attach (s.port limit)
      (pure fun _ => true) "managed-shared-group" planner observe (some s.eligibility)
    | throw (IO.userError "interrupted shared group admission")

/-- Visit held grants across all attached jobset lanes through the shared cursor. -/
public def visitPage (s : Shared) (batch : Nat) : IO Unit := do
  for lane in s.lanes do lane.verifyPolicy
  let page ← HeldRound.Postgres.Cursor.openSource s.writer s.cursor batch
  HeldRound.run page s.visit s.config.pin.verify true

end Shared

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
