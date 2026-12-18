module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import Lean.Data.Json
import all Init.System.IO
import all Init.System.ST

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
local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- A matched lane comes from `lanes` and has the exact encoded policy embedded in
`item.evidence`; no other lane in `lanes` shares that policy. -/
public theorem laneFor_exact {lanes : Array SharedLane} {item : SelectedIntent} {lane : SharedLane}
    (ok : laneFor lanes item = .ok lane) :
    ∃ hex, policyHex item = .ok hex ∧
      lanes.filter (fun l => Hydra.Sql.encodeBlob l.policyBytes == hex) = #[lane] := by
  unfold laneFor at ok
  cases h : policyHex item with
  | error e => simp [h, Bind.bind, Except.bind] at ok
  | ok hex =>
    rw [h] at ok
    change (match (lanes.filter fun lane => Hydra.Sql.encodeBlob lane.policyBytes == hex).toList with
      | [lane] => Except.ok lane
      | [] => Except.error _
      | _ => Except.error _) = Except.ok lane at ok
    cases hlist : (lanes.filter fun l => Hydra.Sql.encodeBlob l.policyBytes == hex).toList with
    | nil => rw [hlist] at ok; cases ok
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hlist] at ok
        cases ok
        refine ⟨hex, rfl, ?_⟩
        apply Array.ext'
        simpa using hlist
      | cons b tail => rw [hlist] at ok; cases ok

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

/-- Every grant admitted on a shared fleet passed the protected registration
point check and the per-lane eligibility check. -/
public theorem granted {s : Shared} {call : Call} {limit a b result}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    (ok : (((s.port limit).admission s.eligibility).guardedUsing store).grant
        call.key call.operation call.request a = .ok result b) :
    ∃ u v, (s.port limit).check call a = .ok true u ∧
      s.eligible call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result b :=
  RegistrationAdmission.Port.grantedEligible (call := call) ok

private def current (s : Shared) (row : HeldPage.Row) : IO Unit := do
  let some v ← s.comparison row.call | throw (IO.userError "missing held enrollment")
  unless v.entry == .pending (some row.assignment) && decide (v.winner = some ⟨row, true⟩) do
    throw (IO.userError "changed held placement")

/-- Recheck the originating jobset lane's enrollment, authentication, grouped
decision, and live worker verification before every worker command. -/
public def checkedOwner (s : Shared) (owner : Consumer) : Consumer :=
  {owner with verify := fun held => s.current held *> owner.verify held}

/-- The exact lane selection, authentication and grouped winner check performed
before contacting the worker endpoint. -/
@[expose] public def Winner (s : Shared) (row : HeldPage.Row) (a b : Token) : Prop :=
  let sc := Identity.scope s.writer s.writer s.config .managedWarm
  ∃ item lane u v,
    ∃ o : ManagedObservation.Observation lane.rule s.config.limits item row.call.key,
    ∃ i : Fin lane.rule.placements.size,
      Enrollment.recover (Identity.ledger s.writer sc) sc (ManagedObservation.originalCall row.call) a =
        .ok (some ⟨.realization item, (o.inputs i).id, (o.inputs i).worker⟩) u ∧
      laneFor s.lanes item = .ok lane ∧
      lane.authenticate item row.call.key u = .ok () v ∧
      ManagedObservation.Observed (s.writer · true) s.config s.history s.scope lane.rule
        item row.call.key o v b ∧
      o.winner = some (i, ⟨row, true⟩) ∧
      (o.inputs i).intent = item ∧
      row.call = ManagedObservation.callAt (o.inputs i).call row.assignment ∧
      ∀ j, (o.inputs j).call.operation = row.call.operation ↔ j = i

private theorem winner {s : Shared} {row : HeldPage.Row} {a b : Token}
    (ok : s.current row a = .ok () b) : Winner s row a b := by
  unfold current at ok
  obtain ⟨_ | view, _, cmp, finish⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at finish
  split at finish
  case isFalse => contradiction
  rename_i good
  cases finish
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at good
  obtain ⟨_, won⟩ := good
  unfold comparison at cmp
  obtain ⟨_ | expected, u, recovered, rest⟩ := EST.bind_ok.mp cmp
  · cases rest
  obtain ⟨entry, id, worker⟩ := expected
  cases entry with
  | evaluation => contradiction
  | realization item =>
    obtain ⟨lane, u1, picked, rest⟩ := EST.bind_ok.mp rest
    cases hlane : laneFor s.lanes item with
    | error _ => rw [hlane] at picked; cases picked
    | ok matchedLane =>
      rw [hlane] at picked
      cases picked
      obtain ⟨⟨⟩, v, authenticated, rest⟩ := EST.bind_ok.mp rest
      obtain ⟨o, _, grouped, rest⟩ := EST.bind_ok.mp rest
      dsimp only at rest
      cases found : Fin.find? (n := lane.rule.placements.size)
          (fun i => decide ((o.inputs i).call.operation = row.call.operation)) with
      | none => rw [found] at rest; cases rest
      | some i =>
        rw [found] at rest
        dsimp only at rest
        split at rest
        case isFalse => cases rest
        rename_i same
        cases rest
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        obtain ⟨rfl, rfl⟩ := same
        have wEq := (o.coherent i).2.1.symm.trans won
        cases selected : o.winner with
        | none => rw [selected] at wEq; contradiction
        | some result =>
          obtain ⟨j, grant⟩ := result
          rw [selected] at wEq
          obtain rfl : grant = ⟨row, true⟩ := Option.some.inj wEq
          obtain ⟨callAtEq, _, intent, _, _, _, unique⟩ := o.unique selected
          have opEq := of_decide_eq_true (Fin.find?_eq_some_iff.mp found).1
          have eq := (unique i).mp opEq
          subst j
          exact ⟨item, lane, u, v, o, i, recovered, hlane, authenticated,
            ManagedObservation.observedGroup grouped, selected, intent, callAtEq, unique⟩

/-- Every answered worker command through `checkedOwner` rechecked the unique
originating lane's enrollment, authentication, winner decision at `row.assignment`,
and live worker verification. -/
public theorem command_checked {s : Shared} {owner : Consumer} {row : HeldPage.Row}
    {handle h : Control.DispatchHandle} {client : WorkerDispatch.Client}
    {p q a b : Token} {cmd : Control.Command} {reply : Control.Reply}
    (connected : (s.checkedOwner owner).connect s.config.pin row handle p = .ok client q)
    (sent : WorkerDispatch.Sent client h cmd reply a b) :
    h = handle ∧
    h = ⟨row.call.key, row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩ ∧
    row.call.request.claimant = owner.claimant ∧
    ∃ x y z view, s.Winner row a x ∧ owner.verify row x = .ok () y ∧
      Decision.read owner.writer s.config.pin owner.pool owner.limits row.call .managedWarm y =
        .ok view z ∧ view.entry = .pending (some row.assignment) ∧ view.winner = some ⟨row, true⟩ ∧
      view.receipt = some (.recorded (.granted row.assignment)) ∧ view.charged = some true ∧
      (owner.transport.send owner.scope h cmd).toIO z = .ok (.ok reply) b := by
  obtain ⟨_, rfl, same, address, y, z, view, checked, decided, pending, won, recorded, held, out⟩ :=
    NamedRealizationConsumer.Postgres.ManagedWarm.Owner.command_checked connected sent
  change (s.current row *> owner.verify row) a = .ok () y at checked
  obtain ⟨⟨⟩, x, curr, accepted⟩ := EST.bind_ok.mp checked
  have obs := winner curr
  change row.call.request.claimant = owner.claimant at same
  refine ⟨rfl, ?_, same, x, y, z, view, obs, accepted, decided, pending, won, recorded, held, out⟩
  rw [same]
  exact address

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
  let policies := s.lanes.map fun l => Hydra.Sql.encodeBlob l.policyBytes
  unless policies.toList.eraseDups.length == policies.size do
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
