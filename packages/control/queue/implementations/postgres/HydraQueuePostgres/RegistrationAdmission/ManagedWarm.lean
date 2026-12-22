module

public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.LaunchRecovery
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.RegistrationAdmission
import HydraCompletionPostgres.ResourceReserved
import HydraFoundation.Distinct
import HydraRegistryPostgres.JobsetRunRegistry
import Lean.Data.Json
import HydraQueuePostgres.Cursor
import Std.Data.HashMap
import Std.Sync.Mutex

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion Hydra.Agent

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Assembly supplies both projections from one managed pool reopened on
the guarded transaction. The route checks the configured worker, current
activation and availability separately from the original enrollment. -/
public structure Target where
  worker : String
  claimant : UInt64
  /-- Service policy shared by admission and held visits. -/
  supports : LaunchDescriptor.Expected → Bool
  available : IO (LiveAdmission.Routes UInt64 UInt64 String)
  attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
    IO (Array ResourceReservation.Load))

/-- Only first proposals accepted by the configured worker policy. -/
public def Target.accepts (target : Target) (call : Call) : Bool := Id.run do
  if isEvaluationRequest call.key.request || call.request.expected.isSome ||
      call.request.claimant != target.claimant then return false
  let .ok (_, work) := LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
  return target.supports work

/-- Preserve the same placement and worker when recovering a pending
proposal on a different page. -/
public def Target.port (target : Target) (source writer : Tx) (c : Identity.Config)
    (limit : Nat) : RegistrationAdmission.Port :=
  let s := Identity.scope source writer c .managedWarm
  let tx := Identity.ledger writer s
  let read := Identity.read source c
  { page := PostgresRegistration.Cursor.page tx s read limit
    check := fun call => do
      unless target.accepts call do return false
      let some item ← Enrollment.recover tx s call | return false
      unless item.worker == target.worker && (← (PostgresAdmission.port tx s read limit (fun _ => some item)).check call) do
        return false
      return (← target.available) call }

private def runAttached (source writer : Tx) (c : Identity.Config)
    (attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray × IO (Array ResourceReservation.Load)))
    (service : RegistrationAdmission.Port) (routes : IO (LiveAdmission.Routes UInt64 UInt64 String))
    (id : String) (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit)
    (eligibility : Option RegistrationAdmission.Eligibility) : IO AdmissionLoop.Exit := do
  let s := Identity.scope source writer c .managedWarm
  let tx := Identity.ledger writer s
  let guarded := Enrollment.ledger tx s
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (journalName s)
  let (authority, capacity) ← attach guarded
  let some pin := authority.lineage | throw (IO.userError "missing managed warm history")
  unless pin.identity == c.pin.identity && pin.domain == c.pin.domain do throw (IO.userError "changed managed warm history")
  pin.verify
  RegistrationAdmission.runUsing service journal authority (Capacity.observeLoads capacity)
    routes id planner observe eligibility

/-- Read one bounded registration page and recover pending calls from the
same protected caller. Both fresh and resumed grants recheck the retained
worker, exact source entry and availability after reserve. An observation
does not replace the worker's authoritative activation check at launch. -/
public def runOnce (source writer : Tx) (c : Identity.Config) (target : Target)
    (limit : Nat) (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit)
    (eligibility : Option RegistrationAdmission.Eligibility := none) : IO AdmissionLoop.Exit := do
  unless c.policy = eligibility.bind (·.policy) ∧
      c.policy.all (fun p => p.worker == target.worker && p.claimant == target.claimant) do
    throw (IO.userError "managed admission check differs from registration policy")
  unless c.scopes.isEmpty && 0 < limit && limit ≤ 256 && !id.trimAscii.isEmpty &&
      !target.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm admission scope")
  let routes := do
    let ready ← target.available
    return fun call => ready call && target.accepts call
  runAttached source writer c target.attach (target.port source writer c limit) routes id planner observe eligibility

open ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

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
  let (e, n) := (link.evaluator, item.origin.attempt.invocation)
  unless n > 0 do throw (IO.userError "invalid grouped invocation")
  let [(token, run)] := (← PostgresJobsetRunRegistry.pageThroughUsing
      (Identity.read e.source e.config) scope.toUTF8 (n - 1) n 1 e.config.allocation).toList
    | throw (IO.userError "missing grouped trigger")
  unless run.attempt = item.origin.attempt do throw (IO.userError "changed grouped attempt")
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority)
  let some (_, some (expected, address)) ← Successor.Observation.inspectAnyGroup link render scope token placement id
    | throw (IO.userError "missing grouped transfer")
  unless expected = item ∧ address = key do throw (IO.userError "changed grouped transfer")

/-- Extract the hexadecimal report policy bytes embedded by `ManagedWarm.classify`
in `item.evidence`'s `managedEvaluation` tuple. -/
public def policyHex (item : SelectedIntent) : Except String String := do
  let json : Lean.Json ← PostgresSql.parseUtf8Json "invalid managed citation UTF-8" item.evidence
  let some first := (← json.getObjValAs? (Array Lean.Json) "managedEvaluation")[0]? | throw "missing managedEvaluation policy"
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

private def role (g : Group) : HeldRound.Role := .realization firstRealization lastRealization g.claimants
private def cursor (g : Group) : HeldRound.Postgres.Cursor.Scope :=
  ⟨g.role, g.config.pin, g.config.pool, g.config.limits, .managedWarm⟩
private def ownerFor (g : Group) (call : Decision.Call) : IO Consumer := do
  let some owner := g.owners.find? (·.claimant == call.request.claimant) | throw (IO.userError "unconfigured managed claimant")
  return owner

private def comparison (g : Group) (call : Decision.Call) : IO (Option Decision.View) := do
  let (c, s) := (g.config, Identity.scope g.writer g.writer g.config .managedWarm)
  let some expected ← Enrollment.recover (Identity.ledger g.writer s) s (ManagedObservation.originalCall call) | return none
  let .realization item := expected.entry | throw (IO.userError "expected a realization")
  let lane ← IO.ofExcept (selectLane g.lanes item)
  lane.authenticate item call.key
  let o ← ManagedObservation.observe (g.writer · true) c g.history g.scope lane.rule item call.key
  let some i := Fin.find? (n := lane.rule.placements.size) (fun i => decide ((o.inputs i).call.operation = call.operation))
    | throw (IO.userError "unknown placement")
  unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do throw (IO.userError "changed managed alternative")
  return some (o.views i)

/-- Repeated for the selected call, including pending retry and after reserve.
Durable replies are acknowledged before the loop checks eligibility. -/
public def eligible (g : Group) (call : Decision.Call) : IO Bool := do
  if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
  let some view ← g.comparison call | return false
  unless view.winner.isNone && view.receipt.isNone do return false
  let owner ← g.ownerFor call
  let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
  unless owner.supports work do return false
  match g.admissible with | none => owner.challenge | some check => check owner.claimant

/-- Batch-local offer filter: probes route readiness concurrently across all
`g.owners` once per planning batch, and memoizes `(Enrollment.recover,
lane.authenticate, ManagedObservation.observe)` per work key across placements
in that batch. Pre-prepare authorization and post-reserve `guardGrant` continue
to call the uncached live `g.eligible`. -/
public def eligibleOffers (g : Group) : IO (Decision.Call → IO Bool) := do
  let probeTasks ← g.owners.mapM fun owner =>
    IO.asTask (prio := .dedicated) do
      match g.admissible with
      | none => owner.challenge
      | some check => check owner.claimant
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error Bool)))
  let mut routeReady : Std.HashMap UInt64 (Except IO.Error Bool) := {}
  for (owner, result) in g.owners.zip probeResults do
    routeReady := routeReady.insert owner.claimant result
  let cache ← Std.Mutex.new ({} : Std.HashMap (UInt64 × UInt64) (Std.HashMap UInt64 (Decision.Call × Decision.View)))
  let (c, s) := (g.config, Identity.scope g.writer g.writer g.config .managedWarm)
  return fun call => do
    if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
    let keyPair := (call.key.request, call.key.generation)
    let view? ← cache.atomically do
      let map ← get
      if let some byOp := map[keyPair]? then
        let some (expectedCall, view) := byOp[call.operation]?
          | throw (IO.userError "unknown placement")
        if ManagedObservation.originalCall call != expectedCall then return none
        return some view
      let some expected ← Enrollment.recover (Identity.ledger g.writer s) s (ManagedObservation.originalCall call)
        | return none
      let .realization item := expected.entry | throw (IO.userError "expected a realization")
      let lane ← IO.ofExcept (selectLane g.lanes item)
      lane.authenticate item call.key
      let o ← ManagedObservation.observe (g.writer · true) c g.history g.scope lane.rule item call.key
      let mut byOp : Std.HashMap UInt64 (Decision.Call × Decision.View) := {}
      for i in List.finRange lane.rule.placements.size do
        let inp := o.inputs i
        byOp := byOp.insert inp.call.operation (inp.call, o.views i)
      set (map.insert keyPair byOp)
      let some i := Fin.find? (n := lane.rule.placements.size) (fun i => decide ((o.inputs i).call.operation = call.operation))
        | throw (IO.userError "unknown placement")
      unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do
        throw (IO.userError "changed managed alternative")
      return some (o.views i)
    let some view := view? | return false
    unless view.winner.isNone && view.receipt.isNone do return false
    let owner ← g.ownerFor call
    let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
    unless owner.supports work do return false
    match routeReady[owner.claimant]? with
    | some (.ok ready) => return ready
    | some (.error err) => throw err
    | none => return false

public def eligibility (g : Group) : RegistrationAdmission.Eligibility := ⟨g.eligibleOffers, g.eligible, none⟩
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
  let window := HeldPage.window g.config.pin g.config.pool g.config.limits firstRealization lastRealization .managedWarm
  let row : HeldPage.Row := ⟨grant.call, grant.assignment, ← IO.ofExcept (chargeVector window.limits grant.call.request.descriptor)⟩
  g.current row
  if let some isDormant := g.deferCold then
    if let .pending ← owner.store.read row.call.key then if ← isDormant owner.claimant then return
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
    unless policies.allDistinct do throw (IO.userError "shared grouped lanes must have distinct report policies")
  for lane in g.lanes do
    let _ ← IO.ofExcept (PlacementSet.validate lane.rule)
    unless lane.rule.placements.map (·.claimant) == g.claimants do throw (IO.userError "grouped lane claimants differ from fleet order")
  let verifyTasks ← g.lanes.mapM fun lane => IO.asTask (prio := .dedicated) lane.verifyPolicy
  let verifyResults ← verifyTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error Unit)))
  for result in verifyResults do
    IO.ofExcept result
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

/-- Historical-aware variant of `authenticateTransfer` supporting pre-expansion
realizations after a fenced shared group expansion. -/
public def authenticateTransferWithHistory (link : Postgres.ManagedWarm.GroupLink)
    (mkRender : Array ResourceReservation.Limit → Render) (scope : String)
    (placement : EvaluationEnrollment.Placement) (item : SelectedIntent) (key : Key) : IO Unit := do
  let (e, n) := (link.evaluator, item.origin.attempt.invocation)
  unless n > 0 do throw (IO.userError "invalid grouped invocation")
  let [(token, run)] := (← PostgresJobsetRunRegistry.pageThroughUsing
      (Identity.read e.source e.config) scope.toUTF8 (n - 1) n 1 e.config.allocation).toList
    | throw (IO.userError "missing grouped trigger")
  unless run.attempt = item.origin.attempt do throw (IO.userError "changed grouped attempt")
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse link.rule.authority)
  let some (_, some (expected, address)) ←
      NamedEvaluationMaterialization.Postgres.Successor.Observation.inspectAnyGroupWithHistory
        link mkRender scope token placement id
    | throw (IO.userError "missing grouped transfer")
  unless expected = item ∧ address = key do throw (IO.userError "changed grouped transfer")

/-- Select the configured lane and effective pre/post-expansion rule for `item`
using parallel `(policyBytes, evaluatorRead)` entries aligned with `g.lanes`. -/
public def resolveLaneWithHistory (g : Group)
    (laneMeta : Array (ByteArray × (String → IO String)))
    (item : SelectedIntent) : IO (Lane × Rule) := do
  let itemHex ← IO.ofExcept (policyHex item)
  let dRead := (g.writer · true)
  let mut matched : Array (Lane × Rule) := #[]
  for idx in [:g.lanes.size] do
    let some lane := g.lanes[idx]? | continue
    let some (polBytes, eRead) := laneMeta[idx]? | continue
    let curHex := Hydra.Sql.encodeBlob polBytes
    if itemHex == curHex then
      matched := matched.push (lane, lane.rule)
    else
      match ← (NamedEvaluationMaterialization.Postgres.GroupExpansion.resolveRuleForItem
          eRead dRead curHex lane.rule g.config.limits item).toBaseIO with
      | .ok (effRule, _, _) => matched := matched.push (lane, effRule)
      | .error _ => pure ()
  match matched.toList with
  | [pair] => return pair
  | [] => throw (IO.userError "realization belongs to an unconfigured jobset lane")
  | _ => throw (IO.userError "ambiguous jobset lane policy")

private def comparisonWithHistory (g : Group)
    (laneMeta : Array (ByteArray × (String → IO String))) (call : Decision.Call) :
    IO (Option Decision.View) := do
  let (c, s) := (g.config, Identity.scope g.writer g.writer g.config .managedWarm)
  let some expected ← Enrollment.recover (Identity.ledger g.writer s) s (ManagedObservation.originalCall call)
    | return none
  let .realization item := expected.entry | throw (IO.userError "expected a realization")
  let (lane, effRule) ← g.resolveLaneWithHistory laneMeta item
  lane.authenticate item call.key
  let o ← ManagedObservation.observeWithRoster (g.writer · true) c g.history g.scope effRule item call.key g.claimants
  let some i := Fin.find? (n := effRule.placements.size) (fun i => decide ((o.inputs i).call.operation = call.operation))
    | throw (IO.userError "unknown placement")
  unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do
    throw (IO.userError "changed managed alternative")
  return some (o.views i)

/-- Historical-aware eligibility check for post-expansion admission. -/
public def eligibleWithHistory (g : Group)
    (laneMeta : Array (ByteArray × (String → IO String))) (call : Decision.Call) : IO Bool := do
  if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
  let some view ← g.comparisonWithHistory laneMeta call | return false
  unless view.winner.isNone && view.receipt.isNone do return false
  let owner ← g.ownerFor call
  let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
  unless owner.supports work do return false
  match g.admissible with | none => owner.challenge | some check => check owner.claimant

/-- Historical-aware batch-local offer filter for post-expansion admission. -/
public def eligibleOffersWithHistory (g : Group)
    (laneMeta : Array (ByteArray × (String → IO String))) : IO (Decision.Call → IO Bool) := do
  let probeTasks ← g.owners.mapM fun owner =>
    IO.asTask (prio := .dedicated) do
      match g.admissible with
      | none => owner.challenge
      | some check => check owner.claimant
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error Bool)))
  let mut routeReady : Std.HashMap UInt64 (Except IO.Error Bool) := {}
  for (owner, result) in g.owners.zip probeResults do
    routeReady := routeReady.insert owner.claimant result
  let cache ← Std.Mutex.new ({} : Std.HashMap (UInt64 × UInt64) (Std.HashMap UInt64 (Decision.Call × Decision.View)))
  let (c, s) := (g.config, Identity.scope g.writer g.writer g.config .managedWarm)
  return fun call => do
    if call.request.expected.isSome || isEvaluationRequest call.key.request then return false
    let keyPair := (call.key.request, call.key.generation)
    let view? ← cache.atomically do
      let map ← get
      if let some byOp := map[keyPair]? then
        let some (expectedCall, view) := byOp[call.operation]?
          | throw (IO.userError "unknown placement")
        if ManagedObservation.originalCall call != expectedCall then return none
        return some view
      let some expected ← Enrollment.recover (Identity.ledger g.writer s) s (ManagedObservation.originalCall call)
        | return none
      let .realization item := expected.entry | throw (IO.userError "expected a realization")
      let (lane, effRule) ← g.resolveLaneWithHistory laneMeta item
      lane.authenticate item call.key
      let o ← ManagedObservation.observeWithRoster (g.writer · true) c g.history g.scope effRule item call.key g.claimants
      let mut byOp : Std.HashMap UInt64 (Decision.Call × Decision.View) := {}
      for i in List.finRange effRule.placements.size do
        let inp := o.inputs i
        byOp := byOp.insert inp.call.operation (inp.call, o.views i)
      set (map.insert keyPair byOp)
      let some i := Fin.find? (n := effRule.placements.size) (fun i => decide ((o.inputs i).call.operation = call.operation))
        | throw (IO.userError "unknown placement")
      unless (o.inputs i).id == expected.id && (o.inputs i).worker == expected.worker do
        throw (IO.userError "changed managed alternative")
      return some (o.views i)
    let some view := view? | return false
    unless view.winner.isNone && view.receipt.isNone do return false
    let owner ← g.ownerFor call
    let .ok (_, work) := Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
    unless owner.supports work do return false
    match routeReady[owner.claimant]? with
    | some (.ok ready) => return ready
    | some (.error err) => throw err
    | none => return false

/-- Historical-aware variant of `admit` that supports pre-expansion realizations
alongside newly expanded triggers. -/
public def admitWithHistory (g : Group) (laneMeta : Array (ByteArray × (String → IO String)))
    (limit : Nat)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) : IO Unit := do
  unless 0 < limit && limit ≤ 256 do throw (IO.userError "invalid admission batch")
  let label := if g.lanes.size > 1 then "managed-shared-group" else "managed-group"
  let elig : RegistrationAdmission.Eligibility :=
    ⟨g.eligibleOffersWithHistory laneMeta, g.eligibleWithHistory laneMeta, none⟩
  let .stopped ← runAttached g.writer g.writer g.config g.attach (g.port limit)
      (pure fun _ => true) label planner observe (some elig)
    | throw (IO.userError s!"interrupted {label} admission")

/-- Historical-aware variant of `visitPage` allowing pre-expansion held grants
to settle and release cleanly under the expanded fleet roster. -/
public def visitPageWithHistory (g : Group) (laneMeta : Array (ByteArray × (String → IO String)))
    (batch : Nat) : IO Unit := do
  for lane in g.lanes do lane.verifyPolicy
  let page ← HeldRound.Postgres.Cursor.openSource g.writer g.cursor batch
  let checkCurrent (row : HeldPage.Row) : IO Unit := do
    let some v ← g.comparisonWithHistory laneMeta row.call | throw (IO.userError "missing held enrollment")
    unless v.entry == .pending (some row.assignment) && decide (v.winner = some ⟨row, true⟩) do
      throw (IO.userError "changed held placement")
  HeldRound.run page (fun grant => do
    let owner ← g.ownerFor grant.call
    let window := HeldPage.window g.config.pin g.config.pool g.config.limits firstRealization lastRealization .managedWarm
    let row : HeldPage.Row := ⟨grant.call, grant.assignment, ← IO.ofExcept (chargeVector window.limits grant.call.request.descriptor)⟩
    checkCurrent row
    if let some isDormant := g.deferCold then
      if let .pending ← owner.store.read row.call.key then if ← isDormant owner.claimant then return
    let checked := {owner with verify := fun held => checkCurrent held *> owner.verify held}
    discard <| NamedRealizationConsumer.Postgres.ManagedWarm.visit checked g.config.pin row)
    g.config.pin.verify true

end Group

namespace Replan

local notation "Store" => ReservedEvidenceStore UInt64 UInt64 String ByteArray
local notation "Journal" => Recovery.Journal UInt64 UInt64 String
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

/-- Result of attempting to retire an unused cold grant and optionally replan
it onto a fallback worker in the same enrolled group. -/
public inductive Outcome where
  /-- A worker already claimed the assignment; left untouched for quiescence settlement. -/
  | claimed
  /-- The unused assignment was fenced (`retired-unused`) and released, without
  issuing a replacement grant. -/
  | retiredUnused
  /-- The unused assignment was fenced and released, and replacement `assignment`
  was granted to `claimant` under enrolled operation `operation`. -/
  | replanned (claimant : UInt64) (operation : UInt64) (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

/-- Result of retiring a claimed held grant for an externally attested vanished
worker instance (e.g., a deleted/preempted Kubernetes Pod using an isolated
local Nix store) and optionally replanning onto a fallback worker. -/
public inductive ClaimedLossOutcome where
  /-- The grant has not been claimed by any worker yet; use `retireAndReplan`. -/
  | unrecorded
  /-- The recorded launch belongs to a different worker instance; fail closed. -/
  | wrongActor
  /-- The claimed launch was fenced (`retired-claimed`), its quiescence evidence
  was recorded, and its held slot was released, without issuing a replacement. -/
  | retiredClaimed
  /-- The vanished claim was fenced, quieted, and released, and replacement
  `assignment` was granted to `claimant` under enrolled operation `operation`. -/
  | replanned (claimant : UInt64) (operation : UInt64) (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

private def retireTarget {α : Type} (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (releaseErr : String) (retired : α)
    (replanned : UInt64 → UInt64 → Authorized.Assignment → α)
    (retire : Dispatch → IO (Except α Store))
    (fleetClaimants : Option (Array UInt64) := none) : IO α := do
  let o ← match fleetClaimants with
    | none => ManagedObservation.observe (writer · true) config history scope rule item key
    | some roster => ManagedObservation.observeWithRoster (writer · true) config history scope rule item key roster
  let some (winIdx, grant) := o.winner | throw (IO.userError "no active grant to retire")
  let a := grant.row.assignment
  unless o.entry == .pending (some a) && grant.held &&
      grant.row.call.request.claimant == targetClaimant do
    throw (IO.userError "grant is not a pending held assignment on the target claimant")
  let d : Dispatch := ⟨grant.row.call.operation, targetClaimant, a, grant.row.call.request.descriptor⟩
  match ← retire d with
  | .error early => return early
  | .ok store =>
    unless ← store.release key a do throw (IO.userError releaseErr)
    let some nextClaimant := fallback | return retired
    let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
        decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant))
      | throw (IO.userError "fallback claimant is not another enrolled alternative")
    unless ← admissible nextClaimant do return retired
    let nextInput := (o.inputs nextIdx).call
    match ← store.grant key nextInput.operation {nextInput.request with expected := some a} with
    | .grant (.recorded (.granted nextAssign)) =>
      unless nextAssign == a + 1 do throw (IO.userError "unexpected replacement assignment number")
      return replanned nextClaimant nextInput.operation nextAssign
    | _ => return retired

private def retireUnused (key : Key) (targetClaimant : UInt64)
    (openPool : UInt64 → IO (Journal × Store)) (d : Dispatch) : IO (Except Outcome Store) := do
  let (journal, store) ← openPool targetClaimant
  match ← journal.retire key d with
  | .claimed => return .error .claimed
  | .unavailable => throw (IO.userError "launch journal unavailable for unused retirement")
  | .unused => return .ok store

private def retireClaimed {Actor : Type} [BEq Actor] (key : Key) (targetClaimant : UInt64)
    (vanishedActor : Actor) (evidence : String)
    (openPool : UInt64 → IO (Journal × Store × (Key → Dispatch → Recovery.ExecutionIdentity → IO (Option Actor))))
    (d : Dispatch) : IO (Except ClaimedLossOutcome Store) := do
  let (journal, store, readInstance) ← openPool targetClaimant
  let some managed := journal.managed | throw (IO.userError "missing managed launch journal")
  let some perm ← managed.read key d | return .error .unrecorded
  let some recordedActor ← readInstance key d perm.identity | return .error .wrongActor
  unless recordedActor == vanishedActor do return .error .wrongActor
  match ← journal.retire key d with
  | .unused => return .error .unrecorded
  | .unavailable => throw (IO.userError "launch journal unavailable for claimed-loss retirement")
  | .claimed =>
    unless ← managed.recordQuiet key d ⟨perm.identity, evidence⟩ do
      throw (IO.userError "failed to record external quiescence evidence")
    return .ok store

/-- Atomically retire an unused held assignment on `targetClaimant`, release
its slot, and optionally grant `assignment + 1` to `fallback` (another enrolled
alternative in `rule`) if `admissible fallback` succeeds and capacity is free. -/
public def retireAndReplan (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Journal × Store))
    (fleetClaimants : Option (Array UInt64) := none) : IO Outcome :=
  retireTarget writer config history scope rule item key targetClaimant fallback admissible
    "failed to release retired-unused slot" .retiredUnused .replanned
    (retireUnused key targetClaimant openPool) fleetClaimants

/-- Atomically retire a claimed held assignment on `targetClaimant` after
confirming its recorded `Actor` matches `vanishedActor` (external attestation
that the isolated worker Pod vanished before durable join), record `evidence`,
release the held slot, and optionally grant `assignment + 1` to `fallback`. -/
public def retireClaimedAndReplan {Actor : Type} [BEq Actor]
    (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (vanishedActor : Actor) (evidence : String)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Journal × Store × (Key → Dispatch → Recovery.ExecutionIdentity → IO (Option Actor))))
    (fleetClaimants : Option (Array UInt64) := none) :
    IO ClaimedLossOutcome := do
  unless !evidence.isEmpty && evidence.toUTF8.size ≤ 4096 do
    throw (IO.userError "invalid external quiescence evidence")
  retireTarget writer config history scope rule item key targetClaimant fallback admissible
    "failed to release retired-claimed slot" .retiredClaimed .replanned
    (retireClaimed key targetClaimant vanishedActor evidence openPool) fleetClaimants

/-- Result of conditional unused retirement (`--if-unclaimed` and/or
`--require-replacement`). Unlike legacy `retireAndReplan`, `claimed` never
modifies an existing launch row, and `fallbackUnavailable`/`fallbackOccupied`
perform zero database writes. -/
public inductive ConditionalOutcome where
  /-- A worker already claimed the assignment; left completely untouched (not fenced). -/
  | claimed
  /-- The unused assignment was fenced (`retired-unused`) and released, without
  issuing a replacement grant. -/
  | retiredUnused
  /-- The requested fallback route is currently unavailable/disabled; zero writes performed. -/
  | fallbackUnavailable
  /-- The requested fallback route lacks capacity or operation is occupied; zero writes performed. -/
  | fallbackOccupied
  /-- The unused (or previously quiesced) assignment transitioned atomically to
  replacement `assignment` on `claimant` under enrolled operation `operation`. -/
  | replanned (claimant : UInt64) (operation : UInt64) (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

/-- Retire an unused held assignment with optional atomic non-fencing
(`ifUnclaimed`) and atomic replacement-or-no-change (`requireReplacement`)
guarantees. -/
public def retireAndReplanConditional (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Journal × Store))
    (ifUnclaimed : Bool := false) (requireReplacement : Bool := false)
    (fleetClaimants : Option (Array UInt64) := none) : IO ConditionalOutcome := do
  if !ifUnclaimed && !requireReplacement then
    match ← retireAndReplan writer config history scope rule item key targetClaimant fallback admissible openPool fleetClaimants with
    | .claimed => return .claimed
    | .retiredUnused => return .retiredUnused
    | .replanned who op assign => return .replanned who op assign
  let o ← match fleetClaimants with
    | none => ManagedObservation.observe (writer · true) config history scope rule item key
    | some roster => ManagedObservation.observeWithRoster (writer · true) config history scope rule item key roster
  let some (winIdx, grant) := o.winner | throw (IO.userError "no active grant to retire")
  let a := grant.row.assignment
  unless o.entry == .pending (some a) && grant.held &&
      grant.row.call.request.claimant == targetClaimant do
    throw (IO.userError "grant is not a pending held assignment on the target claimant")
  let targetOp := grant.row.call.operation
  let targetDesc ← Sql.encodeDispatchDescriptor grant.row.call.request.descriptor
  let table := ResourceReservedPostgres.table
  let parent := PostgresSql.parentKey key
  if requireReplacement then
    let some nextClaimant := fallback
      | throw (IO.userError "--require-replacement requires a fallback claimant")
    let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
        decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant))
      | throw (IO.userError "fallback claimant is not another enrolled alternative")
    unless ← admissible nextClaimant do return .fallbackUnavailable
    let nextInput := (o.inputs nextIdx).call
    let limits ← ResourceReservedPostgres.ordered config.pool config.limits
    let demand ← IO.ofExcept (ResourceReservedPostgres.charges limits nextInput.request.descriptor)
    let quota := ResourceReservedPostgres.vector (limits.map fun l => toString l.maximum)
    let nextDesc ← Sql.encodeDispatchDescriptor nextInput.request.descriptor
    let nextAssign := a + 1
    let fenceBranch := if ifUnclaimed then
        "RETURN;"
      else
        s!"UPDATE {table}.launches SET state = 'retired-claimed'
          WHERE {parent} AND assignment = {a} AND state = 'claimed';"
    let sql := s!"{ResourceReservedPostgres.lock}
      DO $replan_atomic$
      DECLARE
        lstate text;
        demand bigint[] := {demand};
        quota bigint[] := {quota};
        res text;
      BEGIN
        PERFORM set_config('hydra.replan_outcome', 'error', true);
        PERFORM 1 FROM {table}.recoverable_requests
          WHERE {parent} AND state = 'pending' AND winning_operation = {targetOp} FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'grant is not a pending held assignment on the target claimant'; END IF;
        PERFORM 1 FROM {table}.slot_grants
          WHERE {parent} AND operation = {targetOp} AND held FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'grant is not a pending held assignment on the target claimant'; END IF;
        PERFORM 1 FROM {table}.recoverable_grants
          WHERE {parent} AND operation = {targetOp} AND claimant = {targetClaimant}
            AND assignment = {a} AND descriptor = decode('{targetDesc}', 'hex');
        IF NOT FOUND THEN RAISE EXCEPTION 'target grant descriptor mismatch'; END IF;
        SELECT state INTO lstate FROM {table}.launches WHERE {parent} AND assignment = {a} FOR UPDATE;
        IF lstate = 'claimed' OR lstate = 'retired-claimed' THEN
          PERFORM set_config('hydra.replan_outcome', 'claimed', true);
          {fenceBranch}
          RETURN;
        END IF;
        IF lstate IS NOT NULL AND lstate <> 'retired-unused' THEN
          RAISE EXCEPTION 'unexpected launch state during unused retirement';
        END IF;
        -- Check fallback eligibility and capacity (excluding the target slot's own hold) BEFORE mutating.
        IF EXISTS (SELECT 1 FROM {table}.recoverable_grants WHERE {parent} AND operation = {nextInput.operation}) THEN
          PERFORM set_config('hydra.replan_outcome', 'fallback-occupied', true);
          RETURN;
        END IF;
        IF EXISTS (SELECT 1 FROM generate_subscripts(quota, 1) AS i
            WHERE demand[i] > quota[i] - (
              SELECT COALESCE(sum(s.charges[i]), 0) FROM {table}.slot_grants s
              WHERE s.held AND NOT (s.request_id = {key.request} AND s.generation = {key.generation} AND s.operation = {targetOp})
            )) THEN
          PERFORM set_config('hydra.replan_outcome', 'fallback-occupied', true);
          RETURN;
        END IF;
        INSERT INTO {table}.launches (request_id, generation, assignment, state)
          VALUES ({key.request}, {key.generation}, {a}, 'retired-unused')
          ON CONFLICT (request_id, generation, assignment) DO NOTHING;
        UPDATE {table}.slot_grants SET held = false
          WHERE {parent} AND operation = {targetOp} AND held;
        IF NOT FOUND THEN RAISE EXCEPTION 'failed to release retired-unused slot'; END IF;
        res := {table}.record_grant_request({key.request}, {key.generation}, {nextInput.operation},
          {nextClaimant}, '{a}', decode('{nextDesc}', 'hex'));
        IF res IS DISTINCT FROM '{nextAssign}' THEN
          RAISE EXCEPTION 'unexpected replacement assignment result: %', res;
        END IF;
        INSERT INTO {table}.slot_grants (request_id, generation, operation, held, charges)
          VALUES ({key.request}, {key.generation}, {nextInput.operation}, true, demand);
        PERFORM set_config('hydra.replan_outcome', 'replanned', true);
      END $replan_atomic$;
      SELECT current_setting('hydra.replan_outcome');"
    match ← writer sql false with
    | "claimed" => return .claimed
    | "fallback-occupied" => return .fallbackOccupied
    | "replanned" => return .replanned nextClaimant nextInput.operation nextAssign
    | other => throw (IO.userError s!"unexpected atomic replan outcome: {other}")
  else
    -- ifUnclaimed = true, requireReplacement = false: never fence a claimed launch!
    let sql := s!"{ResourceReservedPostgres.lock}
      DO $retire_if_unclaimed$
      DECLARE lstate text;
      BEGIN
        PERFORM 1 FROM {table}.recoverable_requests
          WHERE {parent} AND state = 'pending' AND winning_operation = {targetOp} FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'grant is not a pending held assignment on the target claimant'; END IF;
        PERFORM 1 FROM {table}.slot_grants
          WHERE {parent} AND operation = {targetOp} AND held FOR UPDATE;
        IF NOT FOUND THEN RAISE EXCEPTION 'grant is not a pending held assignment on the target claimant'; END IF;
        PERFORM 1 FROM {table}.recoverable_grants
          WHERE {parent} AND operation = {targetOp} AND claimant = {targetClaimant}
            AND assignment = {a} AND descriptor = decode('{targetDesc}', 'hex');
        IF NOT FOUND THEN RAISE EXCEPTION 'target grant descriptor mismatch'; END IF;
        INSERT INTO {table}.launches (request_id, generation, assignment, state)
          VALUES ({key.request}, {key.generation}, {a}, 'retired-unused')
          ON CONFLICT (request_id, generation, assignment) DO NOTHING;
        SELECT state INTO lstate FROM {table}.launches WHERE {parent} AND assignment = {a};
        IF lstate = 'retired-unused' THEN
          UPDATE {table}.slot_grants SET held = false
            WHERE {parent} AND operation = {targetOp} AND held;
          IF NOT FOUND THEN RAISE EXCEPTION 'failed to release retired-unused slot'; END IF;
        END IF;
        PERFORM set_config('hydra.retire_state', COALESCE(lstate, 'unknown'), true);
      END $retire_if_unclaimed$;
      SELECT current_setting('hydra.retire_state');"
    match ← writer sql false with
    | "claimed" | "retired-claimed" => return .claimed
    | "retired-unused" =>
      let (_, store) ← openPool targetClaimant
      let some nextClaimant := fallback | return .retiredUnused
      let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
          decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant))
        | throw (IO.userError "fallback claimant is not another enrolled alternative")
      unless ← admissible nextClaimant do return .retiredUnused
      let nextInput := (o.inputs nextIdx).call
      match ← store.grant key nextInput.operation {nextInput.request with expected := some a} with
      | .grant (.recorded (.granted nextAssign)) =>
        unless nextAssign == a + 1 do throw (IO.userError "unexpected replacement assignment number")
        return .replanned nextClaimant nextInput.operation nextAssign
      | _ => return .retiredUnused
    | other => throw (IO.userError s!"unexpected conditional retire state: {other}")

/-- Replan a pending request whose winning assignment was ALREADY durably
quiesced and released (for example, `retired-claimed` with non-null
`quiet_evidence` and `held = false`, or `retired-unused` with `held = false`).
Never manufactures quiet evidence and refuses any held or unquieted grant. -/
public def replanQuiesced (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant fallbackClaimant : UInt64)
    (admissible : UInt64 → IO Bool) (openPool : UInt64 → IO (Journal × Store))
    (fleetClaimants : Option (Array UInt64) := none) :
    IO ConditionalOutcome := do
  let o ← match fleetClaimants with
    | none => ManagedObservation.observe (writer · true) config history scope rule item key
    | some roster => ManagedObservation.observeWithRoster (writer · true) config history scope rule item key roster
  let some (winIdx, grant) := o.winner | throw (IO.userError "no active grant to replan")
  let a := grant.row.assignment
  unless o.entry == .pending (some a) && !grant.held &&
      grant.row.call.request.claimant == targetClaimant do
    throw (IO.userError "grant is not a pending released assignment on the target claimant")
  let table := ResourceReservedPostgres.table
  let parent := PostgresSql.parentKey key
  let closed ← writer s!"SELECT CASE
    WHEN EXISTS (SELECT 1 FROM {table}.launches
      WHERE {parent} AND assignment = {a}
        AND (state = 'retired-unused' OR (state = 'retired-claimed' AND quiet_evidence IS NOT NULL)))
    THEN 'closed' ELSE 'open' END" true
  unless closed == "closed" do
    throw (IO.userError "released assignment lacks authoritative launch closure evidence")
  let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
      decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = fallbackClaimant))
    | throw (IO.userError "fallback claimant is not another enrolled alternative")
  unless ← admissible fallbackClaimant do return .fallbackUnavailable
  let nextInput := (o.inputs nextIdx).call
  let (_, store) ← openPool targetClaimant
  match ← store.grant key nextInput.operation {nextInput.request with expected := some a} with
  | .grant (.recorded (.granted nextAssign)) =>
    unless nextAssign == a + 1 do throw (IO.userError "unexpected replacement assignment number")
    return .replanned fallbackClaimant nextInput.operation nextAssign
  | .reservationRefused => return .fallbackOccupied
  | .grant _ => return .fallbackOccupied

end Replan
end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
