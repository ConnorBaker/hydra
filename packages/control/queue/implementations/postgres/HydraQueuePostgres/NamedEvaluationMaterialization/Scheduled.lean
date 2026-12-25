module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraCompletionPostgres.ResourceReserved
public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraSqlPostgres.Service
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraRegistryPostgres.RealizationRegistration
import HydraQueuePostgres.Cursor

/-! Scheduled trigger lookup, enrollment, read-only observation, and configuration. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Ledger Link)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

namespace Scheduled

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
  let guarded := PostgresAdmission.Identity.sourceTx e.source e.config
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
  let some run ← (← registry e).lookup trigger.scope.toUTF8 trigger.token | throw (IO.userError "missing scheduled trigger")
  unless run.attempt = trigger.run.attempt ∧ run.request = trigger.run.request ∧
      run.binding = trigger.run.binding do throw (IO.userError "scheduled trigger changed")
  return run

/-- Decode and require a single scheduled evaluator placement from raw binding bytes. -/
public def decodePlacement (binding : ByteArray) : Except String (Lean.Json × EvaluationEnrollment.Placement) := do
  let json ← Lean.Json.parse (← PostgresSql.decodeUtf8 "invalid scheduled binding" binding)
  let .single enrolled ← EvaluationEnrollment.Schedule.decode json | throw "expected one scheduled evaluator"
  return (json, enrolled)

/-- Look up a scheduled trigger, decode its single placement and verify it against
the expected placement. -/
public def lookupPlacement (e : Ledger) (scope : String) (token : ByteArray)
    (placement : EvaluationEnrollment.Placement) : IO (Run × Lean.Json) := do
  let some run ← (← registry e).lookup scope.toUTF8 token | throw (IO.userError "missing scheduled trigger")
  let (registration, enrolled) ← IO.ofExcept (decodePlacement run.binding)
  unless enrolled == placement do throw (IO.userError "changed scheduled evaluation placement")
  return (run, registration)

private def offerFor (l : ManagedWarm.Transfer grouped) (scope : String) (run : Run) :
    IO (LiveAdmission.Placement UInt64 UInt64 String) := do
  let _ ← IO.ofExcept (decodePlacement run.binding)
  IO.ofExcept (verifySelections run.binding #[l.rule])
  let [offer] := (← (PostgresEnrollment.Entry.evaluation scope.toUTF8 run.request run.binding run.attempt).offers
    l.evaluator.config.limits).toList | throw (IO.userError "missing scheduled offer")
  return offer

/-- Reconstruct the first comparison for one protected authority and
claimant. No evaluator transport or Start capability is needed. -/
public def proposalAt (l : ManagedWarm.Transfer grouped) (trigger : Trigger) (id : JournalAuthority.Id)
    (claimant : UInt64) : IO (Call × PostgresAdmission.Expected) := do
  let run ← lookup l.evaluator trigger
  let offer ← offerFor l trigger.scope run
  let call : Call := ⟨⟨run.attempt.invocation, run.attempt.number⟩, offer.operation, ⟨offer.claimant, none, offer.descriptor⟩⟩
  let work ← IO.ofExcept (PostgresEnrollment.evaluationWork call)
  unless work.authority == id.val && offer.claimant == claimant &&
      work.authority == l.rule.authority && work.profile == l.rule.profile do
    throw (IO.userError "changed scheduled evaluator policy")
  return (call, ⟨PostgresEnrollment.Entry.evaluation trigger.scope.toUTF8 run.request run.binding run.attempt, offer.id, offer.worker⟩)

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
  let e := l.evaluator; let c := e.config
  let view ← ResourceReservedPostgres.Decision.read e.readTx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  unless view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some call ∧
      (← PostgresAdmission.Identity.recover e.source e.writer c call) = some original do
    throw (IO.userError "unconfirmed scheduled evaluator grant")
  return some ⟨call, 0, id.val⟩

/-- Transfer the first selected answer under the exact evaluator grant.
The existing managed adapter alone registers and enrolls a realization. -/
public def deliver (l : Link) (render : Render) (trigger : Trigger) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO (SelectedIntent × Call) := do
  let some grant ← observe l trigger route | throw (IO.userError "scheduled evaluator not granted")
  ManagedWarm.deliver l render grant route

end Scheduled

namespace ScheduledObservation

open NamedRealizationConsumer.Postgres

/-- One original source and reservation history, with read-only SQL ports. -/
public structure History where
  /-- Read the protected registration authority. -/
  source : String → IO String
  /-- Read the protected reservation authority. -/
  ledger : String → IO String
  /-- Pin the original origin, mode-specific roster and native ledger. -/
  config : PostgresAdmission.Identity.Config

/-- Independently retained evaluator and worker identities, with one
authorized selection and its original rendering policy. -/
public structure Reader where
  /-- Ordinary scheduled evaluation history. -/
  evaluator : History
  /-- Managed realization history. -/
  destination : History
  /-- Protected evaluator journal identity. -/
  authority : JournalAuthority.Id
  /-- Original evaluator claimant. -/
  claimant : UInt64
  /-- Original managed worker audience. -/
  route : Hydra.Agent.NamedAuthority.Route
  /-- Exact selected name, output and placement. -/
  rule : Rule
  /-- Reconstruct the launch evidence in the original policy. -/
  render : Render

private def readOnly (read : String → IO String) : Hydra.Sql.Postgres.Transaction :=
  PostgresSql.readOnlyTx "write during scheduled observation" read
private def History.bound (h : History) : ManagedWarm.Ledger := ⟨readOnly h.source, readOnly h.ledger, h.config⟩
private def Reader.link (r : Reader) : ManagedWarm.Link := ⟨r.evaluator.bound, r.destination.bound, r.route, r.rule⟩
private def History.tx (h : History) :=
  let e := h.bound; PostgresAdmission.Identity.scopedLedger e.source e.writer e.config
private def Reader.tx (r : Reader) := r.evaluator.tx

/-- Exact installed bytes for the pair of histories, worker audience
and report selection. The evaluator address can change independently. -/
public def policyBytes (l : ManagedWarm.Link) : ByteArray := l.policy.policy

private def verify (evaluator destination : History) (route : Hydra.Agent.NamedAuthority.Route) (rule : Rule) : IO Unit := do
  let e := evaluator.bound
  let link : ManagedWarm.Link := ⟨e, destination.bound, route, rule⟩
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  link.target.binding.verify
  let table := ResourceReservedPostgres.table
  let answer ← evaluator.tx s!"SELECT CASE WHEN b.policy = {PostgresSql.sqlBytes (policyBytes link)} THEN 'matched' ELSE 'changed' END
    FROM {table}.pool p JOIN {table}.report_policy b ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding WHERE p.singleton" true
  match answer with
  | "matched" => pure ()
  | "changed" => throw (IO.userError "scheduled transfer policy differs")
  | _ => throw (IO.userError "unconfirmed scheduled transfer policy")

private def history (l : ManagedWarm.Ledger) : History := ⟨(l.source · true), (l.writer · true), l.config⟩

/-- Check the installed policy using only reads of the original histories.
No evaluator endpoint, grant or report renderer is required. -/
public def verifyTransfer (l : ManagedWarm.Link) : IO Unit :=
  verify (history l.evaluator) (history l.destination) l.route l.rule
/-- Before accepting submissions check the same installed transfer.
Both authorities must keep their bindings immutable while serving. -/
public def Reader.verifyPolicy (r : Reader) : IO Unit := verify r.evaluator r.destination r.route r.rule
/-- The destination reader has only the two guarded read callbacks. -/
public def Reader.results (r : Reader) : ManagedObservation.Reader :=
  ⟨readOnly r.destination.source, readOnly r.destination.ledger, r.destination.config⟩

/-- One read of the managed destination for the transfer's sole route.
The registration cursor, pool, fleet and count share a statement snapshot.
A closed gate can still hold a superseded or completed assignment. -/
public def Reader.heldCounts (r : Reader) : IO (Array (UInt64 × Nat)) := do
  let #[worker] := r.rule.placements | throw (IO.userError "expected one managed placement")
  let route := r.route
  unless worker.claimant == route.claimant && Agent.ReservationScope.valid route.history &&
      Agent.ReservationScope.valid route.scope do throw (IO.userError "invalid managed hold route")
  let guard ← IO.ofExcept (PostgresCursor.guardScope r.link.target.cursor)
  let table := ResourceReservedPostgres.table
  let answer ← r.destination.ledger s!"SELECT json_build_array(w.claimant::text, (
      SELECT count(*) FROM {table}.slot_grants s JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
      WHERE s.held AND g.assignment IS NOT NULL AND g.claimant = w.claimant
        AND g.request_id BETWEEN {firstRealization} AND {lastRealization}))
    FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN {table}.registration_cursor c CROSS JOIN {table}.warm_workers w
    WHERE {guard} AND c.source_bound AND {PostgresSql.warmFleetMatch table route.history route.scope (toString route.claimant)}"
  return #[← IO.ofExcept (PostgresSql.parseJsonAs (α := UInt64 × Nat) answer)]

private abbrev ObsM := ReaderT Reader IO

private def evaluationM (trigger : Scheduled.Trigger) : ObsM (Option Grant) := do
  let r ← read
  let (call, original) ← Scheduled.proposalAt r.link trigger r.authority r.claimant
  let (e, c) := (r.evaluator.bound, r.evaluator.bound.config)
  let view ← ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some call ∧ saved = some original do
    throw (IO.userError "unconfirmed historical evaluator grant")
  return some ⟨call, 0, r.authority.val⟩

/-- Recover the original grant independently of the destination. No winner
yet differs from an unavailable or inconsistent evaluator history. -/
public def evaluation (r : Reader) (trigger : Scheduled.Trigger) : IO (Option Grant) := (evaluationM trigger).run r

private def Reader.children (r : Reader) (trigger : Scheduled.Trigger) :=
  let d := r.destination.bound
  PostgresRealizationRegistration.byAttemptUsing
    (PostgresRealizationRegistration.inRange (PostgresAdmission.Identity.read d.source d.config) firstRealization lastRealization)
    trigger.run.attempt

private def Reader.checkpoint (r : Reader) (g : Grant) : IO Snapshot := do
  IO.ofExcept (parse (← r.tx (← IO.ofExcept (latestStatement r.link.policy g)) true))

private def childM (g : Grant) (snapshot : Snapshot) (item : SelectedIntent) (key : Key) : ObsM Call := do
  let r ← read
  let page ← IO.ofExcept (ManagedWarm.lastPage (← IO.ofExcept g.work) snapshot)
  unless (← IO.ofExcept (ManagedWarm.classify r.link r.render g page)) = item do
    throw (IO.userError "changed scheduled child attribution")
  let call := ManagedWarm.proposal key (← Early.validateOffer r.destination.config r.rule item)
  let _ ← ManagedObservation.progress r.results item call
  return call

private def inspectM (trigger : Scheduled.Trigger) : ObsM (Option (Grant × Option (SelectedIntent × Call))) := do
  let r ← read
  let some g ← evaluationM trigger | return none
  r.link.target.binding.verify
  let rows ← r.children trigger
  let snapshot ← r.checkpoint g
  match rows.toList with
  | [] => return some (g, none)
  | [(item, key)] => return some (g, some (item, ← childM g snapshot item key))
  | _ => throw (IO.userError "ambiguous scheduled realization")

/-- Observe the exact trigger and its committed prefix. An empty prefix
is provisional. A registered child needs its original checkpoint, complete
citation and managed enrollment before it can be shown. -/
public def inspect (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Grant × Option (SelectedIntent × Call))) := (inspectM trigger).run r

/-- Live read-only single-worker observation for gateway historical GETs.
Treats an in-flight ticketed transfer (between `accept`/`confirm` and
`finish`/enrollment) as provisional (`some (g, none)`) rather than failing
concurrent reads, while still validating committed tickets and enrollments. -/
public def observeLive (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Grant × Option (SelectedIntent × Call))) := do
  let some g ← evaluation r trigger | return none
  r.link.target.binding.verify
  let rows ← r.children trigger
  let (pending, snapshot) ← selectionStatus r.tx r.link.policy g
  let work ← IO.ofExcept g.work
  let checkFinished (snap : Snapshot) : IO (Option (Grant × Option (SelectedIntent × Call))) := do
    match rows.toList with
    | [] =>
      unless (← IO.ofExcept (ManagedWarm.resume r.link work snap)) == snap.position.next do
        throw (IO.userError "missing committed scheduled registration")
      return some (g, none)
    | [(item, key)] =>
      let page ← IO.ofExcept (ManagedWarm.lastPage work snap)
      unless (← IO.ofExcept (ManagedWarm.classify r.link r.render g page)) = item do
        throw (IO.userError "changed scheduled child attribution")
      let offer ← Early.validateOffer r.destination.config r.rule item
      let call := ManagedWarm.proposal key offer
      let orig := ManagedObservation.originalCall call
      let enrolled ← PostgresAdmission.Identity.observeEnrollment r.destination.bound.source
        r.destination.bound.writer r.destination.config .managedWarm orig
      if enrolled.isNone then
        let view ← ResourceReservedPostgres.Decision.read r.results.ledger r.destination.config.pin
          r.destination.config.pool r.destination.config.limits orig .managedWarm
        unless view.winner.isNone do
          throw (IO.userError "scheduled realization granted without enrollment")
        return some (g, none)
      let _ ← ManagedObservation.progress r.results item call
      return some (g, some (item, call))
    | _ => throw (IO.userError "ambiguous scheduled realization")
  if pending then
    match ← pendingSelection r.tx r.link.policy g with
    | some (pendingRange, citation) =>
      match rows.toList with
      | [] => return some (g, none)
      | [(item, _)] =>
        unless (← IO.ofExcept (ManagedWarm.classify r.link r.render g pendingRange.page)) = item &&
            citation = item.evidence do
          throw (IO.userError "changed pending scheduled selection")
        return some (g, none)
      | _ => throw (IO.userError "ambiguous scheduled realization")
    | none =>
      let (pending2, snapshot2) ← selectionStatus r.tx r.link.policy g
      if pending2 then
        throw (IO.userError "inconsistent pending scheduled selection")
      checkFinished snapshot2
  else if rows.isEmpty && !pending &&
      (← IO.ofExcept (ManagedWarm.resume r.link work snapshot)) != snapshot.position.next then
    -- A concurrent transfer may have inserted the child and cleared pending between reads.
    let rows2 ← r.children trigger
    let (_, snapshot2) ← selectionStatus r.tx r.link.policy g
    match rows2.toList with
    | [] =>
      unless (← IO.ofExcept (ManagedWarm.resume r.link work snapshot2)) == snapshot2.position.next do
        throw (IO.userError "missing committed scheduled registration")
      return some (g, none)
    | [(item, key)] =>
      let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot2)
      unless (← IO.ofExcept (ManagedWarm.classify r.link r.render g page)) = item do
        throw (IO.userError "changed scheduled child attribution")
      let offer ← Early.validateOffer r.destination.config r.rule item
      let call := ManagedWarm.proposal key offer
      let orig := ManagedObservation.originalCall call
      let enrolled ← PostgresAdmission.Identity.observeEnrollment r.destination.bound.source
        r.destination.bound.writer r.destination.config .managedWarm orig
      if enrolled.isNone then
        let view ← ResourceReservedPostgres.Decision.read r.results.ledger r.destination.config.pin
          r.destination.config.pool r.destination.config.limits orig .managedWarm
        unless view.winner.isNone do
          throw (IO.userError "scheduled realization granted without enrollment")
        return some (g, none)
      let _ ← ManagedObservation.progress r.results item call
      return some (g, some (item, call))
    | _ => throw (IO.userError "ambiguous scheduled realization")
  else
    checkFinished snapshot

end ScheduledObservation

namespace ScheduledConfig

open Lean
open Hydra.Sql.Postgres (ServiceTarget)

/-- Pinned invocation range assignment for a trigger source registry participating
in a shared evaluator journal or shared realization fleet. -/
public structure RangePin where
  owner : String
  ranges : Array JobsetRunRegistry.InvocationRange
  deriving FromJson, ToJson

public instance : DecidableEq RangePin := fun a b =>
  if h : a.owner = b.owner ∧
      a.ranges.map (fun r => (r.authority, r.first, r.last)) =
      b.ranges.map (fun r => (r.authority, r.first, r.last)) then
    isTrue (by
      rcases a with ⟨ao, ar⟩; rcases b with ⟨bo, br⟩
      dsimp only at h
      obtain ⟨ho, hr⟩ := h
      subst ho
      congr 1
      apply Array.ext
      · have := congrArg Array.size hr; simpa using this
      · intro i hi1 hi2
        have := congrArg (·[i]?) hr
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        cases h1 : ar[i]; cases h2 : br[i]
        rw [h1, h2] at this
        simpa using this)
  else
    isFalse (by rintro rfl; exact h ⟨rfl, rfl⟩)

public instance : BEq RangePin where
  beq a b := decide (a = b)

public def RangePin.assignment (pin : RangePin) : Except String JobsetRunRegistry.Assignment := do
  return ⟨← JobsetRunRegistry.Allocation.reserve pin.owner pin.ranges, none⟩

public structure History where
  registry : ServiceTarget
  ledger : ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  admissionPolicy : Option RegistrationAdmission.ManagedPolicy := none
  invocationRange : Option RangePin := none
  deriving FromJson, ToJson

public structure Config where
  evaluator : History
  destination : History
  wireHistory : String
  scope : String
  evaluationPlacement : EvaluationEnrollment.Placement
  rule : NamedEvaluationMaterialization.Rule
  deriving FromJson, ToJson

public def History.open (h : History) (psql : System.FilePath) (scopes : Array String)
    (mode : ResourceReservedPostgres.Mode) : IO ScheduledObservation.History := do
  let source := (h.registry.connection psql).transaction
  let ledger := (h.ledger.connection psql).transaction
  let limits := h.resourceLimits.qsort (fun a b => a.name < b.name)
  let window : ResourceReservedPostgres.HeldPage.Window := ⟨h.ledgerHistory, h.pool, limits, 0, 0, mode⟩
  let verify := do
    let page ← ResourceReservedPostgres.HeldPage.query ledger window none 1
    discard <| IO.ofExcept (ResourceReservedPostgres.HeldPage.checked window none 1 page.history page.binding page.rows)
  let allocation ← IO.ofExcept (h.invocationRange.mapM RangePin.assignment)
  let config : PostgresAdmission.Identity.Config :=
    ⟨⟨"hydra_resource_reserved", h.ledgerHistory, verify⟩, ⟨h.evaluationOrigin, h.realizationOrigin⟩,
      h.pool, h.resourceLimits, scopes, h.admissionPolicy, allocation⟩
  config.pin.verify
  return ⟨(source · true), (ledger · true), config⟩

end ScheduledConfig
end Hydra.Controller.NamedEvaluationMaterialization.Postgres
