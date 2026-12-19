module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraCompletionPostgres.ResourceReserved
import HydraRegistryPostgres.RealizationRegistration

/-! Read one scheduled evaluator and its first managed realization. The
two protected histories can reside on different servers. No evaluator
endpoint, worker transport or admission transaction is required. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint

open RealizationHandoff (SelectedIntent)

open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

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

private def readOnly (read : String → IO String) : Hydra.Sql.Postgres.Transaction := fun sql ro => do
  unless ro do throw (IO.userError "write during scheduled observation")
  read sql

private def History.bound (h : History) : ManagedWarm.Ledger :=
  ⟨readOnly h.source, readOnly h.ledger, h.config⟩

private def Reader.link (r : Reader) : ManagedWarm.Link :=
  ⟨r.evaluator.bound, r.destination.bound, r.route, r.rule⟩

private def History.tx (h : History) :=
  let e := h.bound
  PostgresAdmission.Identity.ledger e.writer (PostgresAdmission.Identity.scope e.source e.writer e.config)

private def Reader.tx (r : Reader) := r.evaluator.tx

/-- Exact installed bytes for the pair of histories, worker audience
and report selection. The evaluator address can change independently. -/
public def policyBytes (l : ManagedWarm.Link) : ByteArray := l.policy.policy

private def verify (evaluator destination : History) (route : Hydra.Agent.NamedAuthority.Route)
    (rule : Rule) : IO Unit := do
  let e := evaluator.bound
  let link : ManagedWarm.Link := ⟨e, destination.bound, route, rule⟩
  (PostgresAdmission.Identity.scope e.source e.writer e.config).binding.verify
  link.target.binding.verify
  let table := ResourceReservedPostgres.table
  let expected := Hydra.Sql.encodeBlob (policyBytes link)
  let answer ← evaluator.tx s!"SELECT CASE WHEN b.policy = decode('{expected}', 'hex')
      THEN 'matched' ELSE 'changed' END
    FROM {table}.pool p JOIN {table}.report_policy b
      ON b.singleton AND b.lineage = p.lineage AND b.binding = p.binding
    WHERE p.singleton" true
  match answer with
  | "matched" => pure ()
  | "changed" => throw (IO.userError "scheduled transfer policy differs")
  | _ => throw (IO.userError "unconfirmed scheduled transfer policy")

private def history (l : ManagedWarm.Ledger) : History :=
  ⟨(l.source · true), (l.writer · true), l.config⟩

/-- Check the installed policy using only reads of the original histories.
No evaluator endpoint, grant or report renderer is required. -/
public def verifyTransfer (l : ManagedWarm.Link) : IO Unit :=
  verify (history l.evaluator) (history l.destination) l.route l.rule

/-- Before accepting submissions check the same installed transfer.
Both authorities must keep their bindings immutable while serving. -/
public def Reader.verifyPolicy (r : Reader) : IO Unit :=
  verify r.evaluator r.destination r.route r.rule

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
      Agent.ReservationScope.valid route.scope do
    throw (IO.userError "invalid managed hold route")
  let guard ← IO.ofExcept (PostgresCursor.guardScope r.link.target.cursor)
  let table := ResourceReservedPostgres.table
  let answer ← r.destination.ledger s!"
    SELECT json_build_array(w.claimant::text, (
      SELECT count(*) FROM {table}.slot_grants s
      JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
      WHERE s.held AND g.assignment IS NOT NULL AND g.claimant = w.claimant
        AND g.request_id BETWEEN {firstRealization} AND {lastRealization}))
    FROM {table}.pool p
    JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN {table}.registration_cursor c CROSS JOIN {table}.warm_workers w
    WHERE {guard} AND c.source_bound
      AND f.wire_history = decode('{route.history}', 'hex') AND f.scope = decode('{route.scope}', 'hex')
      AND f.claimants = ARRAY[{route.claimant}]::numeric[]
      AND f.claimants = ARRAY(SELECT claimant FROM {table}.warm_workers ORDER BY claimant)"
  let row ← IO.ofExcept (Lean.Json.parse answer >>= Lean.fromJson? (α := UInt64 × Nat))
  return #[row]

private abbrev ObsM := ReaderT Reader IO

private def evaluationM (trigger : Scheduled.Trigger) : ObsM (Option Grant) := do
  let r ← read
  let (call, original) ← Scheduled.proposalAt r.link trigger r.authority r.claimant
  let e := r.evaluator.bound
  let c := e.config
  let view ← ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits call
  if view.winner.isNone then return none
  let saved ← PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary call
  unless view.receipt = some (.recorded (.granted 0)) ∧
      view.winner.map (·.row.call) = some call ∧ saved = some original do
    throw (IO.userError "unconfirmed historical evaluator grant")
  return some ⟨call, 0, r.authority.val⟩

/-- Recover the original grant independently of the destination. No winner
yet differs from an unavailable or inconsistent evaluator history. -/
public def evaluation (r : Reader) (trigger : Scheduled.Trigger) : IO (Option Grant) :=
  (evaluationM trigger).run r

private def Reader.children (r : Reader) (trigger : Scheduled.Trigger) :=
  let d := r.destination.bound
  let read := PostgresAdmission.Identity.read d.source d.config
  PostgresRealizationRegistration.byAttemptUsing
    (PostgresRealizationRegistration.inRange read firstRealization lastRealization) trigger.run.attempt

private def Reader.checkpoint (r : Reader) (g : Grant) : IO Snapshot := do
  let sql ← IO.ofExcept (latestStatement r.link.policy g)
  IO.ofExcept (parse (← r.tx sql true))

private def childM (g : Grant) (snapshot : Snapshot) (item : SelectedIntent)
    (key : Key) : ObsM Call := do
  let r ← read
  let work ← IO.ofExcept g.work
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let expected ← IO.ofExcept (ManagedWarm.classify r.link r.render g page)
  unless expected = item do throw (IO.userError "changed scheduled child attribution")
  let offer ← Early.validateOffer r.destination.config r.rule item
  let call := ManagedWarm.proposal key offer
  let _ ← ManagedObservation.progress r.results item call
  return call

private def inspectM (trigger : Scheduled.Trigger) :
    ObsM (Option (Grant × Option (SelectedIntent × Call))) := do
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
    IO (Option (Grant × Option (SelectedIntent × Call))) :=
  (inspectM trigger).run r

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation
