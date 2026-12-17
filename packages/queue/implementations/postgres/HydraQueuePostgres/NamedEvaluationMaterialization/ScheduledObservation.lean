module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraCompletionPostgres.ResourceReserved
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Read one scheduled evaluator and its first managed realization. The
two protected histories can reside on different servers. No evaluator
endpoint, worker transport or admission transaction is required. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation

open Hydra.Completion Hydra.Evaluator DurableQueue Checkpoint
open RealizationHandoff (SelectedIntent)
open NamedRealizationConsumer.Postgres

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- Recover the original grant independently of the destination. No winner
yet differs from an unavailable or inconsistent evaluator history. -/
public def evaluation (r : Reader) (trigger : Scheduled.Trigger) : IO (Option Grant) := do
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

private def Reader.children (r : Reader) (trigger : Scheduled.Trigger) :=
  let d := r.destination.bound
  let read := PostgresAdmission.Identity.read d.source d.config
  PostgresRealizationRegistration.byAttemptUsing
    (PostgresRealizationRegistration.inRange read firstRealization lastRealization) trigger.run.attempt

private def Reader.checkpoint (r : Reader) (g : Grant) : IO Snapshot := do
  let sql ← IO.ofExcept (latestStatement r.link.policy g)
  IO.ofExcept (parse (← r.tx sql true))

private def child (r : Reader) (g : Grant) (snapshot : Snapshot) (item : SelectedIntent)
    (key : Key) : IO Call := do
  let work ← IO.ofExcept g.work
  let page ← IO.ofExcept (ManagedWarm.lastPage work snapshot)
  let expected ← IO.ofExcept (ManagedWarm.classify r.link r.render g page)
  unless expected = item do throw (IO.userError "changed scheduled child attribution")
  let offer ← Early.validateOffer r.destination.config r.rule item
  let call := ManagedWarm.proposal key offer
  let _ ← ManagedObservation.progress r.results item call
  return call

/-- Observe the exact trigger and its committed prefix. An empty prefix
is provisional. A registered child needs its original checkpoint, complete
citation and managed enrollment before it can be shown. -/
public def inspect (r : Reader) (trigger : Scheduled.Trigger) :
    IO (Option (Grant × Option (SelectedIntent × Call))) := do
  let some g ← evaluation r trigger | return none
  r.link.target.binding.verify
  let rows ← r.children trigger
  let snapshot ← r.checkpoint g
  match rows.toList with
  | [] => return some (g, none)
  | [(item, key)] => return some (g, some (item, ← child r g snapshot item key))
  | _ => throw (IO.userError "ambiguous scheduled realization")

/-- The exact registered proposal, winning comparison and independently
retained enrollment on the evaluator history. -/
public def Granted (r : Reader) (trigger : Scheduled.Trigger) (g : Grant) (s t : Token) : Prop :=
  let e := r.evaluator.bound
  let c := e.config
  g.authority = r.authority.val ∧ g.assignment = 0 ∧
    ∃ original u view v,
      Scheduled.proposalAt r.link trigger r.authority r.claimant s = .ok (g.call, original) u ∧
      ResourceReservedPostgres.Decision.read r.tx c.pin c.pool c.limits g.call .ordinary u = .ok view v ∧
      view.receipt = some (.recorded (.granted 0)) ∧ view.winner.map (·.row.call) = some g.call ∧
      PostgresAdmission.Identity.observeEnrollment e.source e.writer c .ordinary g.call v =
        .ok (some original) t

/-- A positive evaluation observation contains the first producer assignment. -/
public theorem granted {r trigger s g t} (ok : evaluation r trigger s = .ok (some g) t) :
    Granted r trigger g s t := by
  unfold evaluation at ok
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

/-- Ordered reads and classification underlying one displayed selection.
The last retained report determines the entire intent, including parent metadata,
and the destination confirms this exact call and selection by key. -/
public def Associated (r : Reader) (trigger : Scheduled.Trigger) (g : Grant)
    (item : SelectedIntent) (call : Call) (s t : Token) : Prop :=
  ∃ u v rows w snapshot x work page offer y view,
    Granted r trigger g s u ∧ r.link.target.binding.verify u = .ok () v ∧
    r.children trigger v = .ok rows w ∧ rows.toList = [(item, call.key)] ∧
    r.checkpoint g w = .ok snapshot x ∧ g.work = .ok work ∧
    ManagedWarm.lastPage work snapshot = .ok page ∧
    ManagedWarm.classify r.link r.render g page = .ok item ∧
    Early.validateOffer r.destination.config r.rule item x = .ok offer y ∧
    call = ManagedWarm.proposal call.key offer ∧
    ManagedObservation.Confirmed r.results item call y view t

/-- A successful inspection with a child uses one exact registered
comparison on each history and never substitutes another report. -/
public theorem inspected {r trigger s g item call t}
    (ok : inspect r trigger s = .ok (some (g, some (item, call))) t) :
    Associated r trigger g item call s t := by
  unfold inspect at ok
  obtain ⟨_ | grant, _, parent, ok⟩ := Hydra.EST.bind_ok.mp ok
  · cases ok
  dsimp only at ok
  obtain ⟨⟨⟩, _, verified, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨rows, _, registered, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, stored, ok⟩ := Hydra.EST.bind_ok.mp ok
  rcases h : rows.toList with _ | ⟨⟨i,k⟩, _ | _⟩ <;> simp only [h] at ok
  · cases ok
  case cons.cons => contradiction
  obtain ⟨_, _, childRead, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ok
  unfold child at childRead
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp childRead
  obtain ⟨work, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨page, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨_, _, decoded, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨classified, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
  split at ok
  case isFalse => contradiction
  rename_i same
  rw [same] at classified
  obtain ⟨_, _, offer, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ok
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, granted parent, verified, registered, h, stored,
    work, page, classified, offer, rfl, ManagedObservation.observed seen⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledObservation
