module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import HydraCompletionPostgres.ResourceReserved
import HydraEvaluation.IetsJournal.Reader

/-! Reserve a successor when a lost producer retained only reports unrelated
to the managed selection. Keep the old allocation and journal coordinates.
A replacement must begin at its own zero. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Checkpoint

open ManagedWarm (Transfer)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Operator-authorized change of journal. The caller exclusively allocates
the new attempt, grant operation and producer token across all writers. -/
public structure Intent where
  /-- Exact trigger with the submitted request and placement. -/
  trigger : Scheduled.Trigger
  /-- Original journal retained in the trigger. -/
  original : JournalAuthority.Id
  /-- Exclusive frontier of the expected open prefix. -/
  frontier : Nat
  /-- Higher attempt within the same invocation. -/
  attempt : UInt64
  /-- Fresh comparison operation in the original generation. -/
  operation : UInt64
  /-- Fresh producer token in the replacement journal. -/
  token : ByteArray

/-- A historical assignment-one comparison and its predecessor evidence.
Before Start, check current dispatch again on the pinned reservation ledger. -/
public structure Receipt where
  /-- Assignment-zero grant. -/
  original : Grant
  /-- Unselected reports attributed only to the original attempt. -/
  retained : Page
  /-- Conditional grant for the new protected journal. -/
  successor : GrantCall

-- For a group the verified destination reads through the managed writer
-- and repeats the fleet guard on every inventory transaction.

private def verified (l : Transfer grouped) : IO (Transfer grouped) :=
  match grouped, l with
  | false, link => do
    link.verify
    ScheduledObservation.verifyTransfer link
    return link
  | true, link => verifiedGroup link

/-- Install on the protected evaluator ledger before allowing explicit
replacement. No historical reservation is upgraded by this migration. -/
public def install (l : Transfer grouped) : IO Unit := do
  discard <| verified l
  let reply ← l.tx "
    CREATE TABLE hydra_resource_reserved.report_successors (
      request_id numeric(20,0), generation numeric(20,0), predecessor numeric(20,0) NOT NULL,
      successor numeric(20,0) NOT NULL, evidence bytea NOT NULL,
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation, predecessor)
        REFERENCES hydra_resource_reserved.report_cursor (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, successor)
        REFERENCES hydra_resource_reserved.recoverable_grants (request_id, generation, operation));
    CREATE FUNCTION hydra_resource_reserved.retain_successor() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable successor receipt'; END $keep$;
    CREATE TRIGGER retain_successor BEFORE UPDATE OR DELETE OR TRUNCATE
      ON hydra_resource_reserved.report_successors FOR EACH STATEMENT
      EXECUTE FUNCTION hydra_resource_reserved.retain_successor();
    SELECT 'installed'" false
  unless reply == "installed" do throw (IO.userError "unconfirmed successor installation")

private def candidate (i : Intent) (g : Grant) (target : JournalAuthority.Id) :
    Except String (Descriptor × GrantCall) := do
  let prior ← g.work
  let next ← Descriptor.create ⟨prior.attempt.invocation, i.attempt⟩ target.val
    prior.profile prior.profileBinding.toUTF8 i.token true
  unless prior.authority != target.val &&
      NamedEvaluationConsumer.validReplacement prior next g.call.operation i.operation target.val do
    throw "expected a fresh protected successor at a distinct authority"
  let binding ← ResourceReservation.Binding.decode g.call.request.descriptor
  let descriptor ← ResourceReservation.Binding.encode {binding with work := next.encode}
  return (next, ⟨g.call.key, i.operation, ⟨g.call.request.claimant, some 0, descriptor⟩⟩)

/-- Exact provisioned checkpoint scope of this managed pair. -/
public def checkpoint (l : Transfer grouped) : Scope := l.policy

-- A repair can follow a committed child registration. Only new reservations
-- and visits require the additional empty parent inventory below.

private def frozenPage (l : Transfer grouped) (i : Intent) (g : Grant) : IO Page := do
  unless 0 < i.frontier && i.frontier ≤ 256 do throw (IO.userError "expected one nonempty prefix page")
  let work ← IO.ofExcept g.work
  let sql ← IO.ofExcept (statement (checkpoint l) g 0 i.frontier)
  let saved ← IO.ofExcept (parse (← l.tx sql true))
  unless saved.position = ⟨i.frontier, none⟩ && saved.rows.length == i.frontier do
    throw (IO.userError "changed or sealed predecessor prefix")
  let rows ← saved.rows.mapM fun (ordinal, bytes) => do
    let report ← IO.ofExcept (IetsJournal.decodeReport bytes)
    return (⟨ordinal, report⟩ : Journal.ReportAt _)
  let r : Range := ⟨⟨0, none⟩, ⟨work.attempt, work.source, 0, rows.toArray, none⟩⟩
  unless r.valid work ∧ r.rows = saved.rows ∧ r.page.reports.size = i.frontier ∧
      ∀ row ∈ r.page.reports, row.report.1.name ≠ l.rule.name do
    throw (IO.userError "expected unrelated predecessor reports")
  return r.page

private def retainedPage (l bound : Transfer grouped) (i : Intent) (g : Grant) : IO Page := do
  let page ← frozenPage l i g
  let work ← IO.ofExcept g.work
  unless (← ManagedWarm.inventory bound work).isEmpty do throw (IO.userError "existing predecessor child")
  return page

private def evidence (l : Transfer grouped) (i : Intent) (r : Receipt) :=
  let t := i.trigger
  let launch := (t.scope, Sql.encodeBlob t.token, Sql.encodeBlob t.run.request, Sql.encodeBlob t.run.binding)
  let grants := (r.original.call.request.descriptor, r.successor.request.descriptor)
  let rows := r.retained.reports.map fun row => (row.ordinal, row.report.2)
  blob (Lean.toJson ("report-successor-v1", Sql.encodeBlob l.policy.policy, launch, grants, rows)).compress.toUTF8

private def parent (r : Receipt) :=
  s!"request_id = {r.original.call.key.request} AND generation = {r.original.call.key.generation}"

private def recorded (l : Transfer grouped) (i : Intent) (r : Receipt) : IO Bool := do
  let answer ← l.tx s!"SELECT EXISTS (SELECT FROM hydra_resource_reserved.report_successors
    WHERE {parent r} AND predecessor = {r.original.call.operation}
      AND successor = {r.successor.operation} AND evidence = {evidence l i r})" true
  match answer with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "missing successor comparison")

-- A separate read-committed statement after each lock sees any acceptance,
-- checkpoint or settlement that won while we waited. No pending selection
-- can finish between the final comparison and publication of the new winner.

private def guarded (l : Transfer grouped) (i : Intent) (r : Receipt) (guard : String)
    (inventory : ResourceReservedPostgres.TurnoverGuard) : Tx := fun sql ro => do
  let g := r.original
  let address := parent r
  let held := s!"{address} AND operation = {g.call.operation} AND held"
  let rows := r.retained.reports.toList.map fun row => blob row.report.2.toUTF8
  let successor := r.successor.operation
  l.tx s!"{ResourceReservedPostgres.lock}
    {inventory.lock}
    DO $request$ BEGIN
      PERFORM FROM hydra_resource_reserved.recoverable_requests WHERE {address}
        AND state = 'pending' AND winning_operation = {g.call.operation} FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'inactive predecessor'; END IF;
    END $request$;
    DO $cursor$ BEGIN
      PERFORM FROM hydra_resource_reserved.report_cursor WHERE {address}
        AND operation = {g.call.operation} FOR UPDATE;
    END $cursor$;
    DO $eligible$ BEGIN
      IF NOT ({guard}) OR ({inventory.condition}) IS NOT TRUE
        OR NOT EXISTS (SELECT FROM hydra_resource_reserved.slot_grants WHERE {held})
        OR EXISTS (SELECT FROM hydra_resource_reserved.recoverable_grants
                   WHERE {address} AND operation = {successor})
        OR NOT EXISTS (SELECT FROM hydra_resource_reserved.report_cursor WHERE {address}
          AND operation = {g.call.operation} AND frontier = {i.frontier}
          AND total IS NULL AND outcome IS NULL AND pending IS NULL)
        OR ARRAY(SELECT report FROM hydra_resource_reserved.report_rows WHERE {address}
          AND operation = {g.call.operation} ORDER BY ordinal) <> ARRAY[{String.intercalate "," rows}]::bytea[]
      THEN RAISE EXCEPTION 'ineligible predecessor or occupied operation'; END IF;
    END $eligible$;
    {sql};
    DO $receipt$ BEGIN
      INSERT INTO hydra_resource_reserved.report_successors
        SELECT {key g}, {successor}, {evidence l i r}
        WHERE EXISTS (SELECT FROM hydra_resource_reserved.recoverable_grants WHERE {address}
          AND operation = {successor} AND assignment = 1)
        AND EXISTS (SELECT FROM hydra_resource_reserved.slot_grants WHERE {address}
          AND operation = {successor} AND held);
      IF NOT FOUND THEN RAISE EXCEPTION 'successor reservation refused'; END IF;
    END $receipt$" ro

open NamedEvaluationConsumer.Postgres.Retry in
private def ensure (l bound : Transfer grouped) (i : Intent) (r : Receipt) (work : Descriptor)
    {id : JournalAuthority.Id} (route : Protected ε id) : IO Unit := do
  if ← recorded l i r then return
  unless (← ManagedWarm.inventory bound work).isEmpty do throw (IO.userError "existing successor child")
  let .unknown ← route.reader.reader.readPage work.attempt 0 1
    | throw (IO.userError "successor attempt already used")
  let guard ← IO.ofExcept (exact l.policy r.original)
  let call := r.successor
  let snapshot ← l.tx inventory true
  let rows := if snapshot.isEmpty then [] else snapshot.splitOn "\n"
  if ← rows.anyM (collides call work) then throw (IO.userError "successor identity already allocated")
  let c := l.evaluator.config
  let limits ← ResourceReservedPostgres.ordered c.pool c.limits
  let .grant (.recorded (.granted 1)) ← ResourceReservedPostgres.grant
      (guarded l i r guard (unchanged snapshot)) limits call.key call.operation call.request
    | throw (IO.userError "unconfirmed successor reservation")

/-- Reserve or recover the first successor without contacting the lost
producer. The protected destination checks freshness on first use. Exact
retry recovers historical evidence even after dispatch has changed. -/
public def reserve (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) : IO Receipt := do
  let bound ← verified l
  let g ← Reconcile.originalGrant l i.trigger i.original route.claimant
  let (work, call) ← IO.ofExcept (candidate i g id)
  let r := Receipt.mk g (← retainedPage l bound i g) call
  ensure l bound i r work route
  unless ← recorded l i r do throw (IO.userError "missing successor receipt")
  let c := l.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call
  unless view.receipt = some (.recorded (.granted 1)) do
    throw (IO.userError "missing successor grant")
  return r

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
