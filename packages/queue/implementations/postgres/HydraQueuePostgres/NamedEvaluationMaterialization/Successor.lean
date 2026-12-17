module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import all HydraCompletionPostgres.ResourceReserved
import HydraEvaluation.IetsJournal.Reader
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Reserve a successor when a lost producer retained only reports unrelated
to the managed selection. Keep the old allocation and journal coordinates.
A replacement must begin at its own zero. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Checkpoint
open ManagedWarm (Transfer)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- Registration, original-grant and reservation checks in order, ending
with the comparison read on the protected named ledger. -/
public def Qualified (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (r : Receipt) (s t : Token) : Prop :=
    let c := l.evaluator.config
    ∃ bound b d e f h work view winner,
      verified l s = .ok bound b ∧
      Reconcile.originalGrant l i.trigger i.original route.claimant b = .ok r.original d ∧
      candidate i r.original id = .ok (work, r.successor) ∧
      retainedPage l bound i r.original d = .ok r.retained e ∧
      ensure l bound i r work route e = .ok () f ∧ recorded l i r f = .ok true h ∧
      ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits r.successor .ordinary h = .ok view t ∧
      view.receipt = some (.recorded (.granted 1)) ∧ view.winner = some winner ∧
      ((winner.row.call = r.successor ∧ winner.row.assignment = 1) ∨
       (winner.row.call.operation ≠ r.successor.operation ∧ 1 < winner.row.assignment))

/-- A returned receipt is tied to the original trigger, the checked
replacement proposal and the retained range. After inspecting the transfer
record, the named comparison is either still the winner or strictly older.
The SQL writer must enforce the guards and preserve both histories. -/
public theorem reserved {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    Qualified l i route r s t := by
  unfold reserve at ok
  obtain ⟨bound, _, policy, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, original, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨⟨_, _⟩, _, proposed, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨proposal, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp proposed
  obtain ⟨_, _, retained, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨_, _, ensured, ok⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨seen, _, receipt, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases seen
  · contradiction
  obtain ⟨_, _, read, ok⟩ := Hydra.EST.bind_ok.mp ok
  split at ok
  case isFalse => contradiction
  rename_i granted
  cases ok
  obtain ⟨_, winner, _, state⟩ := ResourceReservedPostgres.Decision.granted
    (ResourceReservedPostgres.Decision.read_consistent read) granted
  refine ⟨_, _, _, _, _, _, _, _, _, policy, original, proposal, retained,
    ensured, receipt, read, granted, winner, ?_⟩
  exact state.imp (fun h => ⟨h.1, h.2.1.symm⟩) (fun h => ⟨h.1, h.2.1⟩)

/-- The conditional request moves to a distinct protected journal without
changing the generation, registered claimant, inputs or resource demand.
This check is local. Global freshness still requires exclusive allocation. -/
public theorem replacement {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    ∃ old next binding, r.original.work = .ok old ∧
      ResourceReservation.Binding.decode r.original.call.request.descriptor = .ok binding ∧
      old.authority ≠ id.val ∧ NamedEvaluationConsumer.validReplacement old next
        r.original.call.operation i.operation id.val ∧
      next.attempt = ⟨old.attempt.invocation, i.attempt⟩ ∧ next.operation = i.token ∧
      r.successor.key = r.original.call.key ∧ r.successor.operation = i.operation ∧
      r.successor.request.claimant = route.claimant ∧ r.successor.request.expected = some 0 ∧
      ResourceReservation.Binding.encode {binding with work := next.encode} =
        .ok r.successor.request.descriptor := by
  obtain ⟨_, _, _, _, _, _, next, _, _, _, first, proposed, _⟩ := reserved ok
  obtain ⟨_, _, _, _, _, _, _, checked, _⟩ := Reconcile.original_granted first
  have claimant := (Scheduled.proposedAt checked).1.1
  unfold candidate at proposed
  cases h : r.original.work with
  | error => rw [h] at proposed; cases proposed
  | ok old =>
    rw [h] at proposed
    dsimp only [Bind.bind, Except.bind] at proposed
    split at proposed
    case h_1 => contradiction
    rename_i actual created
    split at proposed
    case isFalse => contradiction
    rename_i valid
    simp only [Bool.and_eq_true, bne_iff_ne] at valid
    split at proposed
    case h_1 => contradiction
    rename_i b decoded
    split at proposed
    case h_1 => contradiction
    rename_i encoded formed
    have facts := Descriptor.created created
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at proposed
    rw [← proposed.2]
    exact ⟨old, actual, b, rfl, decoded, valid.1, valid.2, facts.1, facts.2.2.2.2.1, rfl,
      rfl, claimant, rfl, formed⟩

/-- Every retained ordinal is from the original open range. The range
contains neither the selected name nor a gap, and preserves raw lines. -/
public theorem retained {l : Transfer grouped} {i : Intent} {id : JournalAuthority.Id}
    {route : Protected ε id} {r : Receipt} {s t : Token}
    (ok : reserve l i route s = .ok r t) :
    let e := l.evaluator
    ∃ old sql answer saved a b, r.original.work = .ok old ∧
      statement (checkpoint l) r.original 0 i.frontier = .ok sql ∧
      Early.ledger e.source e.writer e.config sql true a = .ok answer b ∧
      parse answer = .ok saved ∧
      r.retained.attempt = old.attempt ∧ r.retained.source = old.source ∧
      r.retained.start = 0 ∧ r.retained.terminal = none ∧
      r.retained.reports.size = i.frontier ∧
      r.retained.reports.toList.map (·.ordinal) = List.range' 0 i.frontier ∧
      (∀ row ∈ r.retained.reports, row.report.1.name ≠ l.rule.name) ∧
      (⟨⟨0, none⟩, r.retained⟩ : Range).rows = saved.rows := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, found, _⟩ := reserved ok
  unfold retainedPage at found
  obtain ⟨_, _, found, gate⟩ := Hydra.EST.bind_ok.mp found
  obtain ⟨_, _, _, gate⟩ := Hydra.EST.bind_ok.mp gate
  obtain ⟨_, _, _, gate⟩ := Hydra.EST.bind_ok.mp gate
  split at gate
  case isFalse => contradiction
  cases gate
  unfold frozenPage at found
  split at found
  case isFalse => contradiction
  obtain ⟨old, _, parsed, found⟩ := Hydra.EST.bind_ok.mp found
  obtain ⟨original, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp parsed
  obtain ⟨sql, _, query, found⟩ := Hydra.EST.bind_ok.mp found
  obtain ⟨formed, _⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp query
  obtain ⟨answer, _, read, found⟩ := Hydra.EST.bind_ok.mp found
  obtain ⟨saved, _, checked, found⟩ := Hydra.EST.bind_ok.mp found
  obtain ⟨snapshot, _⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp checked
  split at found
  case isFalse => contradiction
  obtain ⟨rows, _, _, found⟩ := Hydra.EST.bind_ok.mp found
  split at found
  case isFalse => contradiction
  rename_i valid
  change @EST.Out.ok IO.Error IO.RealWorld Page (⟨old.attempt, old.source, 0, rows.toArray, none⟩ : Page) _ =
    EST.Out.ok r.retained _ at found
  injection found with same
  rw [← same]
  obtain ⟨range, raw, count, unrelated⟩ := valid
  refine ⟨old, sql, answer, saved, _, _, original, formed, read, snapshot, rfl, rfl, rfl, rfl, count, ?_, unrelated, raw⟩
  simp only [Range.valid, Bool.and_eq_true, decide_eq_true_eq] at range
  rw [← count]
  exact range.1.2.2.2.1

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
