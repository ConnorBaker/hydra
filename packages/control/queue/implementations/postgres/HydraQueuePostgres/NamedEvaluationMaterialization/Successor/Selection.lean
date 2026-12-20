module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueue.NamedEvaluationMaterialization.Successor.Selection
public import HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization
import HydraCompletionPostgres.ResourceReserved
import HydraEvaluation.IetsJournal.Reader

/-! An immutable selection on assignment one. The evaluator writer accepts
one report before the separate realization registration. Repair needs the
original trigger and transfer but neither a live evaluator nor a new grant. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint

open RealizationHandoff (SelectedIntent)

open ManagedWarm (Link GroupLink Transfer)

open Lean (toJson fromJson? Json)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Provision explicitly on an evaluator ledger already supporting transfers.
The second immutable record distinguishes completed delivery from repair. -/
public def install (l : Transfer grouped) : IO Unit := do
  let _ ← verified l
  let reply ← l.tx "
    CREATE TABLE hydra_resource_reserved.successor_selection (
      request_id numeric(20,0), generation numeric(20,0), ticket bytea NOT NULL,
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation)
        REFERENCES hydra_resource_reserved.report_successors (request_id, generation));
    CREATE TABLE hydra_resource_reserved.successor_delivery (
      request_id numeric(20,0), generation numeric(20,0), child numeric(20,0) NOT NULL,
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation)
        REFERENCES hydra_resource_reserved.successor_selection (request_id, generation));
    CREATE TRIGGER retain_selection BEFORE UPDATE OR DELETE OR TRUNCATE
      ON hydra_resource_reserved.successor_selection FOR EACH STATEMENT
      EXECUTE FUNCTION hydra_resource_reserved.retain_successor();
    CREATE TRIGGER retain_delivery BEFORE UPDATE OR DELETE OR TRUNCATE
      ON hydra_resource_reserved.successor_delivery FOR EACH STATEMENT
      EXECUTE FUNCTION hydra_resource_reserved.retain_successor();
    SELECT 'installed'" false
  unless reply == "installed" do throw (IO.userError "unconfirmed successor selection installation")

private structure SavedPage where
  start : Nat
  rows : Array (Nat × String)
  marker : Option (Nat × String)
  deriving Lean.ToJson, Lean.FromJson

private def save (p : Page) : SavedPage :=
  ⟨p.start, p.reports.map fun row => (row.ordinal, row.report.2),
    p.terminal.map fun m => (m.reportCount, Sql.encodeBlob (IetsJournal.encodeTerminal m.outcome))⟩

private def SavedPage.restore (p : SavedPage) (work : Descriptor) : Except String Page := do
  let rows ← p.rows.mapM fun (ordinal, raw) => do
    return Journal.ReportAt.mk ordinal (← IetsJournal.decodeReport raw.toUTF8)
  let marker ← p.marker.mapM fun (count, encoded) => do
    let some bytes := Sql.decodeBlob encoded | throw "invalid successor marker"
    return Journal.Terminal.mk count (← IetsJournal.decodeTerminal bytes)
  return ⟨work.attempt, work.source, p.start, rows, marker⟩

-- Both producer descriptors include the attempt and source. Re-encode the
-- complete ticket on readback rather than trusting any decoded attribution.

private structure Ticket where
  version : String
  parent : UInt64 × UInt64
  trigger : String × String × String × String
  policy : String
  original : UInt64 × String
  successor : UInt64 × String
  retained : SavedPage
  compared : SavedPage
  suffix : SavedPage
  citation : String
  deriving Lean.ToJson, Lean.FromJson

/-- Canonical ticket bytes for the two journal observations and selected continuation. -/
public def encode (l : Transfer grouped) (i : Intent) (r : Receipt) (compared suffix : Page)
    (item : SelectedIntent) : ByteArray :=
  let t := i.trigger
  let prior := r.original.call
  let launch := (t.scope, Sql.encodeBlob t.token, Sql.encodeBlob t.run.request, Sql.encodeBlob t.run.binding)
  let ticket : Ticket := ⟨"successor-selection-v1", (prior.key.request, prior.key.generation),
    launch, Sql.encodeBlob l.policy.policy, (prior.operation, prior.request.descriptor),
    (r.successor.operation, r.successor.request.descriptor), save r.retained,
    save compared, save suffix, Sql.encodeBlob item.evidence⟩
  (toJson ticket).compress.toUTF8

/-- Reconstruct the selection using the configured policy and Iets decoder. -/
public def propose (l : Transfer grouped) (render : Render) (r : Receipt) (compared suffix : Page) :=
  SuccessorSelection.propose IetsJournal.decodeReport render l.policy.policy l.rule
    r.original r.successor r.retained compared suffix

-- The assignment-zero cursor cannot extend past this frozen open prefix.
-- Match every ordinal, original raw line and indexed name independently.

/-- SQL predicate for the original transfer, both grants, policy and frozen checkpoint. -/
public def bound (l : Transfer grouped) (i : Intent) (r : Receipt) : Except String String := do
  let g := r.original
  let next := r.successor
  let guard ← exact l.policy g
  let rows := r.retained.reports.toList.map fun row =>
    s!"({row.ordinal}, {blob row.report.2.toUTF8}, {blob (toJson row.report.1.name).compress.toUTF8})"
  unless 0 < i.frontier && i.frontier ≤ 256 && i.frontier == rows.length do
    throw "invalid successor prefix length"
  return s!"({guard}) AND EXISTS (SELECT FROM hydra_resource_reserved.report_successors
      WHERE {parent r} AND predecessor = {g.call.operation} AND successor = {next.operation}
        AND evidence = {evidence l i r})
    AND EXISTS (SELECT FROM hydra_resource_reserved.recoverable_grants
      WHERE {parent r} AND operation = {next.operation} AND assignment = 1 AND expected = '0'
        AND claimant = {next.request.claimant} AND descriptor = {blob next.request.descriptor.toUTF8})
    AND EXISTS (SELECT FROM hydra_resource_reserved.report_cursor
      WHERE {parent r} AND operation = {g.call.operation} AND frontier = {i.frontier}
        AND total IS NULL AND outcome IS NULL AND pending IS NULL)
    AND (SELECT count(*) FROM hydra_resource_reserved.report_rows
      WHERE {parent r} AND operation = {g.call.operation}) = {i.frontier}
    AND NOT EXISTS (VALUES {String.intercalate "," rows} EXCEPT
      SELECT ordinal, report, name FROM hydra_resource_reserved.report_rows
      WHERE {parent r} AND operation = {g.call.operation})"

-- Lock in the same order as turnover. Use separate READ COMMITTED statements
-- so the final comparison sees a competing acceptance or settlement.

private def commit (l : Transfer grouped) (i : Intent) (r : Receipt) (bytes : ByteArray) : IO Unit := do
  let guard ← IO.ofExcept (bound l i r)
  let c := l.evaluator.config
  let limits ← ResourceReservedPostgres.ordered c.pool c.limits
  let demand ← IO.ofExcept (ResourceReservedPostgres.charges limits r.successor.request.descriptor)
  let answer ← l.tx s!"{ResourceReservedPostgres.lock}
    DO $request$ BEGIN
      PERFORM FROM hydra_resource_reserved.recoverable_requests WHERE {parent r} FOR UPDATE;
    END $request$;
    DO $cursor$ BEGIN
      PERFORM FROM hydra_resource_reserved.report_cursor WHERE {parent r}
        AND operation = {r.original.call.operation} FOR UPDATE;
    END $cursor$;
    INSERT INTO hydra_resource_reserved.successor_selection
      SELECT {r.original.call.key.request}, {r.original.call.key.generation}, {blob bytes}
      WHERE {guard}
        AND EXISTS (SELECT FROM hydra_resource_reserved.recoverable_requests WHERE {parent r}
          AND state = 'pending' AND winning_operation = {r.successor.operation})
        AND EXISTS (SELECT FROM hydra_resource_reserved.slot_grants WHERE {parent r}
          AND operation = {r.successor.operation} AND held AND charges = {demand})
      ON CONFLICT DO NOTHING;
    SELECT 'accepted' FROM hydra_resource_reserved.successor_selection WHERE {parent r}
      AND ticket = {blob bytes} AND {guard}" false
  unless answer == "accepted" do throw (IO.userError "stale or conflicting successor selection")

private def acceptUsing (l : Transfer grouped) (validate : SelectedIntent → IO α)
    (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) : IO Bool := do
  let v ← visit l i route row
  if let .rejected _ := v then throw (IO.userError "invalid successor prefix")
  if let .skipped := v then
    if grouped then throw (IO.userError "stale grouped successor dispatch") else return false
  let .matched m := v | return false
  let compared := m.confirmed.page
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
      m.work.attempt m.work.source i.frontier compared.terminal 1
    | throw (IO.userError "invalid successor continuation")
  if page.reports.isEmpty && page.terminal.isNone then return false
  let item ← IO.ofExcept (propose l render m.receipt compared page)
  let _ ← validate item.registered
  unless (← ManagedWarm.inventory l m.work).isEmpty do throw (IO.userError "existing successor child")
  commit l i m.receipt (encode l i m.receipt compared page item.registered)
  return true

/-- Poll one successor row after the checked prefix. A short, open journal
defers. Acceptance alone never issues a child registration or releases a hold. -/
public def accept (l : Link) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) : IO Bool :=
  acceptUsing l (Early.validateOffer l.destination.config l.rule) render i route row

/-- Require the complete installed group at acceptance. Inventory reads
use the verified destination writer, including its fleet guard. -/
public def acceptGroup (l : GroupLink) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) : IO Bool := do
  let link ← verifiedGroup l
  acceptUsing link (ManagedWarm.validateGroup link) render i route ⟨row.call, row.assignment⟩

/-- Accepted ticket reconstructed under the supplied trigger and policy. -/
public structure Decoded where
  /-- Original trigger and requested replacement. -/
  intent : Intent
  /-- Protected authority of the replacement journal. -/
  target : JournalAuthority.Id
  /-- Original grant, retained rows and replacement call. -/
  receipt : Receipt
  /-- First reports from the successor. -/
  compared : Page
  /-- Selected continuation on that producer. -/
  suffix : Page
  /-- Original logical registration with successor attribution. -/
  selection : SuccessorSelection.Proposal

/-- Decode without a producer call. Supply the authoritative original grant
and trigger and separately verify the transfer and checkpoint with `bound`. -/
public def decode (l : Transfer grouped) (render : Render) (trigger : Scheduled.Trigger) (g : Grant)
    (bytes : ByteArray) : Except String Decoded := do
  let some text := String.fromUTF8? bytes | throw "invalid successor selection"
  let ticket : Ticket ← fromJson? (← Json.parse text)
  let original ← JournalAuthority.parse g.authority
  let old ← g.work
  let next ← NamedCapacity.interpret ticket.successor.2
  let target ← JournalAuthority.parse next.authority
  let i : Intent := ⟨trigger, original, ticket.retained.rows.size,
    next.attempt.number, ticket.successor.1, next.operation⟩
  let (work, call) ← candidate i g target
  let r : Receipt := ⟨g, ← ticket.retained.restore old, call⟩
  let compared ← ticket.compared.restore work
  let suffix ← ticket.suffix.restore work
  let item ← propose l render r compared suffix
  unless bytes = encode l i r compared suffix item.registered ∧
      trigger.run.attempt = item.registered.origin.attempt do throw "changed successor ticket"
  return ⟨i, target, r, compared, suffix, item⟩

/-- Read and optionally record delivery of the accepted successor ticket. -/
public def deliveredUsing (tx : Sql.Postgres.Transaction) (l : Transfer grouped) (i : Intent)
    (r : Receipt) (bytes : ByteArray) (finish : Option UInt64) : IO (Option UInt64) := do
  let guard ← IO.ofExcept (bound l i r)
  let matchesTicket := s!"{parent r} AND ticket = {blob bytes} AND {guard}"
  let record := match finish with
    | none => ""
    | some child => s!"INSERT INTO hydra_resource_reserved.successor_delivery
        SELECT request_id, generation, {child} FROM hydra_resource_reserved.successor_selection
          WHERE {matchesTicket} ON CONFLICT DO NOTHING;"
  let reply ← tx s!"{record}
    SELECT coalesce((SELECT child::text FROM hydra_resource_reserved.successor_delivery
      WHERE {parent r}), 'pending') FROM hydra_resource_reserved.successor_selection
      WHERE {matchesTicket}" finish.isNone
  if reply == "pending" then return none
  let some child := reply.toNat? | throw (IO.userError "missing or changed successor ticket")
  unless toString child.toUInt64 == reply do throw (IO.userError "invalid delivered key")
  return some child.toUInt64

private def delivered (l : Transfer grouped) (i : Intent) (r : Receipt) (bytes : ByteArray)
    (finish : Option UInt64) : IO (Option UInt64) :=
  deliveredUsing l.tx l i r bytes finish

private def inventory (l : Transfer grouped) (d : Decoded) : IO (Option Key) := do
  let old ← IO.ofExcept d.receipt.original.work
  let next ← IO.ofExcept (NamedCapacity.interpret d.receipt.successor.request.descriptor)
  unless (← ManagedWarm.inventory l next).isEmpty do throw (IO.userError "crossed successor registration")
  match (← ManagedWarm.inventory l old).toList with
  | [] => return none
  | [(saved, key)] =>
    unless saved = d.selection.registered ∧ firstRealization ≤ key.request ∧
        key.request ≤ lastRealization ∧ key.generation = 0 do
      throw (IO.userError "conflicting logical child")
    return some key
  | _ => throw (IO.userError "ambiguous logical child")

private def repairUsing (l : Transfer grouped) (validate : SelectedIntent → IO α)
    (deliver : SelectedIntent → Key → α → Bool → IO β)
    (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) : IO (SelectedIntent × β) :=
  Delivery.Repair.repairM {
    stage := do
      let g ← Reconcile.originalGrant l i.trigger i.original claimant
      let (_, call) ← IO.ofExcept (candidate i g id)
      let text ← l.tx s!"SELECT encode(ticket, 'hex') FROM hydra_resource_reserved.successor_selection
    WHERE request_id = {g.call.key.request} AND generation = {g.call.key.generation}" true
      let some bytes := Sql.decodeBlob text | throw (IO.userError "missing successor selection")
      let d ← IO.ofExcept (decode l render i.trigger g bytes)
      unless d.receipt.successor = call ∧ d.intent.frontier = i.frontier ∧ d.target = id do
        throw (IO.userError "changed replacement")
      let item := d.selection.registered
      let offer ← validate item
      let completed ← delivered l i d.receipt bytes none
      let existing ← inventory l d
      let status : Delivery.Repair.Status Unit UInt64 := match completed with
        | none => .pending ()
        | some child => .completed child
      return ((d, bytes, item, offer, existing), status)
    confirm := fun (d, _, item, _, existing) _ => do
      let dest := l.destination
      let key ← Early.confirm dest.source dest.config item
      unless existing.all (· == key) && decide ((← inventory l d) = some key) do
        throw (IO.userError "unconfirmed successor child")
      return key
    reuse := fun (_, _, _, _, existing) child => do
      let some key := existing | throw (IO.userError "missing delivered child")
      unless key.request == child do throw (IO.userError "different delivered child")
      return key
    deliver := fun (_, _, item, offer, _) key pending => do
      let child ← deliver item key offer pending
      return (item, child)
    complete := fun (d, bytes, _, _, _) key => do
      unless (← delivered l i d.receipt bytes (some key.request)) == some key.request do
        throw (IO.userError "unconfirmed successor delivery")
  }

private def single (l : Link) (item : SelectedIntent) (key : Key)
    (offer : LiveAdmission.Placement UInt64 UInt64 String) (pending : Bool) : IO Call := do
  let dest := l.destination
  let child := ManagedWarm.proposal key offer
  let expected := ManagedWarm.expected item offer
  if pending then
    PostgresAdmission.Identity.retainUsing .managedWarm dest.source dest.writer dest.config child expected
  ManagedWarm.check l child expected
  return child

/-- Recover the exact accepted ticket. Never revisit a producer, allocate a
new evaluator or consult live dispatch. A completed delivery must already
have its original child and enrollment. Before that receipt, only an exact
retry of the selected intent is permitted. -/
public def repair (l : Link) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) : IO (SelectedIntent × Call) := do
  l.verify
  ScheduledObservation.verifyTransfer l
  repairUsing l (Early.validateOffer l.destination.config l.rule) (single l) render i id claimant

private def group (l : GroupLink) (item : SelectedIntent) (key : Key) (_ : Unit)
    (pending : Bool) : IO Key := do
  let d := l.destination
  if pending then
    let _ ← PostgresAdmission.Enrollment.retainRegistered d.writer d.config l.rule item key
  let _ ← NamedRealizationConsumer.Postgres.ManagedObservation.observe (d.writer · true) d.config
    l.route.history l.route.scope l.rule item key
  return key

/-- Return one logical child after checking all its enrolled alternatives.
Replaying a completed delivery can neither register nor re-enroll it. -/
public def repairGroup (l : GroupLink) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64) : IO (SelectedIntent × Key) := do
  let link ← verifiedGroup l
  repairUsing link (ManagedWarm.validateGroup link) (group link) render i id claimant

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection
