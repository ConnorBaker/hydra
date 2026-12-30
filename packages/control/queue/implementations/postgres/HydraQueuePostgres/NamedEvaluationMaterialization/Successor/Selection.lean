module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueue.NamedEvaluationMaterialization.Delivery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization
import HydraCompletionPostgres.ResourceReserved
import HydraEvaluation.IetsJournal.Reader
import HydraQueuePostgres.Cursor

/-! An immutable selection on assignment one. The evaluator writer accepts
one report before the separate realization registration. Repair needs the
original trigger and transfer but neither a live evaluator nor a new grant. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open RealizationHandoff (SelectedIntent)
open ManagedWarm (Link GroupLink Transfer)
open ResourceReservedPostgres (table)

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Provision explicitly on an evaluator ledger already supporting transfers.
The second immutable record distinguishes completed delivery from repair. -/
public def install (l : Transfer grouped) : IO Unit := do
  let _ ← verified l
  Hydra.Sql.checkReply l.tx s!"
    CREATE TABLE {table}.successor_selection (
      request_id numeric(20,0), generation numeric(20,0), ticket bytea NOT NULL,
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation) REFERENCES {table}.report_successors (request_id, generation));
    CREATE TABLE {table}.successor_delivery (
      request_id numeric(20,0), generation numeric(20,0), child numeric(20,0) NOT NULL,
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation) REFERENCES {table}.successor_selection (request_id, generation));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_selection" "successor_selection" "immutable successor receipt" (idempotent := false)}
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_delivery" "successor_delivery" "immutable successor receipt" (idempotent := false) (createFunction := false)}
    SELECT 'installed'" "installed" "unconfirmed successor selection installation"

private def commit (l ticket : Transfer grouped) (i : Intent) (r : Receipt) (bytes : ByteArray) : IO Unit := do
  let guard ← IO.ofExcept (boundWith l.policy ticket i r)
  let c := l.evaluator.config
  let demand ← IO.ofExcept (ResourceReservedPostgres.charges (← ResourceReservedPostgres.ordered c.pool c.limits) r.successor.request.descriptor)
  Hydra.Sql.checkReply l.tx s!"{ResourceReservedPostgres.lock}
    DO $request$ BEGIN PERFORM FROM {table}.recoverable_requests WHERE {parent r} FOR UPDATE; END $request$;
    DO $cursor$ BEGIN PERFORM FROM {table}.report_cursor WHERE {parent r} AND operation = {r.original.call.operation} FOR UPDATE; END $cursor$;
    INSERT INTO {table}.successor_selection
      SELECT {r.original.call.key.request}, {r.original.call.key.generation}, {Hydra.Sql.Postgres.sqlBytes bytes}
      WHERE {guard}
        AND EXISTS (SELECT FROM {table}.recoverable_requests WHERE {parent r}
          AND winning_operation = {r.successor.operation} AND state IN ('pending', 'succeeded'))
        AND EXISTS (SELECT FROM {table}.slot_grants WHERE {parent r}
          AND operation = {r.successor.operation} AND charges = {demand}
          AND (held OR EXISTS (SELECT FROM {table}.recoverable_requests WHERE {parent r}
            AND winning_operation = {r.successor.operation} AND state = 'succeeded')))
      ON CONFLICT DO NOTHING;
    SELECT 'accepted' FROM {table}.successor_selection WHERE {parent r} AND ticket = {Hydra.Sql.Postgres.sqlBytes bytes} AND {guard}"
    "accepted" "stale or conflicting successor selection"

private def acceptComparison (l ticket : Transfer grouped) (render : Render) (i : Intent)
    (validate : SelectedIntent → IO α) (attempt : Journal.Attempt) (c : Comparison) : IO Bool := do
  let policy := ticket.policyBytes
  let item ← IO.ofExcept (c.propose render policy ticket.rule)
  let _ ← validate item.registered
  unless (← ManagedWarm.inventory l attempt).isEmpty do throw (IO.userError "existing successor child")
  commit l ticket i c.receipt (c.encode i.trigger policy item.registered)
  return true

/-- Poll one successor row after the checked prefix. A short, open journal
defers. Acceptance alone never issues a child registration or releases a hold. -/
public def accept (l : Link) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant) : IO Bool := do
  let v ← visit l i route row
  if let .rejected _ := v then throw (IO.userError "invalid successor prefix")
  let .matched m := v | return false
  let compared := m.confirmed.page
  let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
      m.work.attempt m.work.source i.frontier compared.terminal 1
    | throw (IO.userError "invalid successor continuation")
  if page.reports.isEmpty && page.terminal.isNone then return false
  acceptComparison l l render i (Early.validateOffer l.destination.config l.rule)
    m.work.attempt ⟨m.receipt, compared, page⟩

/-- Require the complete installed group at acceptance. Inventory reads
use the verified destination writer, including its fleet guard. Supports
zero-frontier (`fresh`/`begun`) takeovers and scans past unrelated prefix
reports on the replacement journal (up to 256 reports). -/
public def acceptGroup (l : GroupLink) (render : Render) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id) (row : Row l i route.claimant)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO Bool := do
  let link ← verifiedGroup l
  let some ((rec, w), ticket) ← recover link i route ⟨row.call, row.assignment⟩ mkRender
    | throw (IO.userError "stale grouped successor dispatch")
  let c := link.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read link.tx c.pin c.pool c.limits row.call
  let succeeded := view.entry == .terminal 1 .succeeded && view.winner.map (·.row.call) == some rec.successor
  let (receipt, work, acc0, term0) ←
    if i.frontier == 0 then
      unless succeeded do
        let store ← ResourceReservedPostgres.reopen link.tx c.pool c.limits c.pin.identity
        match ← NamedCapacity.begin (restricted store rec.successor) (.bound route) rec.successor with
        | .ok _ => pure ()
        | .error .notDispatched => throw (IO.userError "stale grouped successor dispatch")
        | .error _ => throw (IO.userError "unconfirmed successor Start")
        unless (← store.authority.dispatch rec.successor.key) == some (expected rec.successor) do
          throw (IO.userError "stale grouped successor dispatch")
      pure (rec, w, #[], none)
    else if succeeded then
      match ← Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8)
          (IetsJournal.reader route.reader.reader) w.attempt w.source rec.retained.reports i.frontier with
      | .ok (some confirmed) => pure (rec, w, confirmed.page.reports, confirmed.page.terminal)
      | .ok none => return false
      | .error _ => throw (IO.userError "invalid successor prefix")
    else
      match ← visit link i route ⟨row.call, row.assignment⟩ mkRender with
      | .rejected _ => throw (IO.userError "invalid successor prefix")
      | .skipped => throw (IO.userError "stale grouped successor dispatch")
      | .deferred => return false
      | .matched m => pure (m.receipt, m.work, m.confirmed.page.reports, m.confirmed.page.terminal)
  let mut acc := acc0
  let mut priorTerm := term0
  for _ in [:257] do
    let .ok page ← Remote.pollFresh (IetsJournal.reader route.reader.reader)
        work.attempt work.source acc.size priorTerm 1
      | throw (IO.userError "invalid successor continuation")
    if page.reports.isEmpty then return false
    let #[entry] := page.reports | throw (IO.userError "invalid successor continuation")
    if entry.report.1.name == ticket.rule.name then
      if page.terminal.any (·.outcome != .completed) then return false
      let comparedFull : Page := ⟨work.attempt, work.source, 0, acc, priorTerm⟩
      let renderer := if ticket.policyBytes == link.policyBytes then render
        else mkRender.elim render (· ticket.destination.config.limits)
      return ← acceptComparison link ticket renderer i (ManagedWarm.validateGroup ticket)
        work.attempt ⟨receipt, comparedFull, page⟩
    else
      unless acc.size < 256 do throw (IO.userError "successor prefix exceeds bound 256")
      acc := acc.push entry
      priorTerm := page.terminal
  throw (IO.userError "successor prefix exceeds bound 256")

private def single (l : Link) (item : SelectedIntent) (key : Key)
    (offer : LiveAdmission.Placement UInt64 UInt64 String) (pending : Bool) : IO Call := do
  let dest := l.destination
  let (child, expected) := (ManagedWarm.proposal key offer, ManagedWarm.expected item offer)
  if pending then PostgresAdmission.Identity.retainUsing .managedWarm dest.source dest.writer dest.config child expected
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
  repairUsing l (do
    let g ← Reconcile.originalGrant l i.trigger i.original claimant
    let (_, call) ← IO.ofExcept (candidate i g id)
    let bytes ← load l g
    let d ← IO.ofExcept (decode l render i.trigger g bytes)
    unless d.receipt.successor = call ∧ d.intent.frontier = i.frontier ∧ d.target = id do
      throw (IO.userError "changed replacement")
    return (i, l, d, bytes))
    (fun _ => Early.validateOffer l.destination.config l.rule) (fun _ => single l)

/-- Return one logical child after checking all its enrolled alternatives.
Replaying a completed delivery can neither register nor re-enroll it. When
`mkRender` is supplied, pre-expansion assignment-1 tickets are verified against
live `report_policy` and `GroupExpansion.historicalChain` transfer evidence. -/
public def repairGroup (l : GroupLink) (render : Render) (i : Intent) (id : JournalAuthority.Id)
    (claimant : UInt64)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO (SelectedIntent × Key) := do
  let link ← verifiedGroup l
  let g ← Reconcile.originalGrant link i.trigger i.original claimant
  let (_, call) ← IO.ofExcept (candidate i g id)
  repairGroupFrom link render g i.trigger call (fun d => d.intent.frontier == i.frontier && d.target == id) mkRender

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Selection
