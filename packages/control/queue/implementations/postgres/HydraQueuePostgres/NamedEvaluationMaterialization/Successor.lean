module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraEvaluationApi.Remote.RecoveryPrefix
public import HydraQueue.NamedEvaluationMaterialization.Successor.VisitM
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationConsumer.Retry
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionApi.AuthorizedCompletion
import HydraEvaluation.IetsJournal.Reader
import HydraQueuePostgres.Cursor
import HydraFoundation.Hex

/-! Reserve, visit, discover, and auto-route assignment-one successors when
an evaluation producer retains only an unrelated open prefix. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork Checkpoint
open DurableQueue
open ManagedWarm (Transfer)
open ResourceReservedPostgres (table)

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

/-- Render a `RemoteEvaluationWork.Error` for operator diagnostics. -/
public def formatWorkError {ε : Type} : RemoteEvaluationWork.Error ε → String
  | .invalidDescriptor msg => s!"invalid descriptor: {msg}" | .wrongEndpoint => "wrong endpoint"
  | .unconfirmedGrant => "unconfirmed grant" | .notDispatched => "not dispatched"
  | .start _ => "start transport failure" | .journal cause => s!"journal error: {repr cause}"
  | .prelaunch _ => "prelaunch transport failure" | .sharedAttempt => "shared attempt"
  | .unconfirmedSeal => "unconfirmed seal"

private def verified (l : Transfer grouped) : IO (Transfer grouped) :=
  match grouped, l with
  | false, link => do link.verify; ScheduledObservation.verifyTransfer link; return link
  | true, link => verifiedGroup link

private def retirementSchema : String :=
  s!"
    CREATE TABLE IF NOT EXISTS {table}.predecessor_retirements (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      predecessor numeric(20,0) NOT NULL, successor numeric(20,0) NOT NULL,
      mode text NOT NULL CHECK (mode IN ('journal-fenced', 'journal-quiescent', 'external-termination')),
      evidence bytea NOT NULL CHECK (octet_length(evidence) BETWEEN 1 AND 4096),
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation) REFERENCES {table}.report_successors (request_id, generation));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_predecessor_retirement" "predecessor_retirements" "immutable successor receipt" (ifMissing := true)}
    {GroupEvaluationBudget.Postgres.installVetoes}"

/-- Install on the protected evaluator ledger before allowing explicit
replacement. Provisions `predecessor_retirements` and its immutability
trigger upfront alongside `report_successors`. -/
public def install (l : Transfer grouped) : IO Unit := do
  discard <| verified l
  Hydra.Sql.checkReply l.tx s!"
    CREATE TABLE {table}.report_successors (
      request_id numeric(20,0), generation numeric(20,0), predecessor numeric(20,0) NOT NULL,
      successor numeric(20,0) NOT NULL, evidence bytea NOT NULL, PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation, predecessor) REFERENCES {table}.report_cursor (request_id, generation, operation),
      FOREIGN KEY (request_id, generation, successor) REFERENCES {table}.recoverable_grants (request_id, generation, operation));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_successor" "report_successors" "immutable successor receipt" (idempotent := false)}
    {retirementSchema}
    SELECT 'installed'" "installed" "unconfirmed successor installation"

private def candidate (i : Intent) (g : Grant) (target : JournalAuthority.Id) : Except String (Descriptor × GrantCall) := do
  let prior ← g.work
  let next ← Descriptor.create ⟨prior.attempt.invocation, i.attempt⟩ target.val prior.profile prior.profileBinding.toUTF8 i.token true
  unless prior.authority != target.val && NamedEvaluationConsumer.validReplacement prior next g.call.operation i.operation target.val do
    throw "expected a fresh protected successor at a distinct authority"
  let binding ← ResourceReservation.Binding.decode g.call.request.descriptor
  let descriptor ← ResourceReservation.Binding.encode {binding with work := next.encode}
  return (next, ⟨g.call.key, i.operation, ⟨g.call.request.claimant, some 0, descriptor⟩⟩)

/-- Exact provisioned checkpoint scope of this managed pair. -/
public def checkpoint (l : Transfer grouped) : Scope := l.policy

/-- Decode non-zero saved prefix rows, verify `Range.valid`, row fidelity, count,
and absence of `l.rule.name`. `abbrev` preserves `frozenPage` unfolding in laws. -/
public abbrev decodeFrozenPage (l : Transfer grouped) (work : Descriptor) (frontier : Nat)
    (savedRows : List (Nat × ByteArray)) (invalidMsg : String) (unrelatedMsg? : Option String := none) : IO Page := do
  let rows ← savedRows.mapM fun (ordinal, bytes) => return (⟨ordinal, ← IO.ofExcept (IetsJournal.decodeReport bytes)⟩ : Journal.ReportAt _)
  let r : Range := ⟨⟨0, none⟩, ⟨work.attempt, work.source, 0, rows.toArray, none⟩⟩
  match unrelatedMsg? with
  | none => unless r.valid work ∧ r.rows = savedRows ∧ r.page.reports.size = frontier ∧
      ∀ row ∈ r.page.reports, row.report.1.name ≠ l.rule.name do throw (IO.userError invalidMsg)
  | some msg =>
    unless r.valid work ∧ r.rows = savedRows ∧ r.page.reports.size = frontier do throw (IO.userError invalidMsg)
    unless ∀ row ∈ r.page.reports, row.report.1.name ≠ l.rule.name do throw (IO.userError msg)
  return r.page

private def frozenPage (l : Transfer grouped) (i : Intent) (g : Grant) : IO Page := do
  unless i.frontier ≤ 256 do throw (IO.userError "expected a bounded prefix page")
  let work ← IO.ofExcept g.work
  if i.frontier == 0 then
    let sql ← IO.ofExcept (latestStatement (checkpoint l) g)
    let saved ← IO.ofExcept (parse (← l.tx sql true))
    unless saved.position = ⟨0, none⟩ && saved.rows.isEmpty do
      throw (IO.userError "changed or sealed empty predecessor prefix")
    return ⟨work.attempt, work.source, 0, #[], none⟩
  let sql ← IO.ofExcept (statement (checkpoint l) g 0 i.frontier)
  let saved ← IO.ofExcept (parse (← l.tx sql true))
  unless saved.position = ⟨i.frontier, none⟩ && saved.rows.length == i.frontier do
    throw (IO.userError "changed or sealed predecessor prefix")
  decodeFrozenPage l work i.frontier saved.rows "expected unrelated predecessor reports"

private def retainedPage (l bound : Transfer grouped) (i : Intent) (g : Grant) : IO Page := do
  let page ← frozenPage l i g
  let work ← IO.ofExcept g.work
  unless (← ManagedWarm.inventory bound work.attempt).isEmpty do throw (IO.userError "existing predecessor child")
  return page

private def evidence (l : Transfer grouped) (i : Intent) (r : Receipt) :=
  let t := i.trigger
  let launch := (t.scope, Sql.encodeBlob t.token, Sql.encodeBlob t.run.request, Sql.encodeBlob t.run.binding)
  let grants := (r.original.call.request.descriptor, r.successor.request.descriptor)
  let rows := r.retained.reports.map fun row => (row.ordinal, row.report.2)
  Hydra.Sql.Postgres.sqlBytes (Lean.toJson ("report-successor-v1", Sql.encodeBlob l.policy.policy, launch, grants, rows)).compress.toUTF8

private def parent (r : Receipt) := PostgresSql.parentKey r.original.call.key

private def recordedWith (l : Transfer grouped) (evidenceLink : Transfer grouped)
    (i : Intent) (r : Receipt) : IO Bool := do
  let answer ← l.tx s!"SELECT EXISTS (SELECT FROM {table}.report_successors
    WHERE {parent r} AND predecessor = {r.original.call.operation}
      AND successor = {r.successor.operation} AND evidence = {evidence evidenceLink i r})" true
  match answer with
  | "t" => return true | "f" => return false | _ => throw (IO.userError "missing successor comparison")

private def recorded (l : Transfer grouped) (i : Intent) (r : Receipt) : IO Bool := recordedWith l l i r

private def guarded (l : Transfer grouped) (i : Intent) (r : Receipt) (guard : String)
    (inventory : ResourceReservedPostgres.TurnoverGuard) (lease : Option String) : Tx := fun sql ro => do
  let (g, address, successor) := (r.original, parent r, r.successor.operation)
  let rows := r.retained.reports.toList.map fun row => Hydra.Sql.Postgres.sqlBytes row.report.2.toUTF8
  l.tx s!"{ResourceReservedPostgres.lock} {inventory.lock}
    {lease.elim "" (GroupEvaluationBudget.Postgres.permitSwap g.call.key g.call.operation successor)}
    DO $request$ BEGIN
      PERFORM FROM {table}.recoverable_requests WHERE {address} AND state = 'pending' AND winning_operation = {g.call.operation} FOR UPDATE;
      IF NOT FOUND THEN RAISE EXCEPTION 'inactive predecessor'; END IF;
    END $request$;
    DO $cursor$ BEGIN PERFORM FROM {table}.report_cursor WHERE {address} AND operation = {g.call.operation} FOR UPDATE; END $cursor$;
    DO $eligible$ BEGIN
      IF NOT ({guard}) OR ({inventory.condition}) IS NOT TRUE
        OR NOT EXISTS (SELECT FROM {table}.slot_grants WHERE {address} AND operation = {g.call.operation} AND held)
        OR EXISTS (SELECT FROM {table}.recoverable_grants WHERE {address} AND operation = {successor})
        OR NOT EXISTS (SELECT FROM {table}.report_cursor WHERE {address} AND operation = {g.call.operation}
          AND frontier = {i.frontier} AND total IS NULL AND outcome IS NULL AND pending IS NULL)
        OR ARRAY(SELECT report FROM {table}.report_rows WHERE {address} AND operation = {g.call.operation} ORDER BY ordinal)
          <> ARRAY[{String.intercalate "," rows}]::bytea[]
      THEN RAISE EXCEPTION 'ineligible predecessor or occupied operation'; END IF;
    END $eligible$; {sql};
    DO $receipt$ BEGIN
      INSERT INTO {table}.report_successors SELECT {key g}, {successor}, {evidence l i r}
        WHERE EXISTS (SELECT FROM {table}.recoverable_grants WHERE {address} AND operation = {successor} AND assignment = 1)
          AND EXISTS (SELECT FROM {table}.slot_grants WHERE {address} AND operation = {successor} AND held);
      IF NOT FOUND THEN RAISE EXCEPTION 'successor reservation refused'; END IF;
    END $receipt$" ro

open NamedEvaluationConsumer.Postgres.Retry in
private def ensure (l bound : Transfer grouped) (i : Intent) (r : Receipt) (work : Descriptor)
    {id : JournalAuthority.Id} (route : Protected ε id)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Unit := do
  if ← recorded l i r then return
  unless (← ManagedWarm.inventory bound work.attempt).isEmpty do throw (IO.userError "existing successor child")
  let .unknown ← route.reader.reader.readPage work.attempt 0 1 | throw (IO.userError "successor attempt already used")
  let guard ← IO.ofExcept (exact l.policy r.original)
  let call := r.successor
  let snapshot ← l.tx inventory true
  if ← (Hydra.Sql.nonEmptyLines snapshot).anyM (collides call work) then
    throw (IO.userError "successor identity already allocated")
  let c := l.evaluator.config
  let limits ← ResourceReservedPostgres.ordered c.pool c.limits
  let submit (token : Option String) : IO Unit := do
    let .grant (.recorded (.granted 1)) ← ResourceReservedPostgres.grant
        (guarded l i r guard (unchanged snapshot) token) limits call.key call.operation call.request
      | throw (IO.userError "unconfirmed successor reservation")
  let some policy := groupBudget | return ← submit none
  let svc ← GroupEvaluationBudget.Postgres.requireService groupService
  let pred := GroupEvaluationBudget.Postgres.grantId c.pin.identity r.original.call
  let succ := GroupEvaluationBudget.Postgres.grantId c.pin.identity call
  let token ← Hydra.Hex.randomHex 32
  discard <| GroupEvaluationBudget.Postgres.reconcileLane svc.session (fun sql _ => l.evaluator.writer sql true) c.pin.identity
  unless ← GroupEvaluationBudget.Postgres.acquireSuccessor svc.session policy succ call.request.claimant
      (← IO.ofExcept (GroupEvaluationBudget.Postgres.grantDemand call)) token do
    throw (IO.userError "group evaluation budget saturated for successor reservation")
  try submit (some token)
  catch err =>
    discard <| (GroupEvaluationBudget.Postgres.cancelTakeoverSwap svc.session
      (Hydra.Sql.Transaction.toWrite l.tx) pred succ token).toBaseIO
    throw err

/-- Reserve or recover the first successor without contacting the lost
producer. The protected destination checks freshness on first use. Exact
retry recovers historical evidence even after dispatch has changed. -/
public def reserve (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id}
    (route : Protected ε id)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Receipt := do
  let bound ← verified l
  let g ← Reconcile.originalGrant l i.trigger i.original route.claimant
  let (work, call) ← IO.ofExcept (candidate i g id)
  let r := Receipt.mk g (← retainedPage l bound i g) call
  ensure l bound i r work route groupBudget groupService
  unless ← recorded l i r do throw (IO.userError "missing successor receipt")
  let c := l.evaluator.config
  unless (← ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits call).receipt = some (.recorded (.granted 1)) do
    throw (IO.userError "missing successor grant")
  return r

/-- The original single-route roster continues to own the held page. -/
public abbrev Row (l : Transfer grouped) (i : Intent) (claimant : UInt64) :=
  HeldRound.Grant (.evaluation lastEvaluation #[(i.original.val, toString claimant)]) l.evaluator.config.pin

/-- Return the two observations separately. A matching prefix does not
identify the producers or authorize a new child registration. -/
public structure Comparison where
  /-- Immutable predecessor history and conditional grant. -/
  receipt : Receipt
  /-- Producer inside the charged successor descriptor. -/
  work : Descriptor
  /-- Exact answer from Start or its replay. -/
  admission : Profiles.Admission
  /-- New journal reports in original ordinal order and with equal raw lines. -/
  confirmed : Remote.RecoveryPrefix.Confirmed (Outcome := IetsJournal.TerminalOutcome)
    work.attempt work.source (fun row => row.2.toUTF8) receipt.retained.reports

/-- A deferred comparison can be retried on a later bounded turn.
A rejected observation is distinct from an open short prefix. -/
public abbrev Visit := NamedEvaluationMaterialization.Successor.VisitResult Comparison Remote.RecoveryPrefix.Error

/-- Full pending dispatch for the first conditional assignment. -/
public def expected (call : GrantCall) : GrantRecovery.Dispatch UInt64 UInt64 String :=
  ⟨call.operation, call.request.claimant, 1, call.request.descriptor⟩

/-- Restrict the dispatch read inside Begin to one charged successor.
The other store operations remain unchanged. -/
public def restricted (store : ResourceReservation.Store) (call : GrantCall) : ResourceReservation.Store :=
  {store with authority.dispatch := fun key => do
    if key ≠ call.key then return none
    let current ← store.authority.dispatch key
    if current = some (expected call) then return current else return none}

private def recover (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO (Option (Receipt × Descriptor)) := OptionT.run do
  guard (row.assignment == 1)
  let bound ← verified l
  let g ← Reconcile.originalGrant l i.trigger i.original route.claimant
  let (work, call) ← IO.ofExcept (candidate i g id)
  guard (row.call == call)
  let receipt := Receipt.mk g (← retainedPage l bound i g) call
  guard (← recorded l i receipt)
  let decoded ← IO.ofExcept (NamedCapacity.interpret call.request.descriptor)
  unless decoded = work do OptionT.lift <| throw (IO.userError "changed successor descriptor")
  return (receipt, work)

/-- Visit one held hint without touching the old journal. Begin verifies
the grant receipt again and requires a pending, charged dispatch. A Start
reply can be lost and the dispatch can change after that observation.
Recheck after polling before returning the matched observations. -/
public def visit (l : Transfer grouped) (i : Intent) {id : JournalAuthority.Id} (route : Protected ε id)
    (row : Row l i route.claimant) : IO Visit := do
  let c := l.evaluator.config
  NamedEvaluationMaterialization.Successor.visitM
    (Recovered := Receipt × Descriptor)
    (Confirmed := fun rec => Remote.RecoveryPrefix.Confirmed rec.2.attempt rec.2.source (fun row => row.2.toUTF8) rec.1.retained.reports) {
    recover := recover l i route row
    reopen := fun _ => ResourceReservedPostgres.reopen l.tx c.pool c.limits c.pin.identity
    begin := fun store rec => do
      match ← NamedCapacity.begin (restricted store rec.1.successor) (.bound route) rec.1.successor with
      | .ok reply => pure (some reply) | .error .notDispatched => pure none | .error _ => throw (IO.userError "unconfirmed successor Start")
    compare := fun rec => Remote.RecoveryPrefix.compare (fun report => report.2.toUTF8)
      (IetsJournal.reader route.reader.reader) rec.2.attempt rec.2.source rec.1.retained.reports i.frontier
    dispatched := fun store rec => return decide ((← store.authority.dispatch rec.1.successor.key) = some (expected rec.1.successor))
    finish := fun rec admission confirmed => ⟨rec.1, rec.2, admission, confirmed⟩ }

/-- Operator pins for one already reserved producer. -/
public structure Request where
  /-- Original trigger token within the configured jobset. -/
  trigger : ByteArray
  /-- Registered invocation number. -/
  request : UInt64
  /-- Generation of the original reservation. -/
  generation : UInt64
  /-- Comparison operation of the original placement. -/
  operation : UInt64
  /-- Exclusive end of the retained predecessor prefix. -/
  frontier : Nat
  /-- Recorded attempt on the replacement journal. -/
  nextAttempt : UInt64
  /-- Recorded replacement grant operation. -/
  nextOperation : UInt64
  /-- Recorded producer token of the replacement. -/
  nextToken : ByteArray

/-- Bind the independently supplied successor identity to a point read of
the original trigger, keeping the original attribution. -/
public def Request.intent (r : Request) (trigger : Scheduled.Trigger) (original : JournalAuthority.Id) : Intent :=
  ⟨trigger, original, r.frontier, r.nextAttempt, r.nextOperation, r.nextToken⟩

/-- A held predecessor says nothing about a successor's present charge.
Only the winning grant can provide the row for this visit. -/
@[expose] public def Eligible (r : Request) (call : GrantCall) (view : ResourceReservedPostgres.Decision.View)
    (winner : ResourceReservedPostgres.Decision.Grant) : Prop :=
  call.key.request = r.request ∧ call.key.generation = r.generation ∧ call.operation = r.operation ∧
  view.receipt = some (.recorded (.granted 0)) ∧ view.entry = .pending (some 1) ∧
  winner.held = true ∧ winner.row.assignment = 1 ∧ winner.row.call.key = call.key ∧
  winner.row.call.operation = r.nextOperation

private instance (r : Request) (call : GrantCall) (view : ResourceReservedPostgres.Decision.View)
    (winner : ResourceReservedPostgres.Decision.Grant) : Decidable (Eligible r call view winner) := by
  unfold Eligible; infer_instance

private def checkedTrigger (l : Transfer grouped) :=
  match grouped, l with
  | false, link => Reconcile.checkedTrigger link
  | true, link => Reconcile.groupTrigger link

/-- Recheck the original placement and exact operation before dispatch.
The point observation confers no permission by itself. The visitor still
checks the full transfer and dispatch, including the charged descriptor. -/
public def visitScheduled (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original : JournalAuthority.Id) {id : JournalAuthority.Id} (route : Protected ε id)
    (r : Request) : IO Visit := do
  let trigger ← checkedTrigger l scope r.trigger placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  let e := l.evaluator; let c := e.config
  let view ← ResourceReservedPostgres.Decision.read (Early.ledger e.source e.writer c) c.pin c.pool c.limits call
  let some winner := view.winner | return .skipped
  unless Eligible r call view winner do return .skipped
  visit l (r.intent trigger original) route ⟨winner.row.call, winner.row.assignment⟩

/-- Compare the submitted invocation and placement before entering the
reservation writer. Require the returned historical receipt to cite the
same original call. -/
public def reserveScheduled (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original : JournalAuthority.Id) {id : JournalAuthority.Id} (route : Protected ε id)
    (r : Request) (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Receipt := do
  let trigger ← checkedTrigger l scope r.trigger placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  unless call.key.request = r.request ∧ call.key.generation = r.generation ∧ call.operation = r.operation do
    throw (IO.userError "changed scheduled reservation")
  let receipt ← reserve l (r.intent trigger original) route groupBudget groupService
  unless receipt.original.call = call do throw (IO.userError "changed predecessor receipt")
  return receipt

/-- The recorded transfer and a later observation of its own comparison. -/
public structure Discovery where
  /-- Original registration and operator-authorized replacement identities. -/
  intent : Intent
  /-- Exact assignment-zero call, retained reports and replacement call. -/
  receipt : Receipt
  /-- Producer decoded from the recorded conditional grant. -/
  producer : Descriptor
  /-- Current authority and physical charge at the decision read. -/
  decision : ResourceReservedPostgres.Decision.View

/-- Reconstruct an explicit visit request without retaining the submitter's file. -/
public def Discovery.request (d : Discovery) : Request :=
  let call := d.receipt.original.call
  ⟨d.intent.trigger.token, call.key.request, call.key.generation, call.operation,
    d.intent.frontier, d.intent.attempt, d.intent.operation, d.intent.token⟩

/-- A live observation still requires all dispatch and registration checks at use. -/
public def Discovery.active (d : Discovery) : Bool :=
  d.decision.entry == .pending (some 1) && d.decision.charged == some true

/-- A transferred successor may accept its verified selection ticket either
while pending and held or after committing terminal success before delivery. -/
public def Discovery.canSelect (d : Discovery) : Bool :=
  d.active || d.decision.entry == .terminal 1 .succeeded

private def parseFrontier (sizeStr invalidMsg : String) (rangeMsg? : Option String := none) : IO Nat := do
  let frontier ← Hydra.Sql.parseNatIO invalidMsg sizeStr
  if let some msg := rangeMsg? then unless frontier ≤ 256 do throw (IO.userError msg)
  return frontier

private def hint (l : Transfer grouped) (call : GrantCall) : IO (Option (Nat × UInt64 × String)) :=
  OptionT.run do
    let response ← OptionT.lift <| l.tx s!"SELECT CASE
        WHEN s.request_id IS NULL AND g.request_id IS NULL AND (r.winning_operation IS NULL OR r.winning_operation = {call.operation}) THEN 'ordinary'
        WHEN s.predecessor = {call.operation} AND s.successor = g.operation AND c.frontier BETWEEN 0 AND 256
          THEN concat(c.frontier, ':', s.successor, ':', encode(g.descriptor, 'hex')) ELSE 'incomplete' END
      FROM (VALUES ({call.key.request}::numeric, {call.key.generation}::numeric)) AS k(request_id,generation)
      LEFT JOIN {table}.report_successors s USING (request_id,generation) LEFT JOIN {table}.recoverable_requests r USING (request_id,generation)
      LEFT JOIN {table}.recoverable_grants g ON (g.request_id,g.generation,g.assignment) = (k.request_id,k.generation,1)
      LEFT JOIN {table}.report_cursor c ON (c.request_id,c.generation,c.operation) = (k.request_id,k.generation,s.predecessor)" true
    guard (response != "ordinary")
    let some (frontier, op, encoded) := (match response.splitOn ":" with | [a, b, c] => some (a, b, c) | _ => none)
      | OptionT.lift <| throw (IO.userError "incomplete managed successor history")
    return (← OptionT.lift (parseFrontier frontier "invalid successor frontier"),
      ← OptionT.lift (Hydra.Sql.decodeUInt64 op),
      ← OptionT.lift (Hydra.Sql.decodeTextBlobIO "invalid successor descriptor" encoded))

/-- Look up this registered parent only. Recompute the exact proposal and
transfer bytes from the protected histories. A child may already exist,
so this read can also identify an interrupted delivery after cancellation. -/
public def discover (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray) : IO (Option Discovery) :=
  OptionT.run do
    let trigger ← OptionT.lift (checkedTrigger l scope token placement)
    let (call, _) ← OptionT.lift (Scheduled.proposalAt l trigger original placement.claimant)
    let (frontier, operation, descriptor) ← OptionT.mk (hint l call)
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret descriptor))
    let i : Intent := ⟨trigger, original, frontier, work.attempt.number, operation, work.operation⟩
    let g ← OptionT.lift (Reconcile.originalGrant l trigger original placement.claimant)
    let (producer, next) ← OptionT.lift (IO.ofExcept (candidate i g target))
    unless g.call = call ∧ producer = work ∧ next.request.descriptor = descriptor do
      OptionT.lift (throw (IO.userError "crossed successor grant"))
    let receipt := Receipt.mk g (← OptionT.lift (frozenPage l i g)) next
    unless ← OptionT.lift (recorded l i receipt) do OptionT.lift (throw (IO.userError "missing successor transfer"))
    let c := l.evaluator.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read l.tx c.pin c.pool c.limits next)
    unless view.receipt = some (.recorded (.granted 1)) do
      OptionT.lift (throw (IO.userError "unconfirmed successor comparison"))
    return ⟨i, receipt, producer, view⟩

/-- Look up this registered parent only, falling back to verified
`GroupExpansion.historicalChain` transfer evidence when `grouped = true` and
`mkRender` is supplied. Preserves live `report_policy` checks via `frozenPage`. -/
public def discoverWith (l : Transfer grouped) (scope : String) (placement : EvaluationEnrollment.Placement)
    (original target : JournalAuthority.Id) (token : ByteArray)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none) : IO (Option Discovery) :=
  match grouped, l, mkRender with
  | true, link, some _ => OptionT.run do
    let trigger ← OptionT.lift (checkedTrigger link scope token placement)
    let (call, _) ← OptionT.lift (Scheduled.proposalAt link trigger original placement.claimant)
    let (frontier, operation, descriptor) ← OptionT.mk (hint link call)
    let work ← OptionT.lift (IO.ofExcept (NamedCapacity.interpret descriptor))
    let i : Intent := ⟨trigger, original, frontier, work.attempt.number, operation, work.operation⟩
    let g ← OptionT.lift (Reconcile.originalGrant link trigger original placement.claimant)
    let (producer, next) ← OptionT.lift (IO.ofExcept (candidate i g target))
    unless g.call = call ∧ producer = work ∧ next.request.descriptor = descriptor do
      OptionT.lift (throw (IO.userError "crossed successor grant"))
    let receipt := Receipt.mk g (← OptionT.lift (frozenPage link i g)) next
    let miss := IO.userError "missing successor transfer"
    let matched ← if ← OptionT.lift (recorded link i receipt) then pure true else
      OptionT.lift do
        try
          GroupExpansion.tryHistoricalLinks link link.policyBytes
            (fun h _ => do return if ← recordedWith link h i receipt then .ok true else .error (IO.userError "unmatched historical transfer")) miss
        catch e => if e.toString == miss.toString then pure false else throw e
    unless matched do OptionT.lift (throw miss)
    let c := link.evaluator.config
    let view ← OptionT.lift (ResourceReservedPostgres.Decision.read link.tx c.pin c.pool c.limits next)
    unless view.receipt = some (.recorded (.granted 1)) do OptionT.lift (throw (IO.userError "unconfirmed successor comparison"))
    return ⟨i, receipt, producer, view⟩
  | _, _, _ => discover l scope placement original target token

/-- Resume one authorized group transfer from its original registration alone.
Absence returns none. A historical but inactive transfer cannot authorize Start. -/
public def resumeGroup (l : ManagedWarm.GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO (Option Visit) :=
  OptionT.run do
    let d ← OptionT.mk (discover l scope placement original id token)
    unless d.active do return .skipped
    OptionT.lift (visitScheduled l scope placement original route d.request)

/-- Deterministic `"auto-successor-v1"` seed and reply decoder shared with `Settlement`. -/
public def autoSuccessorSeed (l : Transfer grouped) (scope : String) (token : ByteArray)
    (call : GrantCall) (target : JournalAuthority.Id) : String :=
  (Lean.toJson ("auto-successor-v1", l.evaluator.config.pin.identity, scope,
    Sql.encodeBlob token, call.key.request, call.key.generation, call.operation, target.val)).compress

public def decodeAutoSuccessorReply (nextOpStr tokHex tokErr sizeErr : String) : IO (UInt64 × ByteArray) := do
  let nextOp ← Hydra.Sql.decodeUInt64 nextOpStr
  let tok ← Hydra.Sql.decodeBlobIO tokErr tokHex
  unless tok.size == 32 do throw (IO.userError sizeErr)
  return (nextOp, tok)

namespace AutoRoute

/-- Outcome of automatic in-flight successor routing for one registered trigger. -/
public inductive Outcome where
  | existing (discovery : Discovery) | ineligible | reserved (receipt : Receipt)

private def openPrefix (l : Transfer grouped) (scope : String) (token : ByteArray)
    (call : GrantCall) (target : JournalAuthority.Id) : IO (Option (Nat × UInt64 × ByteArray)) := OptionT.run do
  let seed := autoSuccessorSeed l scope token call target
  let answer ← l.tx s!"SELECT CASE
      WHEN r.state = 'pending' AND r.winning_operation = {call.operation} AND s.held
        AND c.frontier IS NOT NULL AND c.frontier BETWEEN 0 AND 256
        AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL
        AND NOT EXISTS (SELECT 1 FROM {table}.report_rows rr WHERE rr.request_id = k.request_id
          AND rr.generation = k.generation AND rr.operation = k.operation
          AND rr.name = {Hydra.Sql.Postgres.sqlUtf8Bytes (Lean.toJson l.rule.name).compress})
      THEN concat(c.frontier, ':',
        (SELECT COALESCE(max(g.operation), {call.operation}) + 1
          FROM {table}.recoverable_grants g WHERE g.request_id = k.request_id AND g.generation = k.generation), ':',
        encode(sha256({Hydra.Sql.Postgres.sqlUtf8Bytes seed} || c.frontier::text::bytea), 'hex'))
      ELSE 'ineligible' END
    FROM (VALUES ({call.key.request}::numeric, {call.key.generation}::numeric, {call.operation}::numeric)) AS k(request_id, generation, operation)
    LEFT JOIN {table}.recoverable_requests r USING (request_id, generation)
    LEFT JOIN {table}.slot_grants s USING (request_id, generation, operation)
    LEFT JOIN {table}.report_cursor c USING (request_id, generation, operation)" true
  guard (answer != "ineligible")
  let [sizeStr, nextOpStr, tokHex] := answer.splitOn ":" | OptionT.lift <| throw (IO.userError "invalid open prefix observation")
  let frontier ← OptionT.lift (parseFrontier sizeStr "invalid open prefix frontier" (some "open prefix frontier out of range"))
  let (nextOp, tok) ← OptionT.lift (decodeAutoSuccessorReply nextOpStr tokHex "invalid deterministic successor token" "expected 32-byte deterministic successor token")
  return (frontier, nextOp, tok)

/-- Automatically reserve a deterministic assignment-1 successor for an
in-flight evaluation whose original authority has vanished (requiring an
existing open `report_cursor` row with `0 ≤ frontier ≤ 256`). Allocates
`nextOperation` dynamically from existing grant operations and delegates to
`Successor.reserveScheduled`. -/
public def reserveInFlight (l : Transfer grouped) (scope : String)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO Outcome := do
  if let some d ← discover l scope placement original id token then return .existing d
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  let some (frontier, nextOp, nextToken) ← openPrefix l scope token call id | return .ineligible
  return .reserved (← reserveScheduled l scope placement original route
    ⟨token, call.key.request, call.key.generation, call.operation, frontier, 1, nextOp, nextToken⟩
    groupBudget groupService)

end AutoRoute
end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
