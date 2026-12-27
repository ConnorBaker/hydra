module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraWorkerRecovery.TerminationEvidence
import all HydraQueuePostgres.NamedEvaluationMaterialization
import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import HydraEvaluation.IetsJournal.Reader
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationConsumer
import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.Cursor
import HydraFoundation.Hex

/-!
Fenced settlement of completed assignment-1 grouped evaluator successors and
independent, evidence-gated retirement of superseded assignment-0 predecessors.

A positive terminal successor journal or a completed child realization never
authorizes releasing the superseded predecessor. Predecessor retirement
requires either authoritative journal quiescence/fence evidence or explicit
external host/Pod termination evidence recorded immutably in
`hydra_resource_reserved.predecessor_retirements`.
-/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork Checkpoint
open ManagedWarm (GroupLink Transfer)
open Lean (toJson Json)
open ResourceReservedPostgres (table)

/-- Idempotently install `predecessor_retirements` and its immutability trigger
on an existing evaluator ledger that already has `report_successors`. Creates
`retain_successor()` if absent. (H8 standalone schema upgrade.) -/
public def installRetirement (l : Transfer grouped) : IO Unit := do
  discard <| verified l
  PostgresSql.checkReply l.tx s!"
    CREATE TABLE IF NOT EXISTS {table}.predecessor_retirements (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      predecessor numeric(20,0) NOT NULL, successor numeric(20,0) NOT NULL,
      mode text NOT NULL CHECK (mode IN ('journal-fenced', 'journal-quiescent', 'external-termination')),
      evidence bytea NOT NULL CHECK (octet_length(evidence) BETWEEN 1 AND 4096),
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation) REFERENCES {table}.report_successors (request_id, generation));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_predecessor_retirement" "predecessor_retirements" "immutable successor receipt" (ifMissing := true)}
    SELECT 'installed'" "installed" "unconfirmed predecessor retirement installation"

/-- Idempotently install `abandoned_evaluations` and its immutability trigger
for H12 disposal of abandoned assignment-0 evaluations (including when no
`report_successors` row exists). -/
public def installAbandoned (l : Transfer grouped) : IO Unit := do
  discard <| verified l
  PostgresSql.checkReply l.tx s!"
    CREATE TABLE IF NOT EXISTS {table}.abandoned_evaluations (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      operation numeric(20,0) NOT NULL,
      mode text NOT NULL CHECK (mode IN ('journal-fenced', 'journal-quiescent', 'external-termination')),
      evidence bytea NOT NULL CHECK (octet_length(evidence) BETWEEN 1 AND 4096),
      PRIMARY KEY (request_id, generation),
      FOREIGN KEY (request_id, generation, operation) REFERENCES {table}.recoverable_grants (request_id, generation, operation));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_successor" "retain_abandoned_evaluation" "abandoned_evaluations" "immutable successor receipt" (ifMissing := true)}
    SELECT 'installed'" "installed" "unconfirmed abandoned evaluations installation"

/-- Return whether the superseded assignment-0 predecessor for `key` has an
immutable retirement record and its `slot_grants.held` flag is already false. -/
public def isPredecessorRetired (l : Transfer grouped) (key : Key) : IO Bool := do
  let answer ← l.tx s!"SELECT EXISTS (
    SELECT 1 FROM {table}.predecessor_retirements pr
    JOIN {table}.slot_grants s
      ON (s.request_id, s.generation, s.operation) = (pr.request_id, pr.generation, pr.predecessor)
    WHERE {PostgresSql.parentKey key} AND NOT s.held)" true
  match answer with
  | "t" => return true
  | "f" => return false
  | _ => throw (IO.userError "invalid predecessor retirement observation")

/-- Outcome of attempting to settle a delivered assignment-1 grouped successor. -/
public inductive SuccessorOutcome where
  /-- The replacement evaluator journal is still open (no terminal seal yet). -/
  | open
  /-- The replacement evaluator sealed, but quiescence is not yet confirmed. -/
  | awaitingQuiescence
  /-- The winning assignment-1 evaluation is durably settled. `released` is true
  iff this call transitioned assignment-1's `slot_grants.held` from true to false. -/
  | settled (key : Key) (operation : UInt64) (decision : Authorized.ResolveResult) (released : Bool)

/-- Authoritative evidence accepted for retiring a superseded assignment-0
predecessor evaluation. Timeout or unreachable RPC is never accepted. -/
public inductive PredecessorEvidence where
  /-- Query the original evaluator journal directly for either an atomic
  prelaunch unused fence or a sealed terminal outcome confirmed by `quiescent`. -/
  | journalQuiescent
  /-- Externally attested host or Pod termination for an unsealed predecessor. -/
  | termination (evidence : Hydra.Agent.TerminationEvidence)

/-- Outcome of retiring a superseded assignment-0 grouped predecessor. -/
public structure PredecessorResult where
  /-- Original parent evaluation request and generation. -/
  key : Key
  /-- Predecessor comparison operation (assignment 0). -/
  predecessor : UInt64
  /-- Retirement mode recorded immutably in `predecessor_retirements`. -/
  mode : String
  /-- True iff this call transitioned assignment-0's `slot_grants.held` from true to false. -/
  released : Bool

private def verifyFrozenPrefix (l : Transfer grouped) (d : Discovery) (requireTicket : Bool := true) : IO Unit := do
  let rows := d.receipt.retained.reports.toList.map fun row =>
    s!"({row.ordinal}, {blob row.report.2.toUTF8}, {blob (toJson row.report.1.name).compress.toUTF8})"
  let parent := PostgresSql.parentKey d.receipt.original.call.key
  let valuesCheck := if rows.isEmpty then "" else s!"
      AND NOT EXISTS (VALUES {String.intercalate "," rows} EXCEPT
        SELECT ordinal, report, name FROM {table}.report_rows
        WHERE {parent} AND operation = {d.receipt.original.call.operation})"
  let ticketCheck := if requireTicket then s!"
      AND EXISTS (SELECT 1 FROM {table}.successor_selection WHERE {parent})
      AND EXISTS (SELECT 1 FROM {table}.successor_delivery WHERE {parent})" else ""
  PostgresSql.checkReply l.tx s!"SELECT 'ok'
    WHERE EXISTS (SELECT 1 FROM {table}.report_cursor
      WHERE {parent} AND operation = {d.receipt.original.call.operation}
        AND frontier = {d.intent.frontier} AND total IS NULL AND outcome IS NULL AND pending IS NULL)
      AND (SELECT count(*) FROM {table}.report_rows
        WHERE {parent} AND operation = {d.receipt.original.call.operation}) = {d.intent.frontier}{valuesCheck}{ticketCheck}"
    "ok" "grouped successor frozen prefix, ticket, or delivery changed" true

private def successorUnmatchedOrFailed {target : JournalAuthority.Id}
    (replacement : Protected ε target) (d : Discovery) (rule : NamedEvaluationMaterialization.Rule)
    (decode : ExecutionDecoder) : IO Bool := do
  let work ← IO.ofExcept (NamedCapacity.interpret d.receipt.successor.request.descriptor)
  unless work.authority == target.val do
    throw (IO.userError "grouped successor authority mismatch")
  if exact : work.authority = target.val then
    let seal? ← match ← observeSeal decode (.bound replacement exact) d.receipt.successor 1 with
      | .ok r => pure r
      | .error err => throw (IO.userError s!"grouped successor seal unreadable: {formatWorkError err}")
    let some report := seal? | return false
    match report.terminal.outcome with
    | .commandFailed .. => return true
    | .prelaunchRejected _ => return true
    | .completed =>
      unless d.intent.frontier ≤ report.terminal.reportCount do
        throw (IO.userError "grouped successor report count precedes frozen prefix")
      let reader := IetsJournal.reader replacement.reader.reader
      let mut offset := d.intent.frontier
      while offset < report.terminal.reportCount do
        let .ok page ← Remote.pollFresh reader work.attempt work.source offset (some report.terminal) 128
          | throw (IO.userError "failed to inspect sealed successor reports")
        if page.reports.isEmpty then
          throw (IO.userError "truncated page while inspecting sealed successor reports")
        if page.reports.any (fun row => row.report.1.name == rule.name) then return false
        offset := offset + page.reports.size
      return true
  else
    throw (IO.userError "grouped successor authority mismatch")

/-- Settle a completed, delivered assignment-1 grouped successor evaluation
while preserving the frozen predecessor prefix, selection ticket, and single
delivered child. When no ticket was accepted (`absent`, not `orphan`), also
allows settling if the replacement evaluator sealed `.commandFailed` or
completed with 0 reports matching `link.rule` (and is quiescent), so failed
or unmatched successors never strand capacity. Never infers predecessor
quiescence and never releases on an RPC timeout. -/
public def settleSuccessorGroup (l : GroupLink) (render : Render) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original target : JournalAuthority.Id}
    (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO SuccessorOutcome := do
  let link ← verifiedGroup l
  let some d ← discoverWith link scope placement original target token mkRender
    | throw (IO.userError "missing grouped successor transfer")
  let parent := PostgresSql.parentKey d.receipt.original.call.key
  let hasTicket ← link.tx s!"SELECT CASE
    WHEN EXISTS (SELECT FROM {table}.successor_selection WHERE {parent}) THEN 'accepted'
    WHEN EXISTS (SELECT FROM {table}.successor_delivery WHERE {parent}) THEN 'orphan'
    ELSE 'absent' END" true
  let requireTicket ← match hasTicket with
    | "accepted" =>
      discard <| Selection.repairGroup link render d.intent target replacement.claimant mkRender
      pure true
    | "absent" =>
      let allow ← successorUnmatchedOrFailed replacement d link.rule decode
      unless allow do
        throw (IO.userError "grouped successor selection ticket is required before settlement")
      pure false
    | "orphan" =>
      throw (IO.userError "grouped successor has orphan delivery without selection ticket")
    | _ =>
      throw (IO.userError "invalid grouped successor ticket observation")
  let c := link.evaluator.config
  let syncGroupBudget : IO Unit := do
    if groupBudget.isSome then
      let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
        (fun sql _ => link.evaluator.writer sql true) c.pin.identity
  let view ← ResourceReservedPostgres.Decision.read link.tx c.pin c.pool c.limits d.receipt.successor
  let some winner := view.winner | throw (IO.userError "missing grouped successor winner")
  unless winner.row.assignment == 1 && winner.row.call.operation == d.receipt.successor.operation do
    throw (IO.userError "grouped successor is not the winning assignment")
  let store ← ResourceReservedPostgres.reopen link.tx c.pool c.limits c.pin.identity
  match view.entry with
  | .terminal 1 _ =>
    let released ← if winner.held then store.authority.release d.receipt.successor.key 1 else pure false
    syncGroupBudget
    verifyFrozenPrefix link d requireTicket
    return .settled d.receipt.successor.key d.receipt.successor.operation .alreadyCommitted released
  | .pending (some 1) =>
    match ← NamedCapacity.settle decode store (.bound replacement) d.receipt.successor quiescent with
    | .ok .open => return .open
    | .ok (.awaitingQuiescence _) | .ok (.withheldDecision _) => return .awaitingQuiescence
    | .ok (.settled _ decision released) =>
      syncGroupBudget
      verifyFrozenPrefix link d requireTicket
      return .settled d.receipt.successor.key d.receipt.successor.operation decision released
    | .error err =>
      throw (IO.userError s!"grouped successor settlement refused: {formatWorkError err}")
  | _ =>
    throw (IO.userError "unexpected grouped successor decision state")

private def readExistingRetirement (l : Transfer grouped) (key : Key) :
    IO (Option (String × ByteArray × Bool)) := OptionT.run do
  let answer ← OptionT.lift <| l.tx s!"SELECT COALESCE((
    SELECT concat(pr.mode, ':', encode(pr.evidence, 'hex'), ':', s.held::text)
    FROM {table}.predecessor_retirements pr
    JOIN {table}.slot_grants s
      ON (s.request_id, s.generation, s.operation) = (pr.request_id, pr.generation, pr.predecessor)
    WHERE pr.request_id = {key.request} AND pr.generation = {key.generation}), 'absent')" true
  if answer == "absent" then failure
  let [mode, evHex, heldStr] := answer.splitOn ":"
    | OptionT.lift <| throw (IO.userError "invalid predecessor retirement record")
  let evBytes ← OptionT.lift <| IO.ofExcept (PostgresSql.decodeHex "invalid predecessor retirement evidence" evHex)
  let held ← match heldStr with
    | "true" | "t" => pure true
    | "false" | "f" => pure false
    | _ => OptionT.lift <| throw (IO.userError "invalid predecessor hold flag")
  return (mode, evBytes, held)

private def confirmGrantJournalEvidence {original : JournalAuthority.Id}
    (route : Protected ε original) (g : Grant)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) :
    IO (String × ByteArray) := do
  let oldWork ← IO.ofExcept g.work
  if exact : oldWork.authority = original.val then
    let req : Prelaunch.Request :=
      ⟨oldWork.attempt, oldWork.profile, oldWork.profileBinding.toUTF8, oldWork.operation⟩
    IO.ofExcept req.validate
    let reply ← match ← route.prelaunch req with
      | .ok r => pure r.value
      | .error _ => throw (IO.userError "predecessor journal unreachable for retirement")
    let report? ← match ← observeSeal decode (.bound route exact) g.call 0 with
      | .ok r => pure r
      | .error _ => throw (IO.userError "predecessor journal seal unreadable for retirement")
    match reply, report? with
    | .created, some report | .replayed, some report =>
      unless NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.sealedUnused report do
        throw (IO.userError "predecessor fence reply lacks matching unused seal")
      return ("journal-fenced", "fenced-unused".toUTF8)
    | .occupied, some report =>
      match report.terminal.outcome with
      | .completed | .commandFailed .. =>
        unless ← quiescent report do
          throw (IO.userError "predecessor terminal seal lacks quiescence confirmation")
        let bytes := (toJson (report.terminal.reportCount,
          Sql.encodeBlob (IetsJournal.encodeTerminal report.terminal.outcome))).compress.toUTF8
        return ("journal-quiescent", bytes)
      | .prelaunchRejected _ =>
        throw (IO.userError "predecessor occupied journal has unexpected prelaunch rejection")
    | .conflict, _ =>
      throw (IO.userError "predecessor journal reported attempt conflict")
    | _, none =>
      throw (IO.userError "predecessor journal is unsealed; cannot retire without termination evidence")
  else
    throw (IO.userError "predecessor journal authority mismatch")

private def confirmJournalEvidence {original : JournalAuthority.Id}
    (route : Protected ε original) (d : Discovery)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) :
    IO (String × ByteArray) :=
  confirmGrantJournalEvidence route d.receipt.original decode quiescent

private def commitRetirementAt (l : Transfer grouped) (key : Key) (pred succ : UInt64)
    (frontier : Nat) (mode : String) (evidenceBytes : ByteArray) : IO Bool := do
  let parent := PostgresSql.parentKey key
  let evSql := blob evidenceBytes
  let answer ← l.tx s!"{ResourceReservedPostgres.lock}
    DO $retire_pred$ BEGIN
      PERFORM FROM {table}.recoverable_requests
        WHERE {parent} AND winning_operation = {succ} FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'predecessor is not superseded by the grouped successor';
      END IF;
      PERFORM FROM {table}.report_successors
        WHERE {parent} AND predecessor = {pred} AND successor = {succ};
      IF NOT FOUND THEN
        RAISE EXCEPTION 'missing grouped successor transfer for predecessor retirement';
      END IF;
      PERFORM FROM {table}.report_cursor
        WHERE {parent} AND operation = {pred} AND frontier = {frontier}
          AND total IS NULL AND outcome IS NULL AND pending IS NULL FOR SHARE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'frozen predecessor prefix changed';
      END IF;
      INSERT INTO {table}.predecessor_retirements (request_id, generation, predecessor, successor, mode, evidence)
        VALUES ({key.request}, {key.generation}, {pred}, {succ}, {PostgresSql.sqlUtf8Text mode}, {evSql})
        ON CONFLICT (request_id, generation) DO NOTHING;
      IF NOT EXISTS (SELECT 1 FROM {table}.predecessor_retirements
          WHERE {parent} AND predecessor = {pred} AND successor = {succ}
            AND mode = {PostgresSql.sqlUtf8Text mode} AND evidence = {evSql}) THEN
        RAISE EXCEPTION 'conflicting predecessor retirement evidence';
      END IF;
    END $retire_pred$;
    WITH released AS (
      UPDATE {table}.slot_grants SET held = false
      WHERE {parent} AND operation = {pred} AND held
      RETURNING 1)
    SELECT count(*)::text FROM released" false
  match answer with
  | "0" => return false
  | "1" => return true
  | _ => throw (IO.userError "invalid predecessor retirement release count")

private def commitRetirement (l : Transfer grouped) (d : Discovery)
    (mode : String) (evidenceBytes : ByteArray) : IO Bool :=
  commitRetirementAt l d.receipt.original.call.key d.receipt.original.call.operation
    d.receipt.successor.operation d.intent.frontier mode evidenceBytes

/-- Retire a superseded assignment-0 grouped predecessor evaluation using
authoritative journal quiescence/fence evidence or explicit external
termination evidence. Never releases on RPC timeout, never modifies the
frozen predecessor prefix, and never touches the successor ticket or child. -/
public def retirePredecessorGroup (l : GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original target : JournalAuthority.Id}
    (source : Option (Protected ε original))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray) (ev : PredecessorEvidence)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO PredecessorResult := do
  let link ← verifiedGroup l
  let some d ← discover link scope placement original target token
    | throw (IO.userError "missing grouped successor transfer")
  let some winner := d.decision.winner | throw (IO.userError "missing grouped successor winner")
  unless winner.row.assignment == 1 && winner.row.call.operation == d.receipt.successor.operation do
    throw (IO.userError "cannot retire an active predecessor that has not been superseded")
  let key := d.receipt.original.call.key
  let pred := d.receipt.original.call.operation
  let syncGroupBudget : IO Unit := do
    if groupBudget.isSome then
      let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
        (fun sql _ => link.evaluator.writer sql true) link.evaluator.config.pin.identity
  -- Idempotent replay checks existing immutable retirement before contacting any producer.
  if let some (savedMode, savedBytes, stillHeld) ← readExistingRetirement link key then
    match ev with
    | .termination termEv =>
      unless savedMode == "external-termination" && savedBytes == termEv.render.toUTF8 do
        throw (IO.userError "conflicting predecessor retirement evidence")
    | .journalQuiescent =>
      unless savedMode == "journal-fenced" || savedMode == "journal-quiescent" do
        throw (IO.userError "conflicting predecessor retirement evidence")
    let released ← if stillHeld then commitRetirement link d savedMode savedBytes else pure false
    syncGroupBudget
    return ⟨key, pred, savedMode, released⟩
  let (mode, evBytes) ← match ev with
    | .termination termEv => pure ("external-termination", termEv.render.toUTF8)
    | .journalQuiescent =>
      let some route := source
        | throw (IO.userError "original evaluator route is required for journal-quiescent retirement")
      confirmJournalEvidence route d decode quiescent
  let released ← commitRetirement link d mode evBytes
  syncGroupBudget
  return ⟨key, pred, mode, released⟩

/-- Outcome of disposing an abandoned assignment-0 evaluation (H12). -/
public structure AbandonedResult where
  /-- Original parent evaluation request and generation. -/
  key : Key
  /-- Disposed assignment-0 comparison operation. -/
  operation : UInt64
  /-- Evidence mode recorded immutably in `abandoned_evaluations`. -/
  mode : String
  /-- True iff this call transitioned assignment-0's `slot_grants.held` from true to false. -/
  released : Bool

private def readExistingAbandoned (l : Transfer grouped) (key : Key) :
    IO (Option (UInt64 × String × ByteArray × Bool × String)) := OptionT.run do
  let answer ← OptionT.lift <| l.tx s!"SELECT COALESCE((
    SELECT concat(a.operation, ':', a.mode, ':', encode(a.evidence, 'hex'), ':', s.held::text, ':', r.state)
    FROM {table}.abandoned_evaluations a
    JOIN {table}.slot_grants s
      ON (s.request_id, s.generation, s.operation) = (a.request_id, a.generation, a.operation)
    JOIN {table}.recoverable_requests r
      ON (r.request_id, r.generation) = (a.request_id, a.generation)
    WHERE a.request_id = {key.request} AND a.generation = {key.generation}), 'absent')" true
  if answer == "absent" then failure
  let [opStr, mode, evHex, heldStr, reqState] := answer.splitOn ":"
    | OptionT.lift <| throw (IO.userError "invalid abandoned evaluation record")
  let op ← OptionT.lift <| Hydra.Sql.decodeUInt64 opStr
  let evBytes ← OptionT.lift <| IO.ofExcept (PostgresSql.decodeHex "invalid abandoned evaluation evidence" evHex)
  let held ← match heldStr with
    | "true" | "t" => pure true
    | "false" | "f" => pure false
    | _ => OptionT.lift <| throw (IO.userError "invalid abandoned evaluation hold flag")
  return (op, mode, evBytes, held, reqState)

private def checkEvidenceMatches (savedMode : String) (savedBytes : ByteArray)
    (ev : PredecessorEvidence) : IO Unit :=
  match ev with
  | .termination termEv =>
    unless savedMode == "external-termination" && savedBytes == termEv.render.toUTF8 do
      throw (IO.userError "conflicting retirement or disposal evidence")
  | .journalQuiescent =>
    unless savedMode == "journal-fenced" || savedMode == "journal-quiescent" do
      throw (IO.userError "conflicting retirement or disposal evidence")

private def commitAbandoned (l : Transfer grouped) (key : Key) (op : UInt64)
    (mode : String) (evidenceBytes : ByteArray) : IO Bool := do
  let parent := PostgresSql.parentKey key
  let evSql := blob evidenceBytes
  let answer ← l.tx s!"{ResourceReservedPostgres.lock}
    DO $abandon$
    DECLARE cur_state text;
    BEGIN
      SELECT state INTO cur_state FROM {table}.recoverable_requests
        WHERE {parent} AND winning_operation = {op} AND state IN ('pending', 'cancelled') FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'evaluation is not an active pending assignment-0 grant';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.report_successors WHERE {parent}) THEN
        RAISE EXCEPTION 'evaluation has a grouped successor transfer; use --retire-grouped-predecessor';
      END IF;
      IF cur_state = 'cancelled' AND NOT EXISTS (
          SELECT 1 FROM {table}.abandoned_evaluations WHERE {parent} AND operation = {op}) THEN
        RAISE EXCEPTION 'evaluation is not an active pending assignment-0 grant';
      END IF;
      INSERT INTO {table}.abandoned_evaluations (request_id, generation, operation, mode, evidence)
        VALUES ({key.request}, {key.generation}, {op}, {PostgresSql.sqlUtf8Text mode}, {evSql})
        ON CONFLICT (request_id, generation) DO NOTHING;
      IF NOT EXISTS (SELECT 1 FROM {table}.abandoned_evaluations
          WHERE {parent} AND operation = {op}
            AND mode = {PostgresSql.sqlUtf8Text mode} AND evidence = {evSql}) THEN
        RAISE EXCEPTION 'conflicting abandoned evaluation evidence';
      END IF;
      IF cur_state = 'pending' THEN
        UPDATE {table}.recoverable_requests SET state = 'cancelled'
          WHERE {parent} AND winning_operation = {op} AND state = 'pending';
        IF NOT FOUND THEN
          RAISE EXCEPTION 'failed to cancel abandoned evaluation request';
        END IF;
      END IF;
    END $abandon$;
    WITH released AS (
      UPDATE {table}.slot_grants SET held = false
      WHERE {parent} AND operation = {op} AND held
      RETURNING 1)
    SELECT count(*)::text FROM released" false
  match answer with
  | "0" => return false
  | "1" => return true
  | _ => throw (IO.userError "invalid abandoned evaluation release count")

/-- Dispose an abandoned assignment-0 evaluation (including `selected`/1002 even
when no `report_successors` row exists). Requires either authoritative journal
fence/quiescence evidence or explicit external termination evidence. Never
releases on RPC timeout, never modifies `report_cursor`, `report_rows`, or any
committed child row, transitions `recoverable_requests.state` to `'cancelled'`
(never `'succeeded'`), and replays idempotently. -/
public def disposeAbandonedPredecessor (l : GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original : JournalAuthority.Id}
    (source : Option (Protected ε original))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray) (ev : PredecessorEvidence)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO AbandonedResult := do
  let link ← verifiedGroup l
  let trigger ← Reconcile.groupTrigger link scope token placement
  let g ← Reconcile.originalGrant link trigger original placement.claimant
  installAbandoned link
  let key := g.call.key
  let op := g.call.operation
  let c := link.evaluator.config
  let syncGroupBudget : IO Unit := do
    if groupBudget.isSome then
      let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
        (fun sql _ => link.evaluator.writer sql true) c.pin.identity
  let view ← ResourceReservedPostgres.Decision.read link.tx c.pin c.pool c.limits g.call
  unless view.receipt = some (.recorded (.granted 0)) do
    throw (IO.userError "missing original assignment-0 grant receipt")
  if let some (savedOp, savedMode, savedBytes, stillHeld, reqState) ← readExistingAbandoned link key then
    unless savedOp == op do
      throw (IO.userError "conflicting abandoned evaluation operation")
    checkEvidenceMatches savedMode savedBytes ev
    let released ←
      if stillHeld || reqState == "pending" then
        commitAbandoned link key op savedMode savedBytes
      else
        pure false
    syncGroupBudget
    return ⟨key, op, savedMode, released⟩
  let (mode, evBytes) ← match ev with
    | .termination termEv => pure ("external-termination", termEv.render.toUTF8)
    | .journalQuiescent =>
      let some route := source
        | throw (IO.userError "original evaluator route is required for journal-fenced disposal")
      confirmGrantJournalEvidence route g decode quiescent
  let released ← commitAbandoned link key op mode evBytes
  syncGroupBudget
  return ⟨key, op, mode, released⟩

/-- Outcome of fenced takeover routing for a grouped evaluation (H12). -/
public structure TakeoverResult where
  /-- Original parent evaluation request and generation. -/
  key : Key
  /-- Retired assignment-0 predecessor operation. -/
  predecessor : UInt64
  /-- Reserved assignment-1 successor operation on the replacement authority. -/
  successor : UInt64
  /-- Frozen cursor frontier (0 when absent/fresh/begun). -/
  frontier : Nat
  /-- True iff this call seeded an absent `report_cursor` row at frontier 0. -/
  seededCursor : Bool
  /-- True iff this call reserved a new assignment-1 successor transfer. -/
  reserved : Bool
  /-- True iff this call transitioned assignment-0's `slot_grants.held` from true to false. -/
  releasedPredecessor : Bool
  /-- Retirement evidence mode recorded immutably in `predecessor_retirements`. -/
  mode : String

private def readTakeoverPage (link : Transfer grouped) (g : Grant) (frontier : Nat) : IO Page := do
  let work ← IO.ofExcept g.work
  unless frontier ≤ 256 do
    throw (IO.userError "takeover predecessor frontier exceeds bound 256")
  if frontier == 0 then
    return ⟨work.attempt, work.source, 0, #[], none⟩
  let sql ← IO.ofExcept (statement (checkpoint link) g 0 frontier)
  let saved ← IO.ofExcept (parse (← link.tx sql true))
  unless saved.position = ⟨frontier, none⟩ && saved.rows.length == frontier do
    throw (IO.userError "changed or sealed predecessor prefix during takeover")
  let rows ← saved.rows.mapM fun (ordinal, bytes) =>
    return (⟨ordinal, ← IO.ofExcept (IetsJournal.decodeReport bytes)⟩ : Journal.ReportAt _)
  let r : Range := ⟨⟨0, none⟩, ⟨work.attempt, work.source, 0, rows.toArray, none⟩⟩
  unless r.valid work ∧ r.rows = saved.rows ∧ r.page.reports.size = frontier do
    throw (IO.userError "invalid predecessor report rows during takeover")
  unless ∀ row ∈ r.page.reports, row.report.1.name ≠ link.rule.name do
    throw (IO.userError "cannot take over a selected predecessor prefix; use --dispose-abandoned-evaluation")
  return r.page

private def readCursorForTakeover (link : Transfer grouped) (g : Grant) : IO (Bool × Nat) := do
  let parent := PostgresSql.parentKey g.call.key
  let answer ← link.tx s!"SELECT COALESCE((
    SELECT CASE
      WHEN c.total IS NOT NULL OR c.outcome IS NOT NULL THEN 'sealed'
      WHEN c.pending IS NOT NULL THEN 'pending'
      WHEN c.frontier BETWEEN 0 AND 256 THEN concat('open:', c.frontier::text)
      ELSE 'invalid' END
    FROM {table}.report_cursor c
    WHERE {parent} AND c.operation = {g.call.operation}), 'absent')" true
  if answer == "absent" then
    return (true, 0)
  else if answer == "sealed" then
    throw (IO.userError "cannot take over a sealed predecessor cursor")
  else if answer == "pending" then
    throw (IO.userError "predecessor cursor has a pending selection ticket; run --recover-selection first")
  else if answer.startsWith "open:" then
    let frontier ← Hydra.Sql.parseNatIO "invalid takeover cursor frontier" ((answer.drop "open:".length).toString)
    unless frontier ≤ 256 do
      throw (IO.userError "takeover cursor frontier exceeds bound 256")
    return (false, frontier)
  else
    throw (IO.userError "invalid predecessor cursor state for takeover")

private def deriveTakeoverSuccessor (link : Transfer grouped) (scope : String) (token : ByteArray)
    (call : GrantCall) (target : JournalAuthority.Id) (frontier : Nat) : IO (UInt64 × ByteArray) := do
  let seed := (toJson ("auto-successor-v1", link.evaluator.config.pin.identity, scope,
    Sql.encodeBlob token, call.key.request, call.key.generation, call.operation, target.val)).compress
  let answer ← link.tx s!"SELECT concat(
      (SELECT COALESCE(max(g.operation), {call.operation}) + 1
        FROM {table}.recoverable_grants g
        WHERE g.request_id = {call.key.request} AND g.generation = {call.key.generation}), ':',
      encode(sha256({PostgresSql.sqlUtf8Bytes seed} || {frontier}::text::bytea), 'hex'))" true
  let [nextOpStr, tokHex] := answer.splitOn ":"
    | throw (IO.userError "invalid takeover successor derivation")
  let nextOp ← Hydra.Sql.decodeUInt64 nextOpStr
  let tok ← Hydra.Sql.decodeBlobIO "invalid deterministic takeover token" tokHex
  unless tok.size == 32 do
    throw (IO.userError "expected 32-byte deterministic takeover token")
  return (nextOp, tok)

/-- Fenced takeover routing for a grouped evaluation in an **unselected**
state: `fresh` (no cursor), `begun` (durable attempt, no cursor), or open
`0 ≤ frontier ≤ 256` with no report matching `link.rule.name` and no existing
delivered child. Already-selected evaluations must use
`--dispose-abandoned-evaluation`. Requires explicit journal fence/quiescence or
external termination evidence; never runs on bare RPC timeout. Atomically
seeds an absent `report_cursor` at frontier 0, reserves an assignment-1
successor on the replacement authority using the deterministic token scheme
matching `AutoRoute.openPrefix`, records `report_successors`, retires assignment
0 in `predecessor_retirements`, and releases assignment 0's hold in one
transaction (excluding assignment 0's own hold from the replacement capacity
check so a saturated 4-unit lane can advance). Idempotent on replay after
verifying the saved transfer matches the requested replacement authority. -/
public def fenceAndRouteSuccessor (l : GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original target : JournalAuthority.Id}
    (source : Option (Protected ε original))
    (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray) (ev : PredecessorEvidence)
    (mkRender : Option (Array ResourceReservation.Limit → Render) := none)
    (groupBudget : Option GroupEvaluationBudget.Policy := none)
    (groupService : Option Hydra.Sql.Postgres.Service := none) : IO TakeoverResult := do
  let link ← verifiedGroup l
  unless original.val != target.val && replacement.claimant == placement.claimant do
    throw (IO.userError "invalid replacement authority for takeover")
  let trigger ← Reconcile.groupTrigger link scope token placement
  let g ← Reconcile.originalGrant link trigger original placement.claimant
  installRetirement link
  let key := g.call.key
  let pred := g.call.operation
  let parent := PostgresSql.parentKey key
  let syncGroupBudget : IO Unit := do
    if groupBudget.isSome then
      let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
      discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session
        (fun sql _ => link.evaluator.writer sql true) link.evaluator.config.pin.identity
  -- Idempotent replay: verify the saved transfer and requested replacement
  -- authority before checking or committing predecessor retirement.
  let existingSucc ← link.tx s!"SELECT COALESCE((
    SELECT concat(predecessor, ':', successor) FROM {table}.report_successors WHERE {parent}), 'absent')" true
  if existingSucc != "absent" then
    let [savedPredStr, savedSuccStr] := existingSucc.splitOn ":"
      | throw (IO.userError "invalid existing successor transfer record")
    let savedPred ← Hydra.Sql.decodeUInt64 savedPredStr
    let savedSucc ← Hydra.Sql.decodeUInt64 savedSuccStr
    unless savedPred == pred do
      throw (IO.userError "existing successor transfer references a different predecessor")
    let some discovered ← Successor.discoverWith link scope placement original target token mkRender
      | throw (IO.userError "missing or mismatched existing successor transfer")
    unless discovered.receipt.original.call.operation == pred &&
        discovered.receipt.successor.operation == savedSucc &&
        discovered.producer.authority == target.val do
      throw (IO.userError "existing successor transfer does not match requested replacement authority")
    let (_, frontier) ← readCursorForTakeover link g
    if let some (savedMode, savedBytes, stillHeld) ← readExistingRetirement link key then
      checkEvidenceMatches savedMode savedBytes ev
      let released ← if stillHeld then commitRetirementAt link key pred savedSucc frontier savedMode savedBytes else pure false
      syncGroupBudget
      return ⟨key, pred, savedSucc, frontier, false, false, released, savedMode⟩
    let (mode, evBytes) ← match ev with
      | .termination termEv => pure ("external-termination", termEv.render.toUTF8)
      | .journalQuiescent =>
        let some route := source
          | throw (IO.userError "original evaluator route is required for journal-fenced takeover")
        confirmGrantJournalEvidence route g decode quiescent
    let released ← commitRetirementAt link key pred savedSucc frontier mode evBytes
    syncGroupBudget
    return ⟨key, pred, savedSucc, frontier, false, false, released, mode⟩
  let hasAbandoned ← link.tx s!"SELECT to_regclass('{table}.abandoned_evaluations') IS NOT NULL" true
  if hasAbandoned == "t" then
    let abandonedExists ← link.tx s!"SELECT EXISTS (
      SELECT 1 FROM {table}.abandoned_evaluations WHERE {parent})" true
    if abandonedExists == "t" then
      throw (IO.userError "evaluation was already disposed in abandoned_evaluations")
  let (_, frontier) ← readCursorForTakeover link g
  let page ← readTakeoverPage link g frontier
  let origWork ← IO.ofExcept g.work
  unless (← ManagedWarm.inventory link origWork).isEmpty do
    throw (IO.userError "existing predecessor child; use --dispose-abandoned-evaluation")
  let (nextOp, nextToken) ← deriveTakeoverSuccessor link scope token g.call target frontier
  let intent : Intent := ⟨trigger, original, frontier, 1, nextOp, nextToken⟩
  let (nextWork, nextCall) ← IO.ofExcept (candidate intent g target)
  let .unknown ← replacement.reader.reader.readPage nextWork.attempt 0 1
    | throw (IO.userError "takeover successor attempt already used on replacement")
  let (retireMode, retireEvBytes) ← match ev with
    | .termination termEv => pure ("external-termination", termEv.render.toUTF8)
    | .journalQuiescent =>
      let some route := source
        | throw (IO.userError "original evaluator route is required for journal-fenced takeover")
      confirmGrantJournalEvidence route g decode quiescent
  let guard ← IO.ofExcept (exact link.policy g)
  let receipt : Receipt := ⟨g, page, nextCall⟩
  let transferEvSql := evidence link intent receipt
  let retireEvSql := blob retireEvBytes
  let rowBlobs := page.reports.toList.map fun row => blob row.report.2.toUTF8
  let c := link.evaluator.config
  let limits ← ResourceReservedPostgres.ordered c.pool c.limits
  let demand ← IO.ofExcept (ResourceReservedPostgres.charges limits nextCall.request.descriptor)
  let quota := ResourceReservedPostgres.vector (limits.map fun lim => toString lim.maximum)
  let nextDescSql := blob nextCall.request.descriptor.toUTF8
  let lro : Hydra.Sql.Postgres.Transaction := fun sql _ => link.evaluator.writer sql true
  let predGid := GroupEvaluationBudget.Postgres.grantId c.pin.identity g.call
  let succGid := GroupEvaluationBudget.Postgres.grantId c.pin.identity nextCall
  let stageToken? ← match groupBudget with
    | none => pure none
    | some policy =>
      let gSvc ← GroupEvaluationBudget.Postgres.requireService groupService
      let tok ← Hydra.Hex.randomHex 32
      discard <| GroupEvaluationBudget.Postgres.reconcileLane gSvc.session lro c.pin.identity
      let gd ← IO.ofExcept (GroupEvaluationBudget.Postgres.grantDemand nextCall)
      let staged ← GroupEvaluationBudget.Postgres.beginTakeoverSwap gSvc.session policy predGid succGid 1
        nextCall.request.claimant gd tok
      unless staged do
        throw (IO.userError "group evaluation budget saturated for takeover swap")
      pure (some (gSvc, policy, gd, tok))
  let seededReply ← try
    link.tx s!"{ResourceReservedPostgres.lock}
    DO $takeover$
    DECLARE
      demand bigint[] := {demand};
      quota bigint[] := {quota};
      res text;
      seeded boolean := false;
      abandoned_hit boolean := false;
    BEGIN
      PERFORM FROM {table}.recoverable_requests
        WHERE {parent} AND state = 'pending' AND winning_operation = {pred} FOR UPDATE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'predecessor is not the active pending operation';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.report_successors WHERE {parent}) THEN
        RAISE EXCEPTION 'grouped successor transfer already exists';
      END IF;
      IF to_regclass('{table}.abandoned_evaluations') IS NOT NULL THEN
        EXECUTE format('SELECT EXISTS (SELECT 1 FROM %I.abandoned_evaluations WHERE request_id = %s AND generation = %s)',
          '{table}', {key.request}, {key.generation}) INTO abandoned_hit;
        IF abandoned_hit THEN
          RAISE EXCEPTION 'evaluation was already disposed in abandoned_evaluations';
        END IF;
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.recoverable_grants WHERE {parent} AND operation = {nextOp}) THEN
        RAISE EXCEPTION 'takeover successor operation already allocated';
      END IF;
      IF NOT ({guard}) THEN
        RAISE EXCEPTION 'changed evaluator policy or original grant';
      END IF;
      IF NOT EXISTS (SELECT 1 FROM {table}.slot_grants WHERE {parent} AND operation = {pred} AND held) THEN
        RAISE EXCEPTION 'predecessor hold is not active';
      END IF;
      IF NOT EXISTS (SELECT 1 FROM {table}.report_cursor WHERE {parent} AND operation = {pred}) THEN
        INSERT INTO {table}.report_cursor (request_id, generation, operation)
          VALUES ({key.request}, {key.generation}, {pred});
        seeded := true;
      END IF;
      IF NOT EXISTS (SELECT 1 FROM {table}.report_cursor
          WHERE {parent} AND operation = {pred} AND frontier = {frontier}
            AND total IS NULL AND outcome IS NULL AND pending IS NULL)
        OR ARRAY(SELECT report FROM {table}.report_rows
            WHERE {parent} AND operation = {pred} ORDER BY ordinal)
          <> ARRAY[{String.intercalate "," rowBlobs}]::bytea[] THEN
        RAISE EXCEPTION 'changed or sealed predecessor cursor or prefix';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.report_rows
          WHERE {parent} AND operation = {pred}
            AND name = {PostgresSql.sqlUtf8Bytes (Lean.toJson link.rule.name).compress}) THEN
        RAISE EXCEPTION 'cannot take over a selected predecessor prefix; use --dispose-abandoned-evaluation';
      END IF;
      IF EXISTS (SELECT 1 FROM generate_subscripts(quota, 1) AS i
          WHERE demand[i] > quota[i] - (
            SELECT COALESCE(sum(s.charges[i]), 0) FROM {table}.slot_grants s
            WHERE s.held AND NOT (s.request_id = {key.request} AND s.generation = {key.generation} AND s.operation = {pred})
          )) THEN
        RAISE EXCEPTION 'insufficient replacement capacity after predecessor release';
      END IF;
      UPDATE {table}.slot_grants SET held = false
        WHERE {parent} AND operation = {pred} AND held;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'failed to release predecessor hold during takeover';
      END IF;
      res := {table}.record_grant_request({key.request}, {key.generation}, {nextOp},
        {nextCall.request.claimant}, '0', {nextDescSql});
      IF res IS DISTINCT FROM '1' THEN
        RAISE EXCEPTION 'unexpected takeover successor assignment: %', res;
      END IF;
      INSERT INTO {table}.slot_grants (request_id, generation, operation, held, charges)
        VALUES ({key.request}, {key.generation}, {nextOp}, true, demand);
      INSERT INTO {table}.report_successors (request_id, generation, predecessor, successor, evidence)
        VALUES ({key.request}, {key.generation}, {pred}, {nextOp}, {transferEvSql});
      INSERT INTO {table}.predecessor_retirements (request_id, generation, predecessor, successor, mode, evidence)
        VALUES ({key.request}, {key.generation}, {pred}, {nextOp}, {PostgresSql.sqlUtf8Text retireMode}, {retireEvSql});
      IF NOT EXISTS (SELECT 1 FROM {table}.recoverable_requests WHERE {parent} AND state = 'pending' AND winning_operation = {nextOp})
        OR NOT EXISTS (SELECT 1 FROM {table}.recoverable_grants WHERE {parent} AND operation = {nextOp} AND assignment = 1)
        OR NOT EXISTS (SELECT 1 FROM {table}.slot_grants WHERE {parent} AND operation = {nextOp} AND held)
        OR NOT EXISTS (SELECT 1 FROM {table}.slot_grants WHERE {parent} AND operation = {pred} AND NOT held)
        OR NOT EXISTS (SELECT 1 FROM {table}.report_successors WHERE {parent} AND predecessor = {pred} AND successor = {nextOp})
        OR NOT EXISTS (SELECT 1 FROM {table}.predecessor_retirements WHERE {parent} AND predecessor = {pred} AND successor = {nextOp}) THEN
        RAISE EXCEPTION 'incomplete takeover commit verification';
      END IF;
      PERFORM set_config('hydra.takeover_seeded', seeded::text, true);
    END $takeover$;
    SELECT current_setting('hydra.takeover_seeded')" false
  catch err =>
    if let some (gSvc, _, _, tok) := stageToken? then
      discard <| (GroupEvaluationBudget.Postgres.cancelTakeoverSwap gSvc.session lro predGid succGid tok).toBaseIO
    throw err
  if let some (gSvc, policy, groupDemand, _) := stageToken? then
    GroupEvaluationBudget.Postgres.completeTakeoverSwapWith gSvc.session policy predGid succGid 1
      nextCall.request.claimant groupDemand
  let seeded ← match seededReply with
    | "true" | "t" => pure true
    | "false" | "f" => pure false
    | _ => throw (IO.userError "invalid takeover cursor seed confirmation")
  return ⟨key, pred, nextOp, frontier, seeded, true, true, retireMode⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement
