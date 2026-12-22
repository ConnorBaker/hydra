module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
public import HydraWorkerRecovery.TerminationEvidence
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationConsumer
import HydraCompletionPostgres.ResourceReserved
import HydraQueuePostgres.Cursor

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

open Hydra.Evaluator Hydra.Completion DurableQueue RemoteEvaluationWork
open ManagedWarm (GroupLink)
open Lean (toJson Json)
open ResourceReservedPostgres (table)

/-- Idempotently install the immutable predecessor retirement table on an
evaluator ledger that already supports `report_successors`. -/
public def installRetirement (l : GroupLink) : IO Unit := do
  let _ ← verifiedGroup l
  PostgresSql.checkReply l.tx s!"
    DO $install_retire$ BEGIN
      IF to_regclass('{table}.predecessor_retirements') IS NULL THEN
        CREATE TABLE {table}.predecessor_retirements (
          request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
          predecessor numeric(20,0) NOT NULL, successor numeric(20,0) NOT NULL,
          mode text NOT NULL CHECK (mode IN ('journal-fenced', 'journal-quiescent', 'external-termination')),
          evidence bytea NOT NULL CHECK (octet_length(evidence) BETWEEN 1 AND 4096),
          PRIMARY KEY (request_id, generation),
          FOREIGN KEY (request_id, generation) REFERENCES {table}.report_successors (request_id, generation));
      END IF;
      IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
          WHERE tgname = 'retain_predecessor_retirement'
            AND tgrelid = '{table}.predecessor_retirements'::regclass) THEN
        CREATE TRIGGER retain_predecessor_retirement BEFORE UPDATE OR DELETE OR TRUNCATE
          ON {table}.predecessor_retirements FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_successor();
      END IF;
    END $install_retire$;
    SELECT 'installed'" "installed" "unconfirmed predecessor retirement installation"

/-- Return whether the superseded assignment-0 predecessor for `key` has an
immutable retirement record and its `slot_grants.held` flag is already false. -/
public def isPredecessorRetired (l : GroupLink) (key : Key) : IO Bool := do
  let existsTable ← l.tx s!"SELECT to_regclass('{table}.predecessor_retirements') IS NOT NULL" true
  if existsTable != "t" then return false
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

private def verifyFrozenPrefix (l : GroupLink) (d : Discovery) : IO Unit := do
  let rows := d.receipt.retained.reports.toList.map fun row =>
    s!"({row.ordinal}, {blob row.report.2.toUTF8}, {blob (toJson row.report.1.name).compress.toUTF8})"
  let parent := PostgresSql.parentKey d.receipt.original.call.key
  let valuesCheck := if rows.isEmpty then "" else s!"
      AND NOT EXISTS (VALUES {String.intercalate "," rows} EXCEPT
        SELECT ordinal, report, name FROM {table}.report_rows
        WHERE {parent} AND operation = {d.receipt.original.call.operation})"
  PostgresSql.checkReply l.tx s!"SELECT 'ok'
    WHERE EXISTS (SELECT 1 FROM {table}.report_cursor
      WHERE {parent} AND operation = {d.receipt.original.call.operation}
        AND frontier = {d.intent.frontier} AND total IS NULL AND outcome IS NULL AND pending IS NULL)
      AND (SELECT count(*) FROM {table}.report_rows
        WHERE {parent} AND operation = {d.receipt.original.call.operation}) = {d.intent.frontier}{valuesCheck}
      AND EXISTS (SELECT 1 FROM {table}.successor_selection WHERE {parent})
      AND EXISTS (SELECT 1 FROM {table}.successor_delivery WHERE {parent})"
    "ok" "grouped successor frozen prefix, ticket, or delivery changed" true

/-- Settle a completed, delivered assignment-1 grouped successor evaluation
while preserving the frozen predecessor prefix, selection ticket, and single
delivered child. Never infers predecessor quiescence and never releases on an
RPC timeout. Safe to repeat after settlement or after a lost release reply. -/
public def settleSuccessorGroup (l : GroupLink) (render : Render) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original target : JournalAuthority.Id}
    (replacement : Protected ε target)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray) : IO SuccessorOutcome := do
  let link ← verifiedGroup l
  let some d ← discover link scope placement original target token
    | throw (IO.userError "missing grouped successor transfer")
  let parent := PostgresSql.parentKey d.receipt.original.call.key
  let hasTicket ← link.tx s!"SELECT CASE
    WHEN EXISTS (SELECT FROM {table}.successor_selection WHERE {parent}) THEN 'accepted'
    WHEN EXISTS (SELECT FROM {table}.successor_delivery WHERE {parent}) THEN 'orphan'
    ELSE 'absent' END" true
  unless hasTicket == "accepted" do
    throw (IO.userError "grouped successor selection ticket is required before settlement")
  discard <| Selection.repairGroup link render d.intent target replacement.claimant
  let c := link.evaluator.config
  let view ← ResourceReservedPostgres.Decision.read link.tx c.pin c.pool c.limits d.receipt.successor
  let some winner := view.winner | throw (IO.userError "missing grouped successor winner")
  unless winner.row.assignment == 1 && winner.row.call.operation == d.receipt.successor.operation do
    throw (IO.userError "grouped successor is not the winning assignment")
  let store ← ResourceReservedPostgres.reopen link.tx c.pool c.limits c.pin.identity
  match view.entry with
  | .terminal 1 _ =>
    let released ← if winner.held then store.authority.release d.receipt.successor.key 1 else pure false
    verifyFrozenPrefix link d
    return .settled d.receipt.successor.key d.receipt.successor.operation .alreadyCommitted released
  | .pending (some 1) =>
    match ← NamedCapacity.settle decode store (.bound replacement) d.receipt.successor quiescent with
    | .ok .open => return .open
    | .ok (.awaitingQuiescence _) | .ok (.withheldDecision _) => return .awaitingQuiescence
    | .ok (.settled _ decision released) =>
      verifyFrozenPrefix link d
      return .settled d.receipt.successor.key d.receipt.successor.operation decision released
    | .error _ =>
      throw (IO.userError "grouped successor settlement refused")
  | _ =>
    throw (IO.userError "unexpected grouped successor decision state")

private def readExistingRetirement (l : GroupLink) (key : Key) :
    IO (Option (String × ByteArray × Bool)) := OptionT.run do
  let existsTable ← OptionT.lift <| l.tx s!"SELECT to_regclass('{table}.predecessor_retirements') IS NOT NULL" true
  if existsTable != "t" then failure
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

private def confirmJournalEvidence {original : JournalAuthority.Id}
    (route : Protected ε original) (d : Discovery)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) :
    IO (String × ByteArray) := do
  let oldWork ← IO.ofExcept d.receipt.original.work
  if exact : oldWork.authority = original.val then
    let req : Prelaunch.Request :=
      ⟨oldWork.attempt, oldWork.profile, oldWork.profileBinding.toUTF8, oldWork.operation⟩
    IO.ofExcept req.validate
    let reply ← match ← route.prelaunch req with
      | .ok r => pure r.value
      | .error _ => throw (IO.userError "predecessor journal unreachable for retirement")
    let report? ← match ← observeSeal decode (.bound route exact) d.receipt.original.call 0 with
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

private def commitRetirement (l : GroupLink) (d : Discovery)
    (mode : String) (evidenceBytes : ByteArray) : IO Bool := do
  let key := d.receipt.original.call.key
  let pred := d.receipt.original.call.operation
  let succ := d.receipt.successor.operation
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
        WHERE {parent} AND operation = {pred} AND frontier = {d.intent.frontier}
          AND total IS NULL AND outcome IS NULL AND pending IS NULL FOR SHARE;
      IF NOT FOUND THEN
        RAISE EXCEPTION 'frozen predecessor prefix changed';
      END IF;
      INSERT INTO {table}.predecessor_retirements (request_id, generation, predecessor, successor, mode, evidence)
        VALUES ({key.request}, {key.generation}, {pred}, {succ}, convert_from({PostgresSql.sqlText mode}, 'UTF8'), {evSql})
        ON CONFLICT (request_id, generation) DO NOTHING;
      IF NOT EXISTS (SELECT 1 FROM {table}.predecessor_retirements
          WHERE {parent} AND predecessor = {pred} AND successor = {succ}
            AND mode = convert_from({PostgresSql.sqlText mode}, 'UTF8') AND evidence = {evSql}) THEN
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

/-- Retire a superseded assignment-0 grouped predecessor evaluation using
authoritative journal quiescence/fence evidence or explicit external
termination evidence. Never releases on RPC timeout, never modifies the
frozen predecessor prefix, and never touches the successor ticket or child. -/
public def retirePredecessorGroup (l : GroupLink) (scope : String)
    (placement : EvaluationEnrollment.Placement)
    {original target : JournalAuthority.Id}
    (source : Option (Protected ε original))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool)
    (token : ByteArray) (ev : PredecessorEvidence) : IO PredecessorResult := do
  let link ← verifiedGroup l
  let some d ← discover link scope placement original target token
    | throw (IO.userError "missing grouped successor transfer")
  let some winner := d.decision.winner | throw (IO.userError "missing grouped successor winner")
  unless winner.row.assignment == 1 && winner.row.call.operation == d.receipt.successor.operation do
    throw (IO.userError "cannot retire an active predecessor that has not been superseded")
  let key := d.receipt.original.call.key
  let pred := d.receipt.original.call.operation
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
    return ⟨key, pred, savedMode, released⟩
  let (mode, evBytes) ← match ev with
    | .termination termEv => pure ("external-termination", termEv.render.toUTF8)
    | .journalQuiescent =>
      let some route := source
        | throw (IO.userError "original evaluator route is required for journal-quiescent retirement")
      confirmJournalEvidence route d decode quiescent
  installRetirement link
  let released ← commitRetirement link d mode evBytes
  return ⟨key, pred, mode, released⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.Settlement
