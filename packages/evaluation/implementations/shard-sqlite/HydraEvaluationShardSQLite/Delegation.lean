module

public import HydraEvaluationShardSQLite.Registry
import all HydraEvaluationShardSQLite.Registry
import HydraSqlSQLite.Client
import Std.Data.HashSet.Basic

/-! Recover the two receipt histories in their common commit order.
A legacy parent has no such order and cannot be upgraded on read. -/

namespace Hydra.Controller.ShardAuthority.SQLite

open Lean

/-- A single SQLite statement observes the live frontier, logical
citations and the ordered command and physical report receipts. -/
public structure Checkpoint where
  /-- All retained obligations, including terminal predecessors. -/
  frontier : Snapshot
  /-- First report for each accepted job name. -/
  canonical : Array Report
  /-- First command and physical report receipts, in commit order. -/
  history : Array Ledger.Committed

private def decodeEntry (entry : Array Json) : IO Ledger.Committed := do
  match entry with
  | #[op, request, reply, .null, .null, .null] =>
    let operation ← IO.ofExcept (fromJson? op)
    let command ← IO.ofExcept (fromJson? request)
    return .command operation command (← receipt command (← IO.ofExcept reply.getStr?))
  | #[.null, .null, .null, submitted, canonical, .arr address] =>
    let report : Report ← IO.ofExcept (fromJson? submitted)
    let first : Report ← IO.ofExcept (fromJson? canonical)
    let key := #[toJson (toJson report.shard).compress, toJson (toString report.assignment.epoch),
      toJson (toJson report.assignment.worker).compress, toJson (toString report.ordinal),
      toJson (toJson report.name).compress, toJson (toJson report.fact).compress]
    unless address == key && first.name == report.name && first.fact == report.fact do
      throw (IO.userError "shard publication differs from its retained address or first answer")
    return .report report first
  | _ => throw (IO.userError "incomplete shard history entry")

private def eligible (pin : Ledger.Roster) (report : Report) : Bool :=
  decide (report.parent = pin.parent ∧ (report.shard, report.assignment.worker) ∈ pin.members)

-- Compare decoded keys as well as SQLite blobs. Refusals consume the
-- command ID. A replacement has a distinct physical key even when both
-- observations return the same canonical citation.
private inductive ReceiptKey where
  | operation (id : String)
  | publication (shard : String) (epoch : Nat) (worker : String) (ordinal : Nat)
  deriving DecidableEq, Hashable

private def receiptKey : Ledger.Committed → ReceiptKey
  | .command operation .. => .operation operation
  | .report row _ => .publication row.shard row.assignment.epoch row.assignment.worker row.ordinal

private def distinctKeys (seen : Std.HashSet ReceiptKey) : List Ledger.Committed → Bool
  | [] => true
  | row :: rest =>
    let key := receiptKey row
    if key ∈ seen then false else distinctKeys (seen.insert key) rest

-- Track only the assignment fence, never overwriting a canonical citation
-- with its replacement. A refused command has no effect on the frontier.
private abbrev Assignments := Std.HashMap String Assignment

private def updateAssignment (live : Assignments) : Ledger.Committed → Assignments
  | .command _ (.claim id ..) (.assigned a) => live.insert id a
  | .command _ (.settle id ..) .settled | .command _ (.abandon id ..) .abandoned => live.erase id
  | _ => live

private def fenced (live : Assignments) : List Ledger.Committed → Bool
  | [] => true
  | row :: rest =>
    let current := match row with
      | .report r _ => decide (live[r.shard]? = some r.assignment)
      | _ => true
    if current then fenced (updateAssignment live row) rest else false

/-- Check the returned parent and every decoded worker, including physical
reports of superseded producers. Check each submission against the last
claim still in force at that position. Reject repeated receipt keys. A prefix
can still omit a suffix if the corresponding receipts are gone too. -/
public def Checkpoint.permitted (view : Checkpoint) (pin : Ledger.Roster) : Bool :=
  decide (view.frontier.parent = pin.parent) &&
    view.frontier.entries.all (fun entry =>
      entry.worker.all fun worker => decide ((entry.obligation.id, worker) ∈ pin.members)) &&
    view.canonical.all (eligible pin) &&
    distinctKeys {} view.history.toList && fenced {} view.history.toList &&
    view.history.all (fun
      | .command _ cmd _ => pin.admits cmd
      | .report submitted canonical => eligible pin submitted && eligible pin canonical)

private def load (executable database : System.FilePath) (key table condition : String)
    (peers : String := "") : IO Checkpoint := do
  -- Each decoded history entry must join a retained receipt. Equal counts
  -- and distinct decoded keys then exclude missing or duplicated receipts.
  -- Check the first physical report for every logical name independently.
  let line ← Hydra.Sql.SQLite.query executable database s!"
    WITH {peers} history AS MATERIALIZED (
      SELECT * FROM {table} WHERE parent = {blob key}
    ), physical AS MATERIALIZED (
      SELECT * FROM hydra_shard_report_receipts WHERE parent = {blob key}
    ), firsts AS (
      SELECT name, min(sequence) AS first FROM history WHERE report IS NOT NULL GROUP BY name
    )
    SELECT json_array(json(({snapshotSql key})), json(({reportInventorySql key})), json((
      SELECT json_group_array(json_array(
        json(CAST(h.operation AS TEXT)), json(CAST(r.request AS TEXT)), r.result,
        json(CAST(h.report AS TEXT)), json(CAST(c.report AS TEXT)),
        CASE WHEN p.report IS NOT NULL THEN json_array(CAST(p.shard AS TEXT), p.epoch,
          CAST(p.worker AS TEXT), p.ordinal, CAST(p.name AS TEXT), CAST(c.fact AS TEXT)) END
        ) ORDER BY h.sequence)
      FROM history AS h
      LEFT JOIN physical AS p ON p.report = h.report AND p.name = h.name
      LEFT JOIN hydra_shard_receipts AS r ON r.parent = h.parent AND r.operation = h.operation
      LEFT JOIN hydra_shard_reports AS c ON c.parent = h.parent AND c.name = h.name
      )))
    WHERE ({condition})
      AND (SELECT count(*) FROM history) =
        (SELECT count(*) FROM hydra_shard_receipts WHERE parent = {blob key}) + (SELECT count(*) FROM physical)
      AND NOT EXISTS (
        SELECT name, report FROM hydra_shard_reports WHERE parent = {blob key}
        EXCEPT SELECT h.name, h.report FROM history h JOIN firsts f ON f.first = h.sequence
      );"
  if line.isEmpty then throw (IO.userError "different shard binding or incomplete checkpoint")
  let #[frontier, canonical, events] ← decode (α := Array Json) line
    | throw (IO.userError "invalid shard checkpoint")
  let snapshot : Snapshot ← IO.ofExcept (fromJson? frontier)
  return ⟨snapshot, ← IO.ofExcept (fromJson? canonical), ← (← IO.ofExcept events.getArr?).mapM fun entry => do
    decodeEntry (← IO.ofExcept entry.getArr?)⟩

/-- Require the exact root, policy and eligible identities in one retained
database. Join each saved command to its result and each report to its
immutable first citation. A missing pin is never an empty checkpoint. -/
public def readCheckpoint (executable database : System.FilePath) (roster : Ledger.Roster) :
    IO Checkpoint := do
  let view ← load executable database roster.parent.id "hydra_shard_history"
    (matchesRoster roster.parent.id (some roster))
  unless view.permitted roster do throw (IO.userError "duplicate, unfenced or ineligible shard receipt")
  return view

/-- The assignment left by the reported command receipts in this prefix. -/
public def assignedAt (prior : List Ledger.Committed) (shard : String) : Option Assignment :=
  (prior.foldl updateAssignment {})[shard]?

/-- Recover a static partition only when order capture began at creation.
The marker does not bind workers to authenticated journal services. -/
public def readStaticCheckpoint (executable database : System.FilePath) (parent : Parent)
    (scopes : Array Obligation) : IO Checkpoint := do
  let some canonical := initialPartition scopes | throw (IO.userError "invalid static shard partition")
  let key := blob parent.id
  let view ← load executable database parent.id "hydra_shard_static_history" s!"
    {matchesRoster parent.id none}
    AND EXISTS (SELECT 1 FROM hydra_shard_static_orders m
      JOIN hydra_shard_partitions i ON i.parent=m.parent
      JOIN hydra_shard_parents p ON p.parent=m.parent
      WHERE m.parent={key} AND i.scopes={blob canonical} AND p.description={blob parent})
    AND NOT ({peerMismatch key})"
    s!"initial_scopes(shard,scope) AS (VALUES {scopeRows canonical}),"
  unless view.frontier.matchesInitial parent canonical &&
      distinctKeys {} view.history.toList && fenced {} view.history.toList &&
      view.canonical.all (fun r => decide (r.parent = parent)) &&
      view.history.all (fun
        | .command .. => true
        | .report submitted first => decide (submitted.parent = parent ∧ first.parent = parent)) do
    throw (IO.userError "invalid static shard checkpoint")
  return view

end Hydra.Controller.ShardAuthority.SQLite
