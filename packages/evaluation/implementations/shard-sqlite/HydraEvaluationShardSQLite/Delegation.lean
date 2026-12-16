module

public import HydraEvaluationShardSQLite.Registry
import all HydraEvaluationShardSQLite.Registry
import HydraSqlSQLite.Client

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
  | #[op, request, reply, .null, .null] =>
    let operation ← IO.ofExcept (fromJson? op)
    let command ← IO.ofExcept (fromJson? request)
    return .command operation command (← receipt command (← IO.ofExcept reply.getStr?))
  | #[.null, .null, .null, submitted, canonical] =>
    return .report (← IO.ofExcept (fromJson? submitted)) (← IO.ofExcept (fromJson? canonical))
  | _ => throw (IO.userError "incomplete shard history entry")

private def eligible (pin : Ledger.Roster) (report : Report) : Bool :=
  decide (report.parent = pin.parent ∧ (report.shard, report.assignment.worker) ∈ pin.members)

/-- Check the returned parent and every decoded worker, including physical
reports of superseded producers. This cannot detect a missing suffix. -/
public def Checkpoint.permitted (view : Checkpoint) (pin : Ledger.Roster) : Bool :=
  decide (view.frontier.parent = pin.parent) &&
    view.frontier.entries.all (fun entry =>
      entry.worker.all fun worker => decide ((entry.obligation.id, worker) ∈ pin.members)) &&
    view.canonical.all (eligible pin) &&
    view.history.all (fun
      | .command _ cmd _ => pin.admits cmd
      | .report submitted canonical => eligible pin submitted && eligible pin canonical)

private def load (executable database : System.FilePath) (roster : Ledger.Roster) :
    IO Checkpoint := do
  let key := roster.parent.id
  let line ← Hydra.Sql.SQLite.query executable database s!"
    SELECT json_array(json(({snapshotSql key})), json(({reportInventorySql key})), json((
      SELECT json_group_array(json_array(
        json(CAST(h.operation AS TEXT)), json(CAST(r.request AS TEXT)), r.result,
        json(CAST(h.report AS TEXT)), json(CAST(c.report AS TEXT))) ORDER BY h.sequence)
      FROM hydra_shard_history AS h
      LEFT JOIN hydra_shard_receipts AS r ON r.parent = h.parent AND r.operation = h.operation
      LEFT JOIN hydra_shard_reports AS c ON c.parent = h.parent AND c.name = h.name
      WHERE h.parent = {blob key})))
    WHERE {matchesRoster key (some roster)};"
  if line.isEmpty then throw (IO.userError "missing or different shard roster")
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
  let view ← load executable database roster
  unless view.permitted roster do throw (IO.userError "shard checkpoint outside the configured roster")
  return view

end Hydra.Controller.ShardAuthority.SQLite
