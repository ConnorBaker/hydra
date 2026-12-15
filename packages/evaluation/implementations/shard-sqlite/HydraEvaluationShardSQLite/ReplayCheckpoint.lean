module

public import HydraEvaluationShards.ShardAuthority.JournalBinding
public import HydraEvaluationShardSQLite.Registry
import HydraSqlSQLite.Client

/-! Durably verify bounded portions of a settled producer's journal. The
reader serves immutable pages from the provisioned authority. The ledger
retires a shard before verification, freezing its accepted physical reports. -/

namespace Hydra.Controller.ShardAuthority.ReplayCheckpoint

open Lean (ToJson)
open Hydra.Evaluator.Journal (Attempt Reader Page)
open Hydra.Sql.SQLite (absoluteDatabasePath query)
open SQLite (Parent Obligation Assignment Command Report blob decode)

/-- Exact retention and interpretation of the original child. -/
public structure Request where
  /-- The accepted parent and its immutable inputs. -/
  parent : Parent
  /-- The scope installed at assignment. -/
  obligation : Obligation
  /-- The worker field binds the authority, attempt, and source. -/
  assignment : Assignment
  /-- The retained operation retiring this exact scope and assignment. -/
  settlement : Command
  /-- Version of the per-row and terminal interpretation fixed for this parent. -/
  policy : String
  deriving DecidableEq, ToJson

/-- Monotone verification progress under a known terminal count. -/
public structure Progress where
  /-- First ordinal still to verify. -/
  next : Nat
  /-- The immutably retained exclusive report bound. -/
  count : Nat
  deriving DecidableEq, Repr

/-- The only way to obtain a verified checkpoint is to drain its exact rows
through the authority's compare-and-advance operation. -/
public structure Verified where
  private mk ::
  /-- The same request under which every physical row was checked. -/
  request : Request
  /-- The number of physical rows verified from the assigned journal. -/
  count : Nat
  /-- The reconciled physical positives retained by this exact ledger. -/
  positives : Array Report

/-- A resource stop retains progress. Any incompatible observation leaves the
request open and supplies no verification witness. -/
public inductive Result where
  | paused (progress : Progress)
  | unavailable
  | verified (evidence : Verified)

/-- A local SQLite checkpoint store. -/
public structure Store where
  private mk ::
  private executable : System.FilePath
  private database : System.FilePath

private structure Bound where
  request : Request
  count : Nat
  marker : String
  deriving ToJson

private def schema : String := r#"
CREATE TABLE IF NOT EXISTS hydra_shard_replay_checkpoints (
  parent BLOB NOT NULL,
  shard BLOB NOT NULL,
  binding BLOB NOT NULL,
  next TEXT NOT NULL,
  PRIMARY KEY (parent, shard),
  FOREIGN KEY (parent, shard) REFERENCES hydra_shard_obligations(parent, shard)
) STRICT;
CREATE INDEX IF NOT EXISTS hydra_shard_replay_ordinals ON hydra_shard_report_receipts
  (parent, shard, epoch, worker, length(ordinal), ordinal);"#

/-- Add checkpoint storage to the existing shard registry. -/
public def openSQLite (executable database : System.FilePath) : IO Store := do
  let database ← absoluteDatabasePath database
  discard <| query executable database schema
  return ⟨executable, database⟩

private def atRequest (request : Request) : String :=
  s!"parent = {blob request.parent.id} AND shard = {blob request.obligation.id}"

private def atAssignment (request : Request) : String :=
  s!"{atRequest request} AND epoch = '{request.assignment.epoch}' AND worker = {blob request.assignment.worker}"

private def ordinalKey (bound : Nat) : String := s!"({(toString bound).length}, '{bound}')"

private def stagePositives (positives : Array Report) : String :=
  let values := String.intercalate "," <| positives.toList.map fun report =>
    s!"('{report.ordinal}', {blob report}, {blob report.fact})"
  "CREATE TEMP TABLE replay_positive (ordinal TEXT PRIMARY KEY, report BLOB, fact BLOB);" ++
    (if values.isEmpty then "" else s!"INSERT INTO replay_positive VALUES {values};")

private def stagePage (request : Request) (start next : Nat) (positives : Array Report) : String :=
  let parent := blob request.parent.id
  let shard := blob request.obligation.id
  -- Use the full receipt key for the probe. SQLite may scan all assignment
  -- receipts for an interval ordered by the length of the decimal ordinal.
  let positions :=
    if start == next then "0"
    else if start + 1 == next then s!"r.ordinal = '{start}'"
    else s!"(length(r.ordinal), r.ordinal) >= {ordinalKey start}
        AND (length(r.ordinal), r.ordinal) < {ordinalKey next}"
  s!"
    {stagePositives positives}
    CREATE TEMP TABLE page_ledger AS
      SELECT r.ordinal, r.report, c.fact FROM hydra_shard_report_receipts AS r
      JOIN hydra_shard_reports AS c ON c.parent = r.parent AND c.name = r.name
      WHERE r.parent = {parent} AND r.shard = {shard}
        AND r.epoch = '{request.assignment.epoch}' AND r.worker = {blob request.assignment.worker}
        AND {positions};"

private def matchesLedger : String :=
  "NOT EXISTS (SELECT ordinal, report, fact FROM page_ledger EXCEPT SELECT * FROM replay_positive)
      AND NOT EXISTS (SELECT * FROM replay_positive EXCEPT SELECT ordinal, report, fact FROM page_ledger)"

-- The reader may return a different first row even under the same binding
-- and terminal. Reconcile that observation before reusing any progress,
-- including a completed checkpoint that will not read a further page.
private def load (store : Store) (binding : Bound) (probe : Array Report) : IO (Option Nat) := do
  let result ← query store.executable store.database s!"
    BEGIN;
    {stagePage binding.request 0 (min 1 binding.count) probe}
    SELECT CASE WHEN {matchesLedger} THEN COALESCE((
      SELECT CASE WHEN binding = {blob binding} THEN next ELSE 'mismatch' END
      FROM hydra_shard_replay_checkpoints WHERE {atRequest binding.request}
    ), '0') ELSE 'mismatch' END;
    COMMIT;"
  return result.toNat?

private def advance (store : Store) (binding : Bound) (start next : Nat) (positives : Array Report) :
    IO Bool := do
  let request := binding.request
  let parent := blob request.parent.id
  let shard := blob request.obligation.id
  let activeBinding := blob binding
  let original := atAssignment request
  let result ← query store.executable store.database s!"
    BEGIN IMMEDIATE;
    {stagePage request start next positives}
    INSERT INTO hydra_shard_replay_checkpoints (parent, shard, binding, next)
      SELECT {parent}, {shard}, {activeBinding}, '{next}'
      WHERE EXISTS (SELECT 1 FROM hydra_shard_parents
        WHERE parent = {parent} AND description = {blob request.parent})
      AND EXISTS (SELECT 1 FROM hydra_shard_obligations WHERE {original} AND scope = {blob request.obligation.scope}
        AND terminal IN (SELECT operation FROM hydra_shard_receipts
          WHERE parent = {parent} AND result = 'settled' AND request = {blob request.settlement}))
      AND NOT EXISTS (SELECT 1 FROM hydra_shard_report_receipts
        WHERE {original} AND (length(ordinal), ordinal) >= {ordinalKey binding.count})
      AND {matchesLedger}
      AND COALESCE((SELECT next FROM hydra_shard_replay_checkpoints WHERE {atRequest request}), '0') = '{start}'
      ON CONFLICT (parent, shard) DO UPDATE SET next = excluded.next
        WHERE hydra_shard_replay_checkpoints.binding = excluded.binding;
    SELECT changes();
    COMMIT;"
  return result == "1"

private def readBound (reader : Reader ByteArray Event Outcome) (attempt : Attempt) (source : ByteArray)
    (start limit : Nat) : IO (Option (Page ByteArray Event Outcome)) := do
  let .page page ← reader.readPage attempt start limit | return none
  unless page.attempt == attempt && page.source == source && page.start == start &&
      page.reports.size ≤ limit do return none
  let some terminal := page.terminal | return none
  unless start + page.reports.size ≤ terminal.reportCount &&
      (start == terminal.reportCount || !page.reports.isEmpty) do return none
  unless (page.reports.zipIdx.all fun (row, offset) => row.ordinal == start + offset) do return none
  return some page

private def checkedPositives (request : Request) (inspect : Event → Option (Option (List String × String)))
    (page : Page ByteArray Event Outcome) : Option (Array Report) := do
  let rows ← page.reports.mapM fun row => do
    let job ← inspect row.report
    return job.map fun (name, fact) => ⟨request.parent, request.obligation.id, request.assignment,
      row.ordinal, name, fact⟩
  return rows.filterMap id

private def completed (store : Store) (binding : Bound) : IO Result := do
  let answer ← query store.executable store.database s!"
    SELECT (SELECT json_group_array(json(CAST(report AS TEXT)) ORDER BY length(ordinal), ordinal)
      FROM hydra_shard_report_receipts WHERE {atAssignment binding.request})
    FROM hydra_shard_replay_checkpoints WHERE {atRequest binding.request}
      AND binding = {blob binding} AND next = '{binding.count}';"
  if answer.isEmpty then return .unavailable
  return .verified ⟨binding.request, binding.count, ← decode answer⟩

/-- Resume a settled ordinary journal with a bounded row allowance. The
projection admits each row separately, and marks rejected rows with `none`.
The trusted journal supplies a visible terminal marker at every page. A probe
at ordinal zero checks retention and reconciles the observed projection with
the frozen ledger. It cannot authenticate other rows or distinguish admissible
events with the same projection. A marker encoding must distinguish the accepted outcomes. -/
public def Store.verify (store : Store) (request : Request)
    (resolve : JournalBinding.Identity → IO (Option (Reader ByteArray Event Outcome)))
    (marker : Outcome → Option String) (inspect : Event → Option (Option (List String × String)))
    (pageLimit budget : Nat) : IO Result := do
  let .settle shard assignment .. := request.settlement | return .unavailable
  unless shard == request.obligation.id && assignment == request.assignment && 0 < pageLimit do
    return .unavailable
  let .ok identity := JournalBinding.Identity.parse request.assignment.worker | return .unavailable
  let some source := identity.source | return .unavailable
  let some reader ← resolve identity | return .unavailable
  let attempt := identity.producerAttempt
  let some initial ← readBound reader attempt source 0 1 | return .unavailable
  let some terminal := initial.terminal | return .unavailable
  let some outcome := marker terminal.outcome | return .unavailable
  let binding : Bound := ⟨request, terminal.reportCount, outcome⟩
  let some probe := checkedPositives request inspect initial | return .unavailable
  let some start ← load store binding probe | return .unavailable
  unless start ≤ binding.count do return .unavailable
  if binding.count == 0 then
    unless ← advance store binding 0 0 #[] do return .unavailable
    return ← completed store binding
  let mut next := start
  let stop := min binding.count (start + budget)
  while next < stop do
    let some page ← readBound reader attempt source next (min pageLimit (stop - next)) | return .unavailable
    let some observed := page.terminal | return .unavailable
    unless observed.reportCount == binding.count && marker observed.outcome == some binding.marker do
      return .unavailable
    let some positives := checkedPositives request inspect page | return .unavailable
    let following := next + page.reports.size
    unless ← advance store binding next following positives do return .unavailable
    next := following
  if next == binding.count then return ← completed store binding
  return .paused ⟨next, binding.count⟩

end Hydra.Controller.ShardAuthority.ReplayCheckpoint
