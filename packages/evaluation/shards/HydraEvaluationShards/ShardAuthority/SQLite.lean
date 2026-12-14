module

public import Lean.Data.Json
import HydraSqlSQLite.Client
import HydraSql.Batch
import Init.Data.Array.QSort
import Init.Data.List.Sort

/-!
# SQLite authority for evaluation scopes

A parent fixes the accepted evaluation input and its initial outstanding scopes.
Each scope remains recorded under its original key. A worker claim advances its
epoch. Settlement retires the predecessor and registers its successors in the
transaction that records the operation receipt. Positive report acceptance
checks the current frontier and records the first citation for each job name.

The caller establishes worker identity and interprets input, scopes, and
certificate encodings. Coverage is an explicit observation of settlement.
-/

namespace Hydra.Controller.ShardAuthority.SQLite

open Lean
open Hydra.Sql.SQLite (query initializeStore)
open Hydra.Sql (encodeBlob)

/-- Stable identity and caller-defined scope that an evaluator must account for. -/
public structure Obligation where
  /-- Stable key within the parent. Retired keys remain assigned to their scopes. -/
  id : String
  /-- Scope in the interpreter's chosen representation. -/
  scope : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- One accepted evaluation and the exact binding in which its scope is read. -/
public structure Parent where
  /-- Stable identity supplied by the request authority. -/
  id : String
  /-- Exact encoding of the accepted input and evaluation context. -/
  input : String
  /-- The whole request scope. Dynamic registration makes this one outstanding
  obligation. A static partition installs its submitted peer scopes. -/
  root : Obligation
  deriving DecidableEq, Repr, FromJson, ToJson

/-- A nonempty initial inventory indexed by distinct obligation identifiers.
Sort by identifier so that the durable descriptor ignores presentation order. -/
public def initialPartition (scopes : Array Obligation) : Option (List Obligation) :=
  let original := scopes.toList
  if original ≠ [] ∧ (original.map Obligation.id).Nodup then
    some (original.mergeSort fun left right => decide (left.id ≤ right.id))
  else none

/-- Every accepted descriptor contains exactly the requested nonempty inventory
with distinct keys. Reordering does not change which obligations are installed. -/
public theorem initialPartition_exact {scopes : Array Obligation} {canonical : List Obligation}
    (normalized : initialPartition scopes = some canonical) :
    canonical.Perm scopes.toList ∧ (canonical.map Obligation.id).Nodup ∧ canonical ≠ [] := by
  simp only [initialPartition] at normalized
  split at normalized
  · rename_i valid
    cases normalized
    have permuted := List.mergeSort_perm scopes.toList (fun left right => decide (left.id ≤ right.id))
    refine ⟨permuted, (permuted.map Obligation.id).nodup_iff.mpr valid.2, ?_⟩
    intro empty
    rw [empty] at permuted
    exact valid.1 permuted.symm.eq_nil
  · simp at normalized

private theorem eq_of_obligation_key {scopes : List Obligation}
    (distinct : (scopes.map Obligation.id).Nodup) (a b : Obligation)
    (aMem : a ∈ scopes) (bMem : b ∈ scopes) (sameKey : a.id = b.id) : a = b := by
  induction scopes with
  | nil => simp at aMem
  | cons head tail ih =>
    have ⟨fresh, uniqueTail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp aMem with rfl | aTail <;> rcases List.mem_cons.mp bMem with rfl | bTail
    · rfl
    · exact (fresh (sameKey.symm ▸ List.mem_map_of_mem bTail)).elim
    · exact (fresh (sameKey ▸ List.mem_map_of_mem aTail)).elim
    · exact ih uniqueTail aTail bTail

/-- A permutation of the submitted peer inventory produces exactly the same
descriptor, including for invalid inputs. -/
public theorem initialPartition_perm {left right : Array Obligation}
    (permuted : left.toList.Perm right.toList) : initialPartition left = initialPartition right := by
  have sameShape : (left.toList ≠ [] ∧ (left.toList.map Obligation.id).Nodup) ↔
      (right.toList ≠ [] ∧ (right.toList.map Obligation.id).Nodup) := by
    refine and_congr (not_congr ?_) (permuted.map Obligation.id).nodup_iff
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, permuted.length_eq]
  by_cases valid : left.toList ≠ [] ∧ (left.toList.map Obligation.id).Nodup
  · simp only [initialPartition, ite_eq_left valid, ite_eq_left (sameShape.mp valid)]
    let leKey (a b : Obligation) := decide (a.id ≤ b.id)
    have sorted (scopes : List Obligation) : List.Pairwise (fun a b => leKey a b = true)
        (scopes.mergeSort leKey) := by
      apply List.pairwise_mergeSort
      · exact fun _ _ _ ab bc => decide_eq_true (Std.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      · intro a b
        simpa only [leKey, Bool.or_eq_true, decide_eq_true_eq] using (Std.le_total (a := a.id) (b := b.id))
    have leftPerm := List.mergeSort_perm left.toList leKey
    have rightPerm := List.mergeSort_perm right.toList leKey
    apply congrArg some
    refine List.Perm.eq_of_pairwise ?_ (sorted _) (sorted _) (leftPerm.trans (permuted.trans rightPerm.symm))
    intro a b aMem bMem ab ba
    exact eq_of_obligation_key valid.2 a b (leftPerm.mem_iff.mp aMem)
      (permuted.mem_iff.mpr (rightPerm.mem_iff.mp bMem))
      (Std.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba))
  · simp only [initialPartition, ite_eq_right valid, ite_eq_right ((not_congr sameShape).mp valid)]

/-- Current execution authority for one scope. Epoch zero means unassigned. -/
public structure Assignment where
  /-- Stamp incremented by each successful comparison for this obligation. -/
  epoch : Nat
  /-- Identity of the worker execution established by the calling protocol.
  For positive reports it identifies the exact producer journal, including its
  authority and attempt. -/
  worker : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Mutations compare one current scope. A settlement carries its certified
part and the exact description of every deferred successor. -/
public inductive Command where
  | claim (id : String) (expectedEpoch : Nat) (worker : String)
  | settle (id : String) (assignment : Assignment) (covered evidence : String)
      (successors : Array Obligation)
  | abandon (id : String) (assignment : Assignment)
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Classification retained for one command identity under a known parent. -/
public inductive Receipt where
  | assigned (assignment : Assignment)
  | settled
  | abandoned
  | refused
  deriving DecidableEq, Repr

/-- An exact retry recovers the historical receipt even after assignment changes. -/
public inductive Result where
  | recorded (receipt : Receipt)
  | replayed (receipt : Receipt)
  | conflict
  | unknownParent
  deriving DecidableEq, Repr

/-- A parent permanently binds its input and initial obligation inventory. -/
public inductive Registration where
  | created
  | existing
  | conflict
  deriving DecidableEq, Repr

/-- One retained scope. A terminal command preserves its historical assignment
and the evidence and successors supplied with settlement. -/
public structure Entry where
  obligation : Obligation
  predecessor : Option String
  epoch : Nat
  worker : Option String
  terminal : Option Command
  deriving DecidableEq, Repr, FromJson

/-- A committed observation of one parent's complete retained inventory. -/
public structure Snapshot where
  parent : Parent
  entries : Array Entry
  deriving DecidableEq, Repr, FromJson

/-- One positive observation from the exact journal bound to a child assignment.
The worker identity in the assignment names that journal within the scope. -/
public structure Report where
  /-- The immutable parent and evaluation input cited by the report. -/
  parent : Parent
  /-- The original obligation owned by the producing child. -/
  shard : String
  /-- The assignment to which the immutable producer journal belongs. -/
  assignment : Assignment
  /-- The committed position in the producer's journal. -/
  ordinal : Nat
  /-- The segmented logical job name within the parent. -/
  name : List String
  /-- The positive answer normalized under the parent's policy. -/
  fact : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- An accepted compatible answer always recovers the first citation. -/
public inductive ReportResult where
  | recorded (canonical : Report)
  | replayed (canonical : Report)
  | conflict
  | unauthorized
  deriving DecidableEq, Repr

/-- Verify that the exact journal committed this answer at the cited ordinal,
under the parent's bound input, and that the name belongs to the obligation.
Bind the producer's effective input context and artifact origin and use the
policy's canonical encoding of the positive answer. A failed read raises an
I/O error. The transaction independently checks the assignment. -/
public abbrev CheckReport := (original : Obligation) → Report → IO Bool

/-- Check the proposed certificate and scope conservation in the immutable
input and original scope under the stated assignment. This observation can
be computed before the write. The transaction compares that assignment with
the live record. A definitive rejection can become a durable refusal. An
unavailable verification should raise an I/O error. -/
public abbrev CheckSettlement :=
  (parent : Parent) → (original : Obligation) → (assignment : Assignment) → (covered evidence : String) →
    (successors : Array Obligation) → IO Bool

/-- Callable authority for one persistent ledger. Effects can commit even when
an I/O error leaves their acknowledgement unobserved. Recover using the exact
original operation and command. -/
public structure Registry where
  /-- Bind the parent and install its root obligation in one commit. -/
  ensure : Parent → IO Registration
  /-- Bind the parent and install a nonempty, distinct-key initial partition
  in one commit. The caller establishes that the scopes partition the whole
  request. Exact retries recover the binding even after the frontier changes. -/
  ensurePartition : Parent → Array Obligation → IO Registration
  /-- Submit or recover the command at this parent-scoped operation identity. -/
  submit : (parent operation : String) → Command → IO Result
  /-- Observe all retained obligations and their outcomes in one statement. -/
  snapshot : (parent : String) → IO (Option Snapshot)
  /-- Accept a fresh report under its exact current assignment, or read its historical receipt. -/
  acceptReport : Report → IO ReportResult
  /-- Observe the immutable first citation for each accepted positive name. -/
  reports : (parent : String) → IO (Option (Array Report))

private def schema : String := r#"
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_shard_parents (
  parent BLOB PRIMARY KEY NOT NULL,
  description BLOB NOT NULL
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_partitions (
  parent BLOB PRIMARY KEY NOT NULL REFERENCES hydra_shard_parents(parent),
  scopes BLOB NOT NULL
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_receipts (
  parent BLOB NOT NULL REFERENCES hydra_shard_parents(parent),
  operation BLOB NOT NULL,
  request BLOB NOT NULL,
  result TEXT NOT NULL CHECK (result IN ('assigned', 'settled', 'abandoned', 'refused')),
  PRIMARY KEY (parent, operation)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_obligations (
  parent BLOB NOT NULL REFERENCES hydra_shard_parents(parent),
  shard BLOB NOT NULL,
  scope BLOB NOT NULL,
  predecessor BLOB,
  epoch TEXT NOT NULL DEFAULT '0',
  worker BLOB,
  terminal BLOB,
  PRIMARY KEY (parent, shard),
  FOREIGN KEY (parent, predecessor) REFERENCES hydra_shard_obligations(parent, shard),
  FOREIGN KEY (parent, terminal) REFERENCES hydra_shard_receipts(parent, operation)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_reports (
  parent BLOB NOT NULL REFERENCES hydra_shard_parents(parent),
  name BLOB NOT NULL,
  fact BLOB NOT NULL,
  report BLOB NOT NULL,
  PRIMARY KEY (parent, name)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_report_receipts (
  parent BLOB NOT NULL,
  shard BLOB NOT NULL,
  epoch TEXT NOT NULL,
  worker BLOB NOT NULL,
  ordinal TEXT NOT NULL,
  name BLOB NOT NULL,
  report BLOB NOT NULL,
  PRIMARY KEY (parent, shard, epoch, worker, ordinal),
  FOREIGN KEY (parent, shard) REFERENCES hydra_shard_obligations(parent, shard),
  FOREIGN KEY (parent, name) REFERENCES hydra_shard_reports(parent, name)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_seals (
  parent BLOB PRIMARY KEY NOT NULL REFERENCES hydra_shard_parents(parent),
  receipt BLOB NOT NULL
) STRICT;
COMMIT;
"#

private def blobBytes (value : ByteArray) : String :=
  s!"X'{encodeBlob value}'"

/-- Encode a value as its exact JSON bytes in a SQLite byte literal. -/
public def blob [ToJson α] (value : α) : String :=
  blobBytes (toJson value).compress.toUTF8

/-- Read a typed JSON observation emitted by the shard authority. -/
public def decode [FromJson α] (line : String) : IO α :=
  IO.ofExcept ((Json.parse line >>= fromJson?).mapError fun detail =>
    IO.userError s!"invalid observation from SQLite shard authority: {detail}")

private def stageScopes (table : String) (scopes : List Obligation) : String :=
  let rows := String.intercalate "," <| scopes.map fun child => s!"({blob child.id}, {blob child.scope})"
  s!"CREATE TEMP TABLE {table} (shard BLOB NOT NULL, scope BLOB NOT NULL);" ++
    (if rows.isEmpty then "" else s!"INSERT INTO {table} (shard, scope) VALUES {rows};")

private def ensureInitial (executable database : System.FilePath) (parent : Parent)
    (partition : Option (List Obligation)) : IO Registration := do
  let key := blob parent.id
  let description := blob parent
  let descriptor := (partition.map blob).getD "NULL"
  let sql := s!"
    BEGIN IMMEDIATE;
    {stageScopes "initial_scopes" (partition.getD [parent.root])}
    INSERT INTO hydra_shard_parents (parent, description) VALUES ({key}, {description})
    ON CONFLICT (parent) DO NOTHING;
    CREATE TEMP TABLE new_parent AS SELECT changes() = 1 AS created;
    INSERT INTO hydra_shard_partitions (parent, scopes)
    SELECT {key}, {descriptor} FROM new_parent WHERE created AND {descriptor} IS NOT NULL;
    INSERT INTO hydra_shard_obligations (parent, shard, scope)
    SELECT {key}, shard, scope FROM new_parent, initial_scopes WHERE created;
    SELECT CASE WHEN created THEN 'created'
      WHEN p.description = {description} AND i.scopes IS {descriptor} THEN 'existing' ELSE 'conflict' END
    FROM hydra_shard_parents AS p CROSS JOIN new_parent
    LEFT JOIN hydra_shard_partitions AS i ON i.parent = p.parent WHERE p.parent = {key};
    COMMIT;"
  match ← query executable database sql with
  | "created" => return .created
  | "existing" => return .existing
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid parent registration from SQLite shard authority")

private def ensurePartition (executable database : System.FilePath) (parent : Parent)
    (scopes : Array Obligation) : IO Registration := do
  let some scopes := initialPartition scopes | return .conflict
  ensureInitial executable database parent (some scopes)

/-- Select the frontier snapshot for use in one SQLite observation. -/
public def snapshotSql (parent : String) : String :=
  let key := blob parent
  s!"
    SELECT json_object('parent', json(CAST(description AS TEXT)), 'entries', json((
      SELECT json_group_array(json_object(
        'obligation', json_object('id', json(CAST(o.shard AS TEXT)), 'scope', json(CAST(o.scope AS TEXT))),
        'predecessor', json(CAST(o.predecessor AS TEXT)), 'epoch', json(o.epoch),
        'worker', json(CAST(o.worker AS TEXT)), 'terminal', json(CAST(r.request AS TEXT))
      ) ORDER BY o.shard)
      FROM hydra_shard_obligations AS o
      LEFT JOIN hydra_shard_receipts AS r ON r.parent = o.parent AND r.operation = o.terminal
      WHERE o.parent = p.parent)))
    FROM hydra_shard_parents AS p WHERE p.parent = {key}"

private def snapshot (executable database : System.FilePath) (parent : String) :
    IO (Option Snapshot) := do
  let line ← query executable database (snapshotSql parent ++ ";")
  if line.isEmpty then return none
  return some (← decode line)

private def lookup (executable database : System.FilePath) (parent operation : String)
    (command : Command) : IO String :=
  query executable database s!"
    SELECT CASE WHEN request = {blob command} THEN 'replayed:' || result ELSE 'conflict' END
    FROM hydra_shard_receipts WHERE parent = {blob parent} AND operation = {blob operation};"

private def commandId : Command → String
  | .claim id .. | .settle id .. | .abandon id .. => id

private def normalize : Command → Command
  | .settle id assignment covered evidence successors =>
    let sorted := successors.qsort fun left right =>
      match compare left.id right.id with
      | .lt => true
      | .eq => compare left.scope right.scope == .lt
      | .gt => false
    .settle id assignment covered evidence sorted
  | command => command

private def validate (executable database : System.FilePath) (verify : CheckSettlement)
    (parent : String) (command : Command) : IO Bool := do
  let .settle id assignment covered evidence successors := command | return true
  let input ← query executable database s!"
    SELECT json_array(json(CAST(p.description AS TEXT)), json(CAST(o.scope AS TEXT)))
    FROM hydra_shard_parents AS p
    INNER JOIN hydra_shard_obligations AS o ON o.parent = p.parent
    WHERE p.parent = {blob parent} AND o.shard = {blob id}
      AND o.terminal IS NULL AND o.epoch = '{assignment.epoch}' AND o.worker = {blob assignment.worker}
      AND NOT EXISTS (SELECT 1 FROM hydra_shard_seals AS s WHERE s.parent = p.parent);"
  if input.isEmpty then return false
  let (bound, scope) ← decode (α := Parent × String) input
  verify bound ⟨id, scope⟩ assignment covered evidence successors

private def receipt (command : Command) (kind : String) : IO Receipt :=
  match command, kind with
  | .claim _ expected worker, "assigned" => pure (.assigned ⟨expected + 1, worker⟩)
  | .settle .., "settled" => pure .settled
  | .abandon .., "abandoned" => pure .abandoned
  | _, "refused" => pure .refused
  | _, _ => throw (IO.userError "invalid receipt from SQLite shard authority")

private def parseResult (command : Command) (line : String) : IO Result :=
  match line.splitOn ":" with
  | ["recorded", result] => .recorded <$> receipt command result
  | ["replayed", result] => .replayed <$> receipt command result
  | ["conflict"] => pure .conflict
  | ["unknown-parent"] => pure .unknownParent
  | _ => throw (IO.userError "invalid result from SQLite shard authority")

private def apply (executable database : System.FilePath) (verify : CheckSettlement)
    (parent operation : String) (command : Command) : IO Result := do
  let command := normalize command
  let prior ← lookup executable database parent operation command
  unless prior.isEmpty do return ← parseResult command prior
  let valid ← validate executable database verify parent command
  let key := blob parent
  let op := blob operation
  let shard := blob (commandId command)
  let request := blob command
  let original := s!"parent = {key} AND shard = {shard}"
  let accepts (kind : String) := s!"EXISTS (SELECT 1 FROM decision WHERE fresh AND result = '{kind}')"
  let (initial, guard, result, effect) := match command with
    | .claim _ expected worker => ("", s!"o.epoch = '{expected}'", "assigned", s!"
        UPDATE hydra_shard_obligations SET epoch = '{expected + 1}', worker = {blob worker}
        WHERE {original} AND {accepts "assigned"};")
    | .settle _ assignment _ _ successors => (stageScopes "deferred" successors.toList, s!"
        {if valid then "1" else "0"} = 1 AND o.epoch = '{assignment.epoch}' AND o.worker = {blob assignment.worker}
        AND NOT EXISTS (SELECT 1 FROM deferred GROUP BY shard HAVING count(*) > 1)
        AND NOT EXISTS (SELECT 1 FROM deferred AS d JOIN hydra_shard_obligations AS old
          ON old.shard = d.shard WHERE old.parent = {key})", "settled", s!"
        UPDATE hydra_shard_obligations SET terminal = {op} WHERE {original} AND {accepts "settled"};
        INSERT INTO hydra_shard_obligations (parent, shard, scope, predecessor)
        SELECT {key}, d.shard, d.scope, {shard} FROM deferred AS d WHERE {accepts "settled"};")
    | .abandon _ assignment => ("", s!"o.epoch = '{assignment.epoch}' AND o.worker = {blob assignment.worker}",
        "abandoned", s!"UPDATE hydra_shard_obligations SET terminal = {op}
        WHERE {original} AND {accepts "abandoned"};")
  let sql := s!"
    BEGIN IMMEDIATE;
    {initial}
    CREATE TEMP TABLE decision AS
      SELECT r.operation IS NULL AS fresh, CASE
        WHEN p.parent IS NULL THEN 'unknown-parent'
        WHEN r.operation IS NOT NULL THEN CASE WHEN r.request = {request} THEN r.result ELSE 'conflict' END
        WHEN o.shard IS NULL OR o.terminal IS NOT NULL OR s.parent IS NOT NULL THEN 'refused'
        WHEN {guard} THEN '{result}'
        ELSE 'refused' END AS result
      FROM (SELECT 1) AS arguments
      LEFT JOIN hydra_shard_parents AS p ON p.parent = {key}
      LEFT JOIN hydra_shard_obligations AS o ON o.parent = p.parent AND o.shard = {shard}
      LEFT JOIN hydra_shard_seals AS s ON s.parent = p.parent
      LEFT JOIN hydra_shard_receipts AS r ON r.parent = p.parent AND r.operation = {op};
    INSERT INTO hydra_shard_receipts (parent, operation, request, result)
    SELECT {key}, {op}, {request}, result FROM decision WHERE fresh AND result <> 'unknown-parent';
    {effect}
    SELECT CASE WHEN result IN ('unknown-parent', 'conflict') THEN result
      WHEN fresh THEN 'recorded:' || result ELSE 'replayed:' || result END FROM decision;
    COMMIT;"
  parseResult command (← query executable database sql)

/-- Select a parent's canonical report inventory for use in one SQLite observation. -/
public def reportInventorySql (parent : String) : String :=
  s!"SELECT json_group_array(json(CAST(report AS TEXT)) ORDER BY name)
     FROM hydra_shard_reports WHERE parent = {blob parent}"

private def reports (executable database : System.FilePath) (parent : String) :
    IO (Option (Array Report)) := do
  let line ← query executable database s!"
    SELECT ({reportInventorySql parent}) FROM hydra_shard_parents WHERE parent = {blob parent};"
  if line.isEmpty then return none
  return some (← decode line)

private def receiptAt (report : Report) : String :=
  s!"r.parent = {blob report.parent.id} AND r.shard = {blob report.shard}
    AND r.epoch = '{report.assignment.epoch}' AND r.worker = {blob report.assignment.worker}
    AND r.ordinal = '{report.ordinal}'"

private def parseReportResult (line : String) : IO ReportResult := do
  match (← decode (α := String × Option Report) line) with
  | ("recorded", some canonical) => return .recorded canonical
  | ("replayed", some canonical) => return .replayed canonical
  | ("conflict", none) => return .conflict
  | ("unauthorized", none) => return .unauthorized
  | _ => throw (IO.userError "invalid report result from SQLite shard authority")

private def lookupReport (executable database : System.FilePath) (report : Report) :
    IO (Option ReportResult) := do
  let line ← query executable database s!"
    SELECT CASE WHEN r.report = {blob report}
      THEN json_array('replayed', json(CAST(c.report AS TEXT))) ELSE json_array('conflict', NULL) END
    FROM hydra_shard_report_receipts AS r
    INNER JOIN hydra_shard_parents AS p ON p.parent = r.parent
    INNER JOIN hydra_shard_reports AS c ON c.parent = r.parent AND c.name = r.name
    WHERE p.description = {blob report.parent} AND {receiptAt report};"
  if line.isEmpty then return none
  return some (← parseReportResult line)

private def reportScope (executable database : System.FilePath)
    (verify : Option CheckReport) (report : Report) : IO (Option String) := do
  let some verify := verify | return none
  let line ← query executable database s!"
    SELECT CAST(o.scope AS TEXT)
    FROM hydra_shard_obligations AS o
    JOIN hydra_shard_parents AS p ON p.parent = o.parent
    WHERE p.parent = {blob report.parent.id} AND p.description = {blob report.parent}
      AND o.shard = {blob report.shard} AND o.terminal IS NULL
      AND o.epoch = '{report.assignment.epoch}' AND o.worker = {blob report.assignment.worker}
      AND NOT EXISTS (SELECT 1 FROM hydra_shard_seals AS s WHERE s.parent = p.parent);"
  if line.isEmpty then return none
  let scope ← decode (α := String) line
  if ← verify ⟨report.shard, scope⟩ report then return some scope
  return none

private def commitReport (executable database : System.FilePath) (report : Report)
    (scope : Option String) : IO ReportResult := do
  let parent := blob report.parent.id
  let shard := blob report.shard
  let name := blob report.name
  let fact := blob report.fact
  let request := blob report
  let epoch := s!"'{report.assignment.epoch}'"
  let worker := blob report.assignment.worker
  let ordinal := s!"'{report.ordinal}'"
  let checkedScope := scope.elim "0" fun scope => s!"o.scope = {blob scope}"
  let sql := s!"
    BEGIN IMMEDIATE;
    CREATE TEMP TABLE decision AS
      SELECT CASE
        WHEN p.description IS NOT {blob report.parent} THEN 'unauthorized'
        WHEN r.ordinal IS NOT NULL THEN CASE WHEN r.report = {request} THEN 'replayed' ELSE 'conflict' END
        WHEN s.parent IS NULL AND o.terminal IS NULL
          AND o.epoch = {epoch} AND o.worker = {worker} AND ({checkedScope})
          THEN CASE WHEN c.name IS NULL OR c.fact = {fact} THEN 'recorded' ELSE 'conflict' END
        ELSE 'unauthorized' END AS result
      FROM (SELECT 1) AS arguments
      LEFT JOIN hydra_shard_parents AS p ON p.parent = {parent}
      LEFT JOIN hydra_shard_seals AS s ON s.parent = p.parent
      LEFT JOIN hydra_shard_obligations AS o ON o.parent = p.parent AND o.shard = {shard}
      LEFT JOIN hydra_shard_reports AS c ON c.parent = p.parent AND c.name = {name}
      LEFT JOIN hydra_shard_report_receipts AS r ON {receiptAt report};
    INSERT INTO hydra_shard_reports (parent, name, fact, report)
    SELECT {parent}, {name}, {fact}, {request} FROM decision WHERE result = 'recorded'
    ON CONFLICT (parent, name) DO NOTHING;
    INSERT INTO hydra_shard_report_receipts (parent, shard, epoch, worker, ordinal, name, report)
    SELECT {parent}, {shard}, {epoch}, {worker}, {ordinal}, {name}, {request}
    FROM decision WHERE result = 'recorded';
    SELECT json_array(d.result, CASE WHEN d.result IN ('recorded', 'replayed')
      THEN json(CAST(c.report AS TEXT)) ELSE NULL END)
    FROM decision AS d LEFT JOIN hydra_shard_reports AS c ON c.parent = {parent} AND c.name = {name};
    COMMIT;"
  parseReportResult (← query executable database sql)

private def acceptReport (executable database : System.FilePath)
    (verify : Option CheckReport) (report : Report) : IO ReportResult := do
  if let some prior ← lookupReport executable database report then return prior
  let scope ← reportScope executable database verify report
  commitReport executable database report scope

/-- Open a local rollback-journal authority. Use a filesystem that honors
SQLite's locking and durability contract, keep the original database across
restarts, and use one stable verifier for each parent's input and scope policy.
Parent and operation identities use exact Lean JSON byte encodings. Successor
lists are sorted before receipt comparison. Duplicate successor keys are refused.
Install the policy's report verifier to admit new positives. The same
immutable producer identity, input and normalization policy govern all
admissions to a parent. -/
public def openRegistry (executable database : System.FilePath)
    (verify : CheckSettlement) (checkReport : Option CheckReport := none) : IO Registry := do
  let database ← initializeStore executable database schema
  return {
    ensure := fun parent => ensureInitial executable database parent none
    ensurePartition := ensurePartition executable database
    submit := apply executable database verify
    snapshot := snapshot executable database
    acceptReport := acceptReport executable database checkReport
    reports := reports executable database
  }

end Hydra.Controller.ShardAuthority.SQLite
