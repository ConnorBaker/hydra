module

public import HydraEvaluationShards.ShardAuthority.Registry
import HydraSqlSQLite.Client
import HydraSqlApi.Batch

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
open Hydra.Sql.SQLite (query)
open Hydra.Sql (encodeBlob)

-- Keep the SQLite names used by current callers.
export Ledger (Obligation Parent initialPartition initialPartition_exact initialPartition_perm
  Assignment Command Command.claim Command.settle Command.settle.inj Command.abandon
  Receipt Receipt.assigned Receipt.settled Receipt.abandoned Receipt.refused
  Result Result.recorded Result.replayed Result.conflict Result.unknownParent
  Registration Registration.created Registration.existing Registration.conflict
  Entry Snapshot Report ReportResult ReportResult.recorded ReportResult.replayed
  ReportResult.conflict ReportResult.unauthorized CheckReport CheckSettlement
  Registry Registry.ensure Registry.ensurePartition Registry.submit Registry.snapshot
  Registry.acceptReport Registry.reports)

-- Static partitions and dynamic roster roots share the receipt format.
-- Keep their foreign keys separate, including on upgraded databases.
private def historySchema (table source : String) : String := s!"
CREATE TABLE IF NOT EXISTS {table} (
  sequence INTEGER PRIMARY KEY,
  parent BLOB NOT NULL REFERENCES {source}(parent),
  operation BLOB,
  report BLOB,
  name BLOB,
  CHECK ((operation IS NULL) = (report IS NOT NULL) AND (report IS NULL) = (name IS NULL)),
  FOREIGN KEY (parent, operation) REFERENCES hydra_shard_receipts(parent, operation),
  FOREIGN KEY (parent, name) REFERENCES hydra_shard_reports(parent, name)
) STRICT;
CREATE INDEX IF NOT EXISTS {table}_parent ON {table}(parent, sequence);
"

private def schema : String := r#"
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_shard_parents (
  parent BLOB PRIMARY KEY NOT NULL,
  description BLOB NOT NULL
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_shard_rosters (
  parent BLOB PRIMARY KEY NOT NULL REFERENCES hydra_shard_parents(parent),
  binding BLOB NOT NULL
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
CREATE TABLE IF NOT EXISTS hydra_shard_static_orders (
  parent BLOB PRIMARY KEY NOT NULL REFERENCES hydra_shard_partitions(parent)
) STRICT;
"# ++ historySchema "hydra_shard_history" "hydra_shard_rosters" ++
    historySchema "hydra_shard_static_history" "hydra_shard_static_orders" ++ r#"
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

private def scopeRows (scopes : List Obligation) : String :=
  String.intercalate "," <| scopes.map fun child => s!"({blob child.id}, {blob child.scope})"

private def stageScopes (table : String) (scopes : List Obligation) : String :=
  let rows := scopeRows scopes
  s!"CREATE TEMP TABLE {table} (shard BLOB NOT NULL, scope BLOB NOT NULL);\n" ++
    (if rows.isEmpty then "" else s!"INSERT INTO {table} (shard, scope) VALUES {rows};\n")

-- The unconfigured mode is also a comparison. Check it inside every
-- decision transaction, including writes by handles opened before setup.
public def matchesRoster (parent : String) (roster : Option Ledger.Roster) : String :=
  s!"(SELECT binding FROM hydra_shard_rosters WHERE parent = {blob parent}) IS {(roster.map blob).getD "NULL"}"

-- A valid JSON spelling need not be the key used by claim and report
-- lookups. Compare the encoded inventory before decoding the snapshot.
private def peerMismatch (key : String) : String := s!"
    EXISTS (
      SELECT shard, scope FROM initial_scopes
      EXCEPT SELECT shard, scope FROM hydra_shard_obligations WHERE parent = {key} AND predecessor IS NULL
    ) OR EXISTS (
      SELECT shard, scope FROM hydra_shard_obligations WHERE parent = {key} AND predecessor IS NULL
      EXCEPT SELECT shard, scope FROM initial_scopes
    )"

private structure Context where
  executable : System.FilePath
  database : System.FilePath
  roster : Option Ledger.Roster := none

private abbrev RegistryM := ReaderT Context IO

-- Keep each statement on its own line and use queryLines for every
-- registry write. Even a handle without a roster can append history.
private def ensureInitialM (parent : Parent)
    (partition : Option (List Obligation)) : RegistryM Registration := do
  let ctx ← read
  if let some pin := ctx.roster then
    unless pin.parent == parent && partition.isNone do return .conflict
  let key := blob parent.id
  let description := blob parent
  let descriptor := (partition.map blob).getD "NULL"
  let checkPeers := if partition.isNone then "" else s!"WHEN {peerMismatch key} THEN 'conflict'"
  -- Never opt in a pre-existing parent, including one with no receipts.
  let track := if partition.isNone then "" else s!"
    CREATE TEMP TABLE tracked(ok INTEGER CHECK(ok = 1));
    INSERT INTO hydra_shard_static_orders (parent) SELECT {key} FROM new_parent WHERE created;
    INSERT INTO tracked SELECT changes() = created FROM new_parent;"
  let provision := ctx.roster.elim "" fun binding => s!"
    INSERT INTO hydra_shard_rosters (parent, binding)
    SELECT {key}, {blob binding} FROM new_parent WHERE created;
    CREATE TEMP TABLE provisioned(ok INTEGER CHECK(ok = 1));
    INSERT INTO provisioned SELECT changes() = created FROM new_parent;"
  let sql := s!"
    BEGIN IMMEDIATE;
    {stageScopes "initial_scopes" (partition.getD [parent.root])}
    INSERT INTO hydra_shard_parents (parent, description) VALUES ({key}, {description})
    ON CONFLICT (parent) DO NOTHING;
    CREATE TEMP TABLE new_parent AS SELECT changes() = 1 AS created;
    {provision}
    INSERT INTO hydra_shard_partitions (parent, scopes)
    SELECT {key}, {descriptor} FROM new_parent WHERE created AND {descriptor} IS NOT NULL;
    {track}
    INSERT INTO hydra_shard_obligations (parent, shard, scope)
    SELECT {key}, shard, scope FROM new_parent, initial_scopes WHERE created;
    SELECT CASE {checkPeers} WHEN created THEN 'created'
      WHEN p.description = {description} AND i.scopes IS {descriptor} AND {matchesRoster parent.id ctx.roster} THEN 'existing' ELSE 'conflict' END
    FROM hydra_shard_parents AS p CROSS JOIN new_parent
    LEFT JOIN hydra_shard_partitions AS i ON i.parent = p.parent WHERE p.parent = {key};
    COMMIT;"
  match ← Hydra.Sql.SQLite.queryLines ctx.executable ctx.database sql with
  | "created" => return .created
  | "existing" => return .existing
  | "conflict" => return .conflict
  | _ => throw (IO.userError "invalid parent registration from SQLite shard authority")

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

private def snapshotM (parent : String) : RegistryM (Option Snapshot) := do
  let ctx ← read
  let line ← query ctx.executable ctx.database s!"
    WITH inventory(entry) AS ({snapshotSql parent})
    SELECT CASE WHEN {matchesRoster parent ctx.roster} THEN entry ELSE 'mismatch' END FROM inventory;"
  if line == "mismatch" then throw (IO.userError "different shard roster")
  if line.isEmpty then return none
  return some (← decode line)

-- An unchanged descriptor alone cannot show that its original rows are
-- still present. Concurrent assignments and retirement preserve those rows.
private def ensurePartition (executable database : System.FilePath) (parent : Parent)
    (scopes : Array Obligation) : IO Registration := do
  let some canonical := initialPartition scopes | return .conflict
  let ctx : Context := ⟨executable, database, none⟩
  let result ← (ensureInitialM parent (some canonical)).run ctx
  if result == .conflict then return .conflict
  let some view ← (snapshotM parent.id).run ctx | return .conflict
  unless view.matchesInitial parent canonical do return .conflict
  return result

private def lookupM (parent operation : String) (command : Command) : RegistryM String := do
  let ctx ← read
  query ctx.executable ctx.database s!"
    SELECT CASE WHEN request = {blob command} THEN 'replayed:' || result ELSE 'conflict' END
    FROM hydra_shard_receipts WHERE parent = {blob parent} AND operation = {blob operation}
      AND {matchesRoster parent ctx.roster};"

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

private def validateM (verify : CheckSettlement) (parent : String) (command : Command) : RegistryM Bool := do
  let .settle id assignment covered evidence successors := command | return true
  let ctx ← read
  let input ← query ctx.executable ctx.database s!"
    SELECT json_array(json(CAST(p.description AS TEXT)), json(CAST(o.scope AS TEXT)))
    FROM hydra_shard_parents AS p
    INNER JOIN hydra_shard_obligations AS o ON o.parent = p.parent
    WHERE p.parent = {blob parent} AND o.shard = {blob id} AND {matchesRoster parent ctx.roster}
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

/-- Check a candidate assignment under the immutable parent and target scope
against the currently assigned scopes, including retired producers. The check
runs outside the writer lock. A changed assignment leaves a fresh request
retryable. Settlement and report publication do not change these inputs. -/
public abbrev CheckClaim := Parent → Obligation → Assignment → Array (Obligation × Assignment) → IO Bool

private def claimConditionM (checkClaim : Option CheckClaim)
    (parent : String) (command : Command) : RegistryM String := do
  let some check := checkClaim | return "1"
  let .claim id expected worker := command | return "1"
  let some view ← snapshotM parent | return "0"
  let some entry := view.entries.find? (·.obligation.id == id) | return "0"
  let assigned : Array (Obligation × Assignment) := view.entries.filterMap fun e =>
    e.worker.map fun name => (e.obligation, ⟨e.epoch, name⟩)
  unless ← check view.parent entry.obligation ⟨expected + 1, worker⟩ assigned do return "0"
  -- In one retained registry a first claim lengthens this vector. There
  -- are no deletions. At equal length the same immutable scopes remain
  -- in shard-key order, and each worker change increments its epoch.
  let epochs := assigned.map (fun item => toString item.2.epoch)
  return s!"CAST((SELECT json_group_array(epoch ORDER BY shard)
    FROM hydra_shard_obligations WHERE parent = {blob parent} AND worker IS NOT NULL) AS BLOB) IS {blob epochs}"

-- Check the event count before committing. A suppressed insert must not
-- leave an assignment, receipt or citation outside the retained order.
private def record (roster : Option Ledger.Roster) (key columns values guard : String) : String :=
  let (table, enabled) := if roster.isSome then ("hydra_shard_history", "1") else
    ("hydra_shard_static_history", s!"EXISTS (SELECT 1 FROM hydra_shard_static_orders WHERE parent = {key})")
  let publish := s!"({guard}) AND {enabled}"
  s!"
    CREATE TEMP TABLE published(ok INTEGER CHECK(ok = 1));
    INSERT INTO {table} (parent, {columns})
    SELECT {key}, {values} FROM decision WHERE {publish};
    INSERT INTO published SELECT changes() = ({publish}) FROM decision;"

private def applyM (verify : CheckSettlement) (checkClaim : Option CheckClaim)
    (parent operation : String) (command : Command) : RegistryM Result := do
  let ctx ← read
  if let some pin := ctx.roster then
    unless pin.parent.id == parent && pin.admits command do
      throw (IO.userError "shard command outside the configured roster")
  let command := normalize command
  let prior ← lookupM parent operation command
  unless prior.isEmpty do return ← parseResult command prior
  let valid ← validateM verify parent command
  let eligible ← claimConditionM checkClaim parent command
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
        WHEN NOT ({matchesRoster parent ctx.roster}) THEN 'unchecked'
        WHEN r.operation IS NOT NULL THEN CASE WHEN r.request = {request} THEN r.result ELSE 'conflict' END
        WHEN o.shard IS NULL OR o.terminal IS NOT NULL OR s.parent IS NOT NULL THEN 'refused'
        WHEN {guard} THEN CASE WHEN {eligible} THEN '{result}' ELSE 'unchecked' END
        ELSE 'refused' END AS result
      FROM (SELECT 1) AS arguments
      LEFT JOIN hydra_shard_parents AS p ON p.parent = {key}
      LEFT JOIN hydra_shard_obligations AS o ON o.parent = p.parent AND o.shard = {shard}
      LEFT JOIN hydra_shard_seals AS s ON s.parent = p.parent
      LEFT JOIN hydra_shard_receipts AS r ON r.parent = p.parent AND r.operation = {op};
    INSERT INTO hydra_shard_receipts (parent, operation, request, result)
    SELECT {key}, {op}, {request}, result FROM decision WHERE fresh AND result NOT IN ('unknown-parent', 'unchecked');
    {effect}
    {record ctx.roster key "operation" op "fresh AND result NOT IN ('unknown-parent', 'unchecked')"}
    SELECT CASE WHEN result IN ('unknown-parent', 'conflict', 'unchecked') THEN result
      WHEN fresh THEN 'recorded:' || result ELSE 'replayed:' || result END FROM decision;
    COMMIT;"
  let answer ← Hydra.Sql.SQLite.queryLines ctx.executable ctx.database sql
  if answer == "unchecked" then
    throw (IO.userError "cannot confirm this claim against the current shard frontier")
  parseResult command answer

private def apply (executable database : System.FilePath) (verify : CheckSettlement)
    (checkClaim : Option CheckClaim)
    (parent operation : String) (command : Command) (roster : Option Ledger.Roster) : IO Result :=
  (applyM verify checkClaim parent operation command).run ⟨executable, database, roster⟩

/-- Select a parent's canonical report inventory for use in one SQLite observation. -/
public def reportInventorySql (parent : String) : String :=
  s!"SELECT json_group_array(json(CAST(report AS TEXT)) ORDER BY name)
     FROM hydra_shard_reports WHERE parent = {blob parent}"

private def reportsM (parent : String) : RegistryM (Option (Array Report)) := do
  let ctx ← read
  let line ← query ctx.executable ctx.database s!"
    SELECT CASE WHEN {matchesRoster parent ctx.roster} THEN ({reportInventorySql parent}) ELSE 'mismatch' END
      FROM hydra_shard_parents WHERE parent = {blob parent};"
  if line == "mismatch" then throw (IO.userError "different shard roster")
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

private def lookupReportM (report : Report) : RegistryM (Option ReportResult) := do
  let ctx ← read
  let line ← query ctx.executable ctx.database s!"
    SELECT CASE WHEN r.report = {blob report}
      THEN json_array('replayed', json(CAST(c.report AS TEXT))) ELSE json_array('conflict', NULL) END
    FROM hydra_shard_report_receipts AS r
    INNER JOIN hydra_shard_parents AS p ON p.parent = r.parent
    INNER JOIN hydra_shard_reports AS c ON c.parent = r.parent AND c.name = r.name
    WHERE p.description = {blob report.parent} AND {receiptAt report} AND {matchesRoster report.parent.id ctx.roster};"
  if line.isEmpty then return none
  return some (← parseReportResult line)

private def lookupReport (executable database : System.FilePath) (report : Report)
    (roster : Option Ledger.Roster := none) :
    IO (Option ReportResult) :=
  (lookupReportM report).run ⟨executable, database, roster⟩

private def reportScopeM (verify : Option CheckReport) (report : Report) :
    OptionT RegistryM String := do
  let verify ← OptionT.mk (pure verify)
  let ctx ← read
  let line ← query ctx.executable ctx.database s!"
    SELECT CAST(o.scope AS TEXT)
    FROM hydra_shard_obligations AS o
    JOIN hydra_shard_parents AS p ON p.parent = o.parent
    WHERE p.parent = {blob report.parent.id} AND p.description = {blob report.parent}
      AND {matchesRoster report.parent.id ctx.roster}
      AND o.shard = {blob report.shard} AND o.terminal IS NULL
      AND o.epoch = '{report.assignment.epoch}' AND o.worker = {blob report.assignment.worker}
      AND NOT EXISTS (SELECT 1 FROM hydra_shard_seals AS s WHERE s.parent = p.parent);"
  guard (!line.isEmpty)
  let scope ← OptionT.lift (decode (α := String) line)
  guard (← OptionT.lift (verify ⟨report.shard, scope⟩ report))
  return scope

private def reportScope (executable database : System.FilePath)
    (verify : Option CheckReport) (report : Report) (roster : Option Ledger.Roster) : IO (Option String) :=
  (reportScopeM verify report).run.run ⟨executable, database, roster⟩

private def commitReportM (report : Report) (scope : Option String) : RegistryM ReportResult := do
  let ctx ← read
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
        WHEN p.description IS NOT {blob report.parent} OR NOT ({matchesRoster report.parent.id ctx.roster}) THEN 'unauthorized'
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
    CREATE TEMP TABLE submitted(ok INTEGER CHECK(ok = 1));
    INSERT INTO hydra_shard_report_receipts (parent, shard, epoch, worker, ordinal, name, report)
    SELECT {parent}, {shard}, {epoch}, {worker}, {ordinal}, {name}, {request}
    FROM decision WHERE result = 'recorded';
    INSERT INTO submitted SELECT changes() = (result = 'recorded') FROM decision;
    {record ctx.roster parent "report, name" (request ++ ", " ++ name) "result = 'recorded'"}
    SELECT json_array(d.result, CASE WHEN d.result IN ('recorded', 'replayed')
      THEN json(CAST(c.report AS TEXT)) ELSE NULL END)
    FROM decision AS d LEFT JOIN hydra_shard_reports AS c ON c.parent = {parent} AND c.name = {name};
    COMMIT;"
  parseReportResult (← Hydra.Sql.SQLite.queryLines ctx.executable ctx.database sql)

private def commitReport (executable database : System.FilePath) (report : Report)
    (scope : Option String) (roster : Option Ledger.Roster := none) : IO ReportResult :=
  (commitReportM report scope).run ⟨executable, database, roster⟩

private def acceptReport (executable database : System.FilePath)
    (verify : Option CheckReport) (report : Report) (roster : Option Ledger.Roster := none) : IO ReportResult := do
  if let some prior ← lookupReport executable database report roster then return prior
  let scope ← reportScope executable database verify report roster
  commitReport executable database report scope roster

/-- Open a local rollback-journal authority. Use a filesystem that honors
SQLite's locking and durability contract, keep the original database across
restarts, and use one stable verifier for each parent's input and scope policy.
Parent and operation identities use exact Lean JSON byte encodings. Successor
lists are sorted before receipt comparison. Duplicate successor keys are refused.
Install the policy's report verifier to admit new positives. The same
immutable producer identity, input and normalization policy govern all
admissions to a parent. For a new dynamic root, supply an exact roster
and policy identifier. Only the same ordered binding may recover it. An
existing root cannot acquire or drop a roster. Stop earlier writer and seal
binaries before upgrading. This opener installs the additional tables before
direct access to a retained database through a seal store. -/
public def openRegistry (executable database : System.FilePath)
    (verify : CheckSettlement) (checkReport : Option CheckReport := none)
    (checkClaim : Option CheckClaim := none) (roster : Option Ledger.Roster := none) : IO Registry := do
  let database ← Hydra.Sql.SQLite.initializeStoreLines executable database schema
  let ctx : Context := ⟨executable, database, roster⟩
  return {
    ensure := fun parent => (ensureInitialM parent none).run ctx
    ensurePartition := if roster.isSome then fun _ _ => pure .conflict else ensurePartition executable database
    submit := fun parent op cmd => apply executable database verify checkClaim parent op cmd roster
    snapshot := fun parent => (snapshotM parent).run ctx
    acceptReport := fun report => acceptReport executable database checkReport report roster
    reports := fun parent => (reportsM parent).run ctx
  }

end Hydra.Controller.ShardAuthority.SQLite
