module

public import HydraRegistry.RealizationHandoff
public import HydraEvaluationApi.Journal
import HydraRegistrySql.RegistrationSql
import HydraSql.SQLiteHistory
import HydraSql.Sql

/-! A durable realization registry in a local SQLite file. The registry owns a
configured request-ID interval. It records accepted intent before scheduling
or granting an assignment. -/

namespace Hydra.Controller.SQLiteRealizationRegistration

open Hydra.Controller.RegistrationSql

/-- The accepted realization enrollment recovered from this registry. -/
public abbrev SelectedIntent :=
  Hydra.Realization.Registration.Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

private def schema : String := r#"
PRAGMA journal_mode = DELETE;
BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_realization_range (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  first_request INTEGER NOT NULL,
  last_request INTEGER NOT NULL,
  next_request INTEGER NOT NULL,
  exhausted INTEGER NOT NULL DEFAULT 0 CHECK (exhausted IN (0, 1)),
  CHECK (first_request <= next_request AND next_request <= last_request)
) STRICT;
CREATE TABLE IF NOT EXISTS hydra_realization_intents (
  request_id INTEGER PRIMARY KEY,
  invocation TEXT NOT NULL,
  attempt_number TEXT NOT NULL,
  job_name BLOB NOT NULL,
  selection BLOB NOT NULL,
  ordinal TEXT NOT NULL,
  evidence BLOB NOT NULL,
  UNIQUE (invocation, attempt_number, job_name, selection)
) STRICT;
"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000"]
  let options := if create then options else options.push "-ifexists"
  let args := options ++ #["--", database.toString]
  let input := "PRAGMA synchronous = EXTRA;\n" ++ sql ++ "\n"
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"SQLite realization registry command failed (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

-- Bias the full unsigned interval into SQLite's signed integer domain. The
-- guarded allocator can advance without converting to a floating-point value.
private def requestBias : Int := 9223372036854775808

private def encodeRequest (request : UInt64) : Int :=
  Int.ofNat request.toNat - requestBias

private def decodeRequest (digits : String) : IO UInt64 := do
  let some encoded := digits.toInt? | throw (IO.userError "invalid request ID from SQLite")
  let decoded := encoded + requestBias
  if fits : 0 ≤ decoded ∧ decoded.toNat < UInt64.size then
    return UInt64.ofNatLT decoded.toNat fits.2
  throw (IO.userError "request ID out of range from SQLite")

private def ensure (executable database : System.FilePath) (intent : SelectedIntent) :
    IO Hydra.Realization.Registration.Result := do
  let attempt := intent.origin.attempt
  let name := encodeName intent.origin.name
  let selection := encodeHex intent.origin.selection.toUTF8
  let evidence := encodeHex intent.evidence
  let sql := s!"
    BEGIN IMMEDIATE;
    INSERT INTO hydra_realization_intents
      (request_id, invocation, attempt_number, job_name, selection, ordinal, evidence)
    SELECT next_request, '{attempt.invocation}', '{attempt.number}',
      X'{name}', X'{selection}', '{intent.ordinal}', X'{evidence}'
    FROM hydra_realization_range
    WHERE singleton = 1 AND exhausted = 0
    ON CONFLICT (invocation, attempt_number, job_name, selection) DO NOTHING;
    UPDATE hydra_realization_range SET
      exhausted = (next_request = last_request),
      next_request = CASE WHEN next_request < last_request THEN next_request + 1 ELSE next_request END
    WHERE singleton = 1 AND changes() = 1;
    SELECT COALESCE((
      SELECT CASE WHEN ordinal = '{intent.ordinal}' AND evidence = X'{evidence}'
        THEN 'registered:' || request_id ELSE 'conflict' END
      FROM hydra_realization_intents
      WHERE invocation = '{attempt.invocation}' AND attempt_number = '{attempt.number}'
        AND job_name = X'{name}' AND selection = X'{selection}'
    ), (SELECT 'exhausted' FROM hydra_realization_range WHERE singleton = 1 AND exhausted = 1));
    COMMIT;"
  decodeResult decodeRequest (← query executable database sql)

private def selectionColumns : String := "
    SELECT invocation || ':' || attempt_number || ':' || lower(hex(job_name)) || ':'
      || lower(hex(selection)) || ':' || ordinal || ':' || lower(hex(evidence)) || ':' || request_id"

-- Use configured scope bytes to select the page before joining intents.
-- Read one extra invocation to decide whether to issue a continuation.
private def pageQuery (scopes : Array ByteArray) (before : Option Nat) (limit : Nat) : String :=
  let values := scopes.mapIdx fun i scope =>
    s!"({i}, X'{encodeHex scope}')"
  let configured := if values.isEmpty then "SELECT 0, NULL WHERE 0"
    else "VALUES " ++ String.intercalate "," values.toList
  let upper := before.elim "" fun n => s!"WHERE invocation < {n}"
  s!"WITH configured(idx, scope) AS ({configured}), page AS (
    SELECT idx, invocation, trigger, submission, binding FROM configured
    CROSS JOIN hydra_jobset_runs INDEXED BY hydra_jobset_runs_scope_order USING (scope)
    {upper} ORDER BY invocation DESC LIMIT {limit + 1})"

private def runRows := "
    SELECT idx || '|' || lower(hex(trigger)) || ':' || invocation || ':' ||
      lower(hex(submission)) || ':' || lower(hex(binding))
      FROM page ORDER BY invocation DESC;"

private def invalid := IO.userError "inconsistent SQLite catalog observation"

private def decodePage (limit : Nat) (rows : List String)
    (decode : Nat → String → IO α) : IO (Array α × Bool) := do
  let runs ← (rows.take limit).toArray.mapM fun row => do
    let [idx, encoded] := row.splitOn "|" | throw invalid
    let some i := idx.toNat? | throw invalid
    decode i encoded
  return (runs, rows.length > limit)

/-- Read configured registrations in descending invocation order, retaining
the scope index for each receipt decoder. The caller bounds the page size. -/
public def registryPage (sqlite database : System.FilePath) (scopes : Array ByteArray)
    (before : Option Nat) (limit : Nat) (decode : Nat → String → IO α) :
    IO (Array α × Bool) := do
  let page := pageQuery scopes before limit
  let text ← Hydra.Completion.Sql.readOnlySQLite sqlite database s!"
    BEGIN;
    SELECT NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation);
    {page}
    {runRows}
    COMMIT;"
  let "1" :: rows := text.splitOn "\n" | throw invalid
  decodePage limit rows decode

/-- Read the configured page and its original intents in one snapshot.
Check the ledger pin before decoding any registration. The caller bounds the
page size and compares the returned binding at the separate ledger read. -/
public def scheduledPage (sqlite database : System.FilePath) (identity : String)
    (scopes : Array ByteArray) (before : Option Nat) (limit : Nat)
    (decode : Nat → String → IO α) :
    IO (Array α × Bool × Array (SelectedIntent × Hydra.Completion.Key) × String) := do
  unless identity.utf8ByteSize == 64 && (Hydra.Completion.Sql.decodeBlob identity).isSome do
    throw invalid
  let page := pageQuery scopes before limit
  let text ← Hydra.Completion.SQLiteHistory.query sqlite database s!"
    BEGIN;
    SELECT COALESCE((SELECT lower(hex(evaluation)) || ':' || lower(hex(realization))
      FROM hydra_queue_registration_identity WHERE singleton = 1
      AND NOT EXISTS (SELECT 1 FROM hydra_jobset_allocation)
      AND EXISTS (SELECT 1 FROM hydra_queue_ledger_pin WHERE singleton = 1 AND identity = X'{identity}')), 'missing');
    {page}
    {runRows}
    SELECT '-';
    {page}
    {selectionColumns}
      FROM (SELECT CAST(invocation AS TEXT) AS wanted FROM page ORDER BY page.invocation DESC LIMIT {limit})
      CROSS JOIN hydra_realization_intents ON invocation = wanted
        AND attempt_number = '0' ORDER BY request_id;
    COMMIT;"
  let binding :: rows := text.splitOn "\n" | throw invalid
  if binding == "missing" then throw invalid
  let (runs, rest) := rows.span (· != "-")
  let "-" :: intentRows := rest | throw invalid
  let intents ← RegistrationSql.decodeInventory decodeRequest (String.intercalate "\n" intentRows)
  let (entries, more) ← decodePage limit runs decode
  return (entries, more, intents, binding)

private def selectionRows : String :=
  selectionColumns ++ " FROM hydra_realization_intents"

private def readRows (executable database : System.FilePath) (suffix : String) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeInventory decodeRequest (← query executable database (selectionRows ++ suffix))

/-- The last committed key at this snapshot, without loading the intent's evidence. -/
public def lastRequest (executable database : System.FilePath) : IO (Option UInt64) := do
  let row ← query executable database
    "SELECT request_id FROM hydra_realization_intents ORDER BY request_id DESC LIMIT 1;"
  if row.isEmpty then return none
  some <$> decodeRequest row

/-- Read up to one indexed keyset page of realization registrations. The
private signed representation preserves the ordering of the original IDs. -/
public def page (executable database : System.FilePath) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  let suffix := after.elim "" fun request => s!" WHERE request_id > {encodeRequest request}"
  readRows executable database (suffix ++ s!" ORDER BY request_id LIMIT {min limit 256};")

/-- Observe the selected intents attributed to this evaluation attempt in
registration order, independently of any admission or dispatch decisions. -/
public def byAttempt (executable database : System.FilePath) (attempt : Hydra.Evaluator.Journal.Attempt) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) :=
  readRows executable database s!"
    WHERE invocation = '{attempt.invocation}' AND attempt_number = '{attempt.number}'
    ORDER BY request_id;"

/-- Recover the exact original registration for an already prepared key. -/
public def byKey (executable database : System.FilePath) (key : Hydra.Completion.Key) :
    IO (Option SelectedIntent) := do
  if key.generation != 0 then return none
  let rows ← readRows executable database s!" WHERE request_id = {encodeRequest key.request};"
  return rows[0]?.map Prod.fst

/-- Open the registry with an inclusive request-ID interval and generation
zero for new intents. The caller owns that interval exclusively in the
associated completion authority, including across independently provisioned
registries and other completion writers. A reopen must use the original
interval for the same file. The database path must keep designating the same
registry for the lifetime of this handle.

The selection string is the caller's entire stable selected request identity,
including the destination or policy when those distinguish requests. The
registry records historical intent. Scheduling and granting use separate
interfaces. SQLite uses its DELETE journal and EXTRA synchronization on the
configured filesystem. -/
public def openRegistration (executable database : System.FilePath)
    (firstRequest lastRequest : UInt64) :
    IO (Hydra.Controller.RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt
      (List String) String ByteArray) := do
  if lastRequest < firstRequest then
    throw (IO.userError "SQLite realization registry requires a nonempty request-ID interval")
  let first := encodeRequest firstRequest
  let last := encodeRequest lastRequest
  let database ← if database.isAbsolute then pure database else
    pure ((← IO.currentDir) / database)
  let sql := schema ++ s!"
    INSERT INTO hydra_realization_range (singleton, first_request, last_request, next_request)
    VALUES (1, {first}, {last}, {first})
    ON CONFLICT (singleton) DO NOTHING;
    SELECT CASE WHEN first_request = {first} AND last_request = {last}
      THEN 'ready' ELSE 'range-mismatch' END
    FROM hydra_realization_range WHERE singleton = 1;
    COMMIT;"
  unless (← query executable database sql (create := true)) == "delete\nready" do
    throw (IO.userError "SQLite realization registry journal mode or request-ID interval changed")
  return {
    ensure := ensure executable database
    observe := readRows executable database " ORDER BY request_id;"
  }

end Hydra.Controller.SQLiteRealizationRegistration
