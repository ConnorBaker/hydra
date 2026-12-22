module

public import HydraRegistryRealizationApi.RealizationRegistration
import HydraRegistryStorage.RealizationRegistration
import HydraSqlApi.Reply
import HydraSqlSQLite.Client

/-! A durable realization registry in a local SQLite file. The registry owns a
configured request-ID interval. It records accepted intent before scheduling
or granting an assignment. -/

namespace Hydra.Controller.SQLiteRealizationRegistration

open Hydra.Controller.RegistrationSql

/-- The accepted realization enrollment recovered from this registry. -/
public abbrev SelectedIntent := RealizationHandoff.SelectedIntent

private def schema : String := r#"
PRAGMA journal_mode = DELETE; BEGIN IMMEDIATE;
CREATE TABLE IF NOT EXISTS hydra_realization_range (
  singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
  first_request INTEGER NOT NULL, last_request INTEGER NOT NULL, next_request INTEGER NOT NULL,
  exhausted INTEGER NOT NULL DEFAULT 0 CHECK (exhausted IN (0, 1)),
  CHECK (first_request <= next_request AND next_request <= last_request)) STRICT;
CREATE TABLE IF NOT EXISTS hydra_realization_intents (
  request_id INTEGER PRIMARY KEY, invocation TEXT NOT NULL, attempt_number TEXT NOT NULL,
  job_name BLOB NOT NULL, selection BLOB NOT NULL, ordinal TEXT NOT NULL, evidence BLOB NOT NULL,
  UNIQUE (invocation, attempt_number, job_name, selection)) STRICT;"#

private def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String :=
  Hydra.Sql.SQLite.queryStrict executable database sql
    "SQLite realization registry command failed" create

private def queryPooled (executable database : System.FilePath) (sql : String)
    (create := false) : IO String :=
  Hydra.Sql.SQLite.queryStrictPooled executable database sql
    "SQLite realization registry command failed" create

-- Bias the full unsigned interval into SQLite's signed integer domain. The
-- guarded allocator can advance without converting to a floating-point value.
private def requestBias : Int := 9223372036854775808

public def encodeRequest (request : UInt64) : Int :=
  Int.ofNat request.toNat - requestBias

public def decodeRequest (digits : String) : IO UInt64 := do
  let some encoded := digits.toInt? | throw (IO.userError "invalid request ID from SQLite")
  let decoded := encoded + requestBias
  if fits : 0 ≤ decoded ∧ decoded.toNat < UInt64.size then
    return UInt64.ofNatLT decoded.toNat fits.2
  throw (IO.userError "request ID out of range from SQLite")

-- A trusted adapter may assert the source under the write lock before
-- either allocation or replay. The shell reads separate lines with -bail.
public def ensure (executable database : System.FilePath) (guardSql : String)
    (intent : SelectedIntent) : IO Hydra.Realization.Registration.Result := do
  let attempt := intent.origin.attempt
  let (name, selection, evidence) :=
    (encodeName intent.origin.name, encodeHex intent.origin.selection.toUTF8, encodeHex intent.evidence)
  let sql := s!"BEGIN IMMEDIATE; {guardSql}
    INSERT INTO hydra_realization_intents (request_id, invocation, attempt_number, job_name, selection, ordinal, evidence)
    SELECT next_request, '{attempt.invocation}', '{attempt.number}', X'{name}', X'{selection}', '{intent.ordinal}', X'{evidence}'
    FROM hydra_realization_range WHERE singleton = 1 AND exhausted = 0
    ON CONFLICT (invocation, attempt_number, job_name, selection) DO NOTHING;
    UPDATE hydra_realization_range SET exhausted = (next_request = last_request),
      next_request = CASE WHEN next_request < last_request THEN next_request + 1 ELSE next_request END
    WHERE singleton = 1 AND changes() = 1;
    SELECT COALESCE((SELECT CASE WHEN ordinal = '{intent.ordinal}' AND evidence = X'{evidence}'
        THEN 'registered:' || request_id ELSE 'conflict' END
      FROM hydra_realization_intents WHERE invocation = '{attempt.invocation}'
        AND attempt_number = '{attempt.number}' AND job_name = X'{name}' AND selection = X'{selection}'),
      (SELECT 'exhausted' FROM hydra_realization_range WHERE singleton = 1 AND exhausted = 1)); COMMIT;"
  decodeResult decodeRequest (← queryPooled executable database sql)

/-- Enroll a batch of intents inside a single `BEGIN IMMEDIATE ... COMMIT`
transaction, returning one `Result` per input intent in positional order. -/
public def ensureBatch (executable database : System.FilePath) (guardSql : String)
    (intents : Array SelectedIntent) : IO (Array Hydra.Realization.Registration.Result) := do
  if intents.isEmpty then return #[]
  let mut stmts : Array String := #[]
  for intent in intents do
    let attempt := intent.origin.attempt
    let (name, selection, evidence) :=
      (encodeName intent.origin.name, encodeHex intent.origin.selection.toUTF8, encodeHex intent.evidence)
    stmts := stmts.push s!"
      INSERT INTO hydra_realization_intents (request_id, invocation, attempt_number, job_name, selection, ordinal, evidence)
      SELECT next_request, '{attempt.invocation}', '{attempt.number}', X'{name}', X'{selection}', '{intent.ordinal}', X'{evidence}'
      FROM hydra_realization_range WHERE singleton = 1 AND exhausted = 0
      ON CONFLICT (invocation, attempt_number, job_name, selection) DO NOTHING;
      UPDATE hydra_realization_range SET exhausted = (next_request = last_request),
        next_request = CASE WHEN next_request < last_request THEN next_request + 1 ELSE next_request END
      WHERE singleton = 1 AND changes() = 1;
      SELECT COALESCE((SELECT CASE WHEN ordinal = '{intent.ordinal}' AND evidence = X'{evidence}'
          THEN 'registered:' || request_id ELSE 'conflict' END
        FROM hydra_realization_intents WHERE invocation = '{attempt.invocation}'
          AND attempt_number = '{attempt.number}' AND job_name = X'{name}' AND selection = X'{selection}'),
        (SELECT 'exhausted' FROM hydra_realization_range WHERE singleton = 1 AND exhausted = 1));"
  let body := String.intercalate "\n" stmts.toList
  let sql := s!"BEGIN IMMEDIATE; {guardSql}\n{body}\nCOMMIT;"
  let lines := (← Hydra.Sql.SQLite.queryStrictPooled executable database sql
    "SQLite realization registry command failed").splitOn "\n"
  unless lines.length == intents.size do
    throw (IO.userError "unexpected batch registration reply count from SQLite")
  lines.toArray.mapM (decodeResult decodeRequest)

/-- SQL projection of intent rows for registry and joined snapshot reads.
Use `decodeSelections` to recover the original keys and evidence. -/
public def selectionColumns : String := "
    SELECT invocation || ':' || attempt_number || ':' || lower(hex(job_name)) || ':'
      || lower(hex(selection)) || ':' || ordinal || ':' || lower(hex(evidence)) || ':' || request_id"

/-- Decode rows projected by `selectionColumns`, including this registry's
signed representation of unsigned request identifiers. -/
public def decodeSelections (rows : String) : IO (Array (SelectedIntent × Hydra.Completion.Key)) :=
  decodeInventory decodeRequest rows

public def selectionRows : String :=
  selectionColumns ++ " FROM hydra_realization_intents"

private def readRows (executable database : System.FilePath) (suffix : String) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeSelections (← query executable database (selectionRows ++ suffix))

/-- Read the upper bound using the caller's SQLite snapshot checks. -/
public def lastRequestUsing (execute : String → IO String) : IO (Option UInt64) := do
  Hydra.Sql.parseOptionalLine
    (← execute "SELECT request_id FROM hydra_realization_intents ORDER BY request_id DESC LIMIT 1;")
    decodeRequest

/-- The last committed key at this snapshot, without loading the intent's evidence. -/
public def lastRequest (executable database : System.FilePath) : IO (Option UInt64) :=
  lastRequestUsing (queryPooled executable database ·)

/-- Read an indexed page using the caller's SQLite snapshot checks. -/
public def pageUsing (execute : String → IO String) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  let suffix := after.elim "" fun request => s!" WHERE request_id > {encodeRequest request}"
  decodeSelections (← execute (selectionRows ++ suffix ++ s!" ORDER BY request_id LIMIT {min limit 256};"))

/-- Read up to one indexed keyset page of realization registrations. The
private signed representation preserves the ordering of the original IDs. -/
public def page (executable database : System.FilePath) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) :=
  pageUsing (queryPooled executable database ·) after limit

/-- Observe the selected intents attributed to this evaluation attempt in
registration order, independently of any admission or dispatch decisions. -/
public def byAttempt (executable database : System.FilePath) (attempt : Hydra.Evaluator.Journal.Attempt) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeSelections (← queryPooled executable database (selectionRows ++ s!"
    WHERE invocation = '{attempt.invocation}' AND attempt_number = '{attempt.number}' ORDER BY request_id;"))

/-- Recover the exact original registration for an already prepared key. -/
public def byKey (executable database : System.FilePath) (key : Hydra.Completion.Key) :
    IO (Option SelectedIntent) := do
  if key.generation != 0 then return none
  let rows ← decodeSelections (← queryPooled executable database (selectionRows ++ s!" WHERE request_id = {encodeRequest key.request};"))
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
  let database ← Hydra.Sql.SQLite.absoluteDatabasePath database
  let sql := schema ++ s!"
    INSERT INTO hydra_realization_range (singleton, first_request, last_request, next_request)
    VALUES (1, {first}, {last}, {first}) ON CONFLICT (singleton) DO NOTHING;
    SELECT CASE WHEN first_request = {first} AND last_request = {last}
      THEN 'ready' ELSE 'range-mismatch' END
    FROM hydra_realization_range WHERE singleton = 1;
    COMMIT;"
  unless (← queryPooled executable database sql (create := true)) == "delete\nready" do
    throw (IO.userError "SQLite realization registry journal mode or request-ID interval changed")
  return {
    ensure := ensure executable database ""
    ensureBatch? := some (ensureBatch executable database "")
    observe := readRows executable database " ORDER BY request_id;"
  }

end Hydra.Controller.SQLiteRealizationRegistration
