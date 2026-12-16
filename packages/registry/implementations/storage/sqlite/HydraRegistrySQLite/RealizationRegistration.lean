module

public import HydraRegistryRealizationApi.RealizationRegistration
import HydraRegistryStorage.RealizationRegistration

/-! A durable realization registry in a local SQLite file. The registry owns a
configured request-ID interval. It records accepted intent before scheduling
or granting an assignment. -/

namespace Hydra.Controller.SQLiteRealizationRegistration

open Hydra.Controller.RegistrationSql

/-- The accepted realization enrollment recovered from this registry. -/
public abbrev SelectedIntent := RealizationHandoff.SelectedIntent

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

-- A trusted adapter may assert the source under the write lock before
-- either allocation or replay. The shell reads separate lines with -bail.
private def ensure (executable database : System.FilePath) (guardSql : String)
    (intent : SelectedIntent) :
    IO Hydra.Realization.Registration.Result := do
  let attempt := intent.origin.attempt
  let name := encodeName intent.origin.name
  let selection := encodeHex intent.origin.selection.toUTF8
  let evidence := encodeHex intent.evidence
  let sql := s!"
    BEGIN IMMEDIATE;
    {guardSql}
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

/-- SQL projection of intent rows for registry and joined snapshot reads.
Use `decodeSelections` to recover the original keys and evidence. -/
public def selectionColumns : String := "
    SELECT invocation || ':' || attempt_number || ':' || lower(hex(job_name)) || ':'
      || lower(hex(selection)) || ':' || ordinal || ':' || lower(hex(evidence)) || ':' || request_id"

/-- Decode rows projected by `selectionColumns`, including this registry's
signed representation of unsigned request identifiers. -/
public def decodeSelections (rows : String) : IO (Array (SelectedIntent × Hydra.Completion.Key)) :=
  decodeInventory decodeRequest rows

private def selectionRows : String :=
  selectionColumns ++ " FROM hydra_realization_intents"

private def readRows (executable database : System.FilePath) (suffix : String) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  decodeSelections (← query executable database (selectionRows ++ suffix))

/-- Read the upper bound using the caller's SQLite snapshot checks. -/
public def lastRequestUsing (execute : String → IO String) : IO (Option UInt64) := do
  let row ← execute
    "SELECT request_id FROM hydra_realization_intents ORDER BY request_id DESC LIMIT 1;"
  if row.isEmpty then return none
  some <$> decodeRequest row

/-- The last committed key at this snapshot, without loading the intent's evidence. -/
public def lastRequest (executable database : System.FilePath) : IO (Option UInt64) :=
  lastRequestUsing (fun sql => query executable database sql)

/-- Read an indexed page using the caller's SQLite snapshot checks. -/
public def pageUsing (execute : String → IO String) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) := do
  let suffix := after.elim "" fun request => s!" WHERE request_id > {encodeRequest request}"
  decodeSelections (← execute (selectionRows ++ suffix ++ s!" ORDER BY request_id LIMIT {min limit 256};"))

/-- Read up to one indexed keyset page of realization registrations. The
private signed representation preserves the ordering of the original IDs. -/
public def page (executable database : System.FilePath) (after : Option UInt64) (limit : Nat) :
    IO (Array (SelectedIntent × Hydra.Completion.Key)) :=
  pageUsing (fun sql => query executable database sql) after limit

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
    ensure := ensure executable database ""
    observe := readRows executable database " ORDER BY request_id;"
  }

end Hydra.Controller.SQLiteRealizationRegistration
