module

public import HydraEvaluationPostgres.Journal
public import HydraEvaluationApi.JournalAuthority
public import HydraSqlPostgres.Service
import all HydraEvaluationPostgres.Journal
import all HydraEvaluationApi.JournalAuthority
import HydraSql.Batch

/-! One protected PostgreSQL evaluator journal. Peers share a writer epoch.
Promotion fences stale clients on the preserved history. Deployment must
exclude independently writable copies and protect DDL and the service file. -/

namespace Hydra.Evaluator.PostgresJournal

open Journal Lean

/-- An independently retained libpq service reference and writer generation. -/
public structure Config where
  /-- Fixed service name, with no ambient connection fallback. -/
  service : String
  /-- Absolute path to the protected libpq service file. -/
  serviceFile : System.FilePath
  /-- Shared across all peer evaluators on the current writer. -/
  epoch : UInt64

public instance : ToJson Config where
  toJson c := Json.mkObj [("service", toJson c.service), ("serviceFile", toJson c.serviceFile),
    ("epoch", toJson c.epoch.toNat)]

public instance : FromJson Config where
  fromJson? json := do
    let epoch ← json.getObjValAs? Nat "epoch"
    unless epoch < UInt64.size do throw "invalid PostgreSQL evaluator epoch"
    return ⟨← json.getObjValAs? String "service", ← json.getObjValAs? System.FilePath "serviceFile",
      epoch.toUInt64⟩

private def Config.connection (c : Config) (psql : System.FilePath) : Sql.Postgres.Service :=
  (⟨c.service, c.serviceFile⟩ : Sql.Postgres.ServiceTarget).connection psql

private def Config.target (c : Config) :=
  bytea (toJson (c.service, c.serviceFile.toString)).compress.toUTF8

private def literal (cap : Option Nat) := cap.elim "NULL" toString

/-- Provision exclusively. An existing schema, including an unprotected
journal, cannot acquire a new identity through this operation. -/
public def provision (psql : System.FilePath) (config : Config) (cap : Option Nat := none) :
    IO JournalAuthority.Id := do
  unless config.epoch == 0 do throw (IO.userError "provision the initial evaluator epoch at zero")
  let client ← (config.connection psql).client
  let id ← JournalAuthority.fresh
  let budget := match cap with
    | none => ""
    | some n => s!"
      ALTER TABLE hydra_evaluation_journal.attempts ADD CONSTRAINT source_outcome_budget
        CHECK (octet_length(source)::bigint + coalesce(octet_length(outcome), 0) <= {n});
      ALTER TABLE hydra_evaluation_journal.reports ADD CONSTRAINT report_budget
        CHECK (octet_length(report) <= {n});"
  let reply ← execute client s!"
    DO $install$ BEGIN
      PERFORM pg_advisory_xact_lock(hashtext('hydra_evaluation_journal.schema'));
      IF to_regnamespace('hydra_evaluation_journal') IS NOT NULL THEN
        RAISE EXCEPTION 'existing PostgreSQL evaluator history';
      END IF;
    END $install$;
    {schema}
    {budget}
    CREATE TABLE hydra_evaluation_journal.authority (
      singleton boolean PRIMARY KEY CHECK (singleton),
      identity bytea NOT NULL, target bytea NOT NULL, epoch numeric(20,0) NOT NULL, cap numeric);
    INSERT INTO hydra_evaluation_journal.authority VALUES
      (true, {bytea id.val.toUTF8}, {config.target}, 0, {literal cap});
    SELECT 'installed'" false
  unless reply == "installed" do throw (IO.userError "unconfirmed PostgreSQL evaluator provisioning")
  return id

private def matchesHistory (config : Config) (id : JournalAuthority.Id) (cap : Option Nat) :=
  s!"singleton AND identity = {bytea id.val.toUTF8} AND target = {config.target}
     AND epoch = {config.epoch} AND cap IS NOT DISTINCT FROM {literal cap}
     AND NOT pg_is_in_recovery()"

/-- Advance exactly the configured generation after the storage provider
has excluded the old writer. Never wrap or advance an unexpected epoch. -/
public def advance (psql : System.FilePath) (config : Config) (id : JournalAuthority.Id)
    (cap : Option Nat) : IO UInt64 := do
  unless config.epoch.toNat + 1 < UInt64.size do throw (IO.userError "exhausted evaluator writer epoch")
  let next := config.epoch + 1
  let reply ← execute (← (config.connection psql).client) s!"
    UPDATE hydra_evaluation_journal.authority SET epoch = {next}
      WHERE {matchesHistory config id cap} RETURNING epoch" false
  unless reply == toString next do throw (IO.userError "unconfirmed evaluator epoch change")
  return next

-- READ COMMITTED rechecks a blocked share lock after a concurrent epoch
-- update. Other peers can mutate different attempts concurrently. Reads
-- observe both the pin and every result row at one repeatable snapshot.
private def guarded (client : IO.Process.SpawnArgs) (config : Config)
    (id : JournalAuthority.Id) (cap : Option Nat) : Execute := fun sql ro =>
  let lock := if ro then "" else "FOR SHARE"
  execute client s!"
    DO $verify$ BEGIN
      PERFORM FROM hydra_evaluation_journal.authority
        WHERE {matchesHistory config id cap} {lock};
      IF NOT FOUND OR to_regclass('hydra_evaluation_journal.attempts') IS NULL
          OR to_regclass('hydra_evaluation_journal.reports') IS NULL THEN
        RAISE EXCEPTION 'wrong or stale PostgreSQL evaluator history';
      END IF;
    END $verify$;
    {sql}" ro

/-- Retain a checked, non-rebindable history for both producer and reader. -/
public structure Protected (id : JournalAuthority.Id) where
  private mk ::
  private tx : String → Bool → IO String

variable {id : JournalAuthority.Id}

private def Protected.read (h : Protected id) (sql : String) : IO String :=
  h.tx sql true

/-- Every invocation checks the pinned authority again. The provisioned
constraints enforce the report and combined source/outcome admission caps. -/
public def Protected.store (h : Protected id) : Store ByteArray ByteArray ByteArray :=
  PostgresJournal.store h.tx

/-- Compete with Begin on the very same attempt and epoch. -/
public def Protected.prelaunch (h : Protected id) : Prelaunch ByteArray ByteArray :=
  prelaunchAt h.tx

/-- A qualified read distinguishes absent history from a missing attempt. -/
public def Protected.reader (h : Protected id) : JournalAuthority.Reader id :=
  JournalAuthority.Reader.mk h.store.reader

/-- Inspect the initial source without loading any reports. -/
public def Protected.readBeginSource (h : Protected id) (attempt : Attempt) :
    IO (Option ByteArray) := do
  let value ← h.read s!"SELECT coalesce((SELECT 'source:' || encode(source, 'hex')
    FROM hydra_evaluation_journal.attempts WHERE invocation = {attempt.invocation}
    AND number = {attempt.number}), 'unknown')"
  match value.splitOn ":" with
  | ["unknown"] => return none
  | ["source", source] => return some (← parseHex source)
  | _ => throw (IO.userError "invalid evaluator begin source")

/-- Verify the current protected history without opening an attempt. -/
public def Protected.verify (h : Protected id) : IO Unit := do
  unless (← h.read "SELECT 'verified'") == "verified" do throw (IO.userError "unconfirmed evaluator history")

/-- Reopen only the designated writer, with its exact lifetime admission
policy. Provisioning and epoch changes require separate operations. -/
public def openProtected (psql : System.FilePath) (config : Config) (id : JournalAuthority.Id)
    (serverBytes : Nat) (cap : Option Nat) : IO (Protected id) := do
  if cap.any (· > serverBytes) then throw (IO.userError "evaluation admission exceeds server reconstruction budget")
  let h : Protected id := ⟨guarded (← (config.connection psql).client) config id cap⟩
  h.verify
  return h

end Hydra.Evaluator.PostgresJournal
