module

public import Init.System.IO
public import HydraSqlApi.Batch
public import HydraSqlApi.Reply
public import HydraSqlPostgres.Codec
import HydraFoundationIo.Process
import HydraSql.Batch

/-! PostgreSQL transactions against one configured client. The caller selects
the writer and supplies trusted SQL. A failed client observation can leave
the outcome of a submitted commit uncertain. -/

namespace Hydra.Sql.Postgres

/-- Execute trusted adapter SQL in one PostgreSQL transaction. The boolean
requests a read-only transaction. -/
public abbrev Transaction := Hydra.Sql.Transaction

/-- Standard durability and search-path prelude for a PostgreSQL transaction. -/
public def beginTransactionSql (readOnly : Bool) (repeatableRead : Bool := false) : String :=
  Hydra.Sql.beginTransactionSql readOnly repeatableRead

/-- Standard non-interactive batch flags for `psql` subprocess invocations. -/
public def batchArgs : Array String :=
  #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only", "--set", "ON_ERROR_STOP=1"]

/-- Execute discrete PostgreSQL commands via `psql` with `batchArgs`, optional
`statement_timeout` and `lock_timeout` session settings, and strict stderr
rejection. -/
public def runPsqlCommands (psql : System.FilePath) (database : String)
    (commands : Array String)
    (statementTimeout : Option String := none)
    (lockTimeout : Option String := none)
    (connectTimeoutSec : Nat := 5)
    (errorPrefix : String := "PostgreSQL command failed") : IO String := do
  let mut prelude := "SET client_min_messages = warning;"
  if let some st := statementTimeout then
    let lit ← IO.ofExcept (Hydra.Sql.sqlTextLiteral? st)
    prelude := s!"{prelude} SET statement_timeout = {lit};"
  if let some lt := lockTimeout then
    let lit ← IO.ofExcept (Hydra.Sql.sqlTextLiteral? lt)
    prelude := s!"{prelude} SET lock_timeout = {lit};"
  let args := batchArgs ++ #["--dbname", database, "--command", prelude]
  let args := commands.foldl (fun acc command => acc.push "--command" |>.push command) args
  try
    Sql.runConfigured
      { cmd := psql.toString, args, env := #[("PGCONNECT_TIMEOUT", some (toString connectTimeoutSec))] }
      (rejectStderr := true)
  catch err =>
    throw (IO.userError s!"{errorPrefix}: {err}")

private def commitMarker : String := "hydra-journal-committed"

private def batch (client : IO.Process.SpawnArgs) (statement : String) (readOnly : Bool)
    (repeatableReadOnReadOnly : Bool := false) (confirmCommit : Bool := false) :
    IO.Process.SpawnArgs × String :=
  let level := if readOnly && repeatableReadOnReadOnly then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let sentinel := if confirmCommit then s!"SELECT '{commitMarker}';\n" else ""
  let input := s!"SET client_min_messages = warning;
BEGIN ISOLATION LEVEL {level} {access};
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL synchronous_commit = on;
{statement};
COMMIT;
{sentinel}"
  ({ client with args := client.args ++ batchArgs ++ #["--file", "-"] }, input)

private def runConfirmed (args : IO.Process.SpawnArgs) (input : String) : IO String := do
  let out ← Sql.runConfiguredInput args input (rejectStderr := true)
  if out == commitMarker then
    return ""
  else if out.endsWith s!"\n{commitMarker}" then
    return (out.dropEnd (commitMarker.length + 1)).trimAscii.toString
  else
    throw (IO.userError "missing PostgreSQL commit confirmation")

/-- Execute trusted adapter SQL with the configured client, passing the
transaction on standard input so evidence need not fit one process argument. -/
public def transactionOn (client : IO.Process.SpawnArgs) : Transaction := fun statement readOnly => do
  let (args, input) := batch client statement readOnly false (confirmCommit := false)
  Sql.runConfiguredInput args input (rejectStderr := true)

/-- Execute trusted adapter SQL with the configured client, running read-only
calls at `REPEATABLE READ READ ONLY` so multi-statement reads observe one
consistent snapshot without read-tear, and confirming a post-`COMMIT` sentinel
row on the subprocess path so premature EOF fails closed. -/
public def transactionOnRepeatableRead (client : IO.Process.SpawnArgs) : Transaction :=
  fun statement readOnly => do
    let (args, input) := batch client statement readOnly true (confirmCommit := true)
    runConfirmed args input

/-- Read trusted SQL through one direct psql process. The absolute monotonic
deadline covers connection, statement and pipe waits. Never use cancellation
of a read to infer the outcome of a submitted write. -/
public def readUntilOn (client : IO.Process.SpawnArgs) (deadline : Nat) (sql : String) :
    IO String := do
  let expired := IO.userError "PostgreSQL read deadline expired"
  let budget := deadline - (← IO.monoMsNow)
  if budget == 0 then throw expired
  let (args, input) := batch client s!"SET LOCAL statement_timeout = {min budget 2147483647};\n{sql}" true
  -- Kill without blocking wait/joins in `finally` so latency-bounded reads stay bounded.
  let res ← Hydra.Process.runChildUntil
    { args with setsid := false }
    (fun h => h.readToEnd)
    (fun h => h.readToEnd)
    (deadline? := some deadline)
    (stdin? := some input.toUTF8)
    (pollMs := 5)
    (expired := expired)
    (teardown := .killNoWait)
  if res.exitCode != 0 then
    throw (IO.userError s!"PostgreSQL read exited with status {res.exitCode}")
  unless res.stderr.trimAscii.isEmpty do
    throw (IO.userError "uncertain PostgreSQL read")
  return res.stdout.trimAscii.toString

/-- Wrap a read-only SQL callback so accidental write calls fail before reaching `read`. -/
public def readOnlyTx (message : String) (read : String → IO String) : Transaction :=
  fun sql readOnly => do
    unless readOnly do throw (IO.userError message)
    read sql

/-- SQL `DO` guard asserting that the PostgreSQL session is a writable primary. -/
public def primaryWriteGuard (message : String := "expected a writable primary") : String :=
  let safe := Hydra.Sql.sqlQuote (message.replace "\x00" "")
  let tag := dollarQuoteTag safe "writer"
  s!"DO {tag} BEGIN
  IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
    RAISE EXCEPTION '%', '{safe}';
  END IF;
END {tag};"

end Hydra.Sql.Postgres
