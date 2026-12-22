module

public import Init.System.IO
import HydraSql.Batch

/-! PostgreSQL transactions against one configured client. The caller selects
the writer and supplies trusted SQL. A failed client observation can leave
the outcome of a submitted commit uncertain. -/

namespace Hydra.Sql.Postgres

/-- Execute trusted adapter SQL in one PostgreSQL transaction. The boolean
requests a read-only transaction. -/
public abbrev Transaction := String → Bool → IO String

/-- Standard durability and search-path prelude for a PostgreSQL transaction. -/
public def beginTransactionSql (readOnly : Bool) (repeatableRead : Bool := false) : String :=
  let level := if repeatableRead then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {level} {access}; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;"

private def batchArgs : Array String :=
  #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only", "--set", "ON_ERROR_STOP=1"]

private def batch (client : IO.Process.SpawnArgs) (statement : String) (readOnly : Bool)
    (repeatableReadOnReadOnly : Bool := false) :
    IO.Process.SpawnArgs × String :=
  let level := if readOnly && repeatableReadOnReadOnly then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let input := s!"SET client_min_messages = warning;
BEGIN ISOLATION LEVEL {level} {access};
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL synchronous_commit = on;
{statement};
COMMIT;\n"
  ({ client with args := client.args ++ batchArgs ++ #["--file", "-"] }, input)

/-- Execute trusted adapter SQL with the configured client, passing the
transaction on standard input so evidence need not fit one process argument. -/
public def transactionOn (client : IO.Process.SpawnArgs) : Transaction := fun statement readOnly => do
  let (args, input) := batch client statement readOnly false
  Sql.runConfiguredInput args input (rejectStderr := true)

/-- Execute trusted adapter SQL with the configured client, running read-only
calls at `REPEATABLE READ READ ONLY` so multi-statement reads observe one
consistent snapshot without read-tear. -/
public def transactionOnRepeatableRead (client : IO.Process.SpawnArgs) : Transaction :=
  fun statement readOnly => do
    let (args, input) := batch client statement readOnly true
    Sql.runConfiguredInput args input (rejectStderr := true)

/-- Read trusted SQL through one direct psql process. The absolute monotonic
deadline covers connection, statement and pipe waits. Never use cancellation
of a read to infer the outcome of a submitted write. -/
public def readUntilOn (client : IO.Process.SpawnArgs) (deadline : Nat) (sql : String) :
    IO String := do
  let expired := IO.userError "PostgreSQL read deadline expired"
  let budget := deadline - (← IO.monoMsNow)
  if budget == 0 then throw expired
  let (args, input) := batch client s!"SET LOCAL statement_timeout = {min budget 2147483647};\n{sql}" true
  if (← IO.monoMsNow) ≥ deadline then throw expired
  let (stdin, child) ← (← IO.Process.spawn { args with
    stdin := .piped, stdout := .piped, stderr := .piped, setsid := false }).takeStdin
  try
    -- As in IO.Process.binOutput, the writer owns the last stdin handle.
    -- Read both streams concurrently even while a large request is blocked.
    let written ← IO.asTask (prio := .dedicated) do
      stdin.write input.toUTF8
      stdin.flush
    let out ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
    let err ← IO.asTask child.stderr.readToEnd (prio := .dedicated)
    repeat
      let remaining := deadline - (← IO.monoMsNow)
      if remaining == 0 then throw expired
      if let some code ← child.tryWait then
        if code != 0 then throw (IO.userError s!"PostgreSQL read exited with status {code}")
        if (← IO.hasFinished written) && (← IO.hasFinished out) && (← IO.hasFinished err) then
          IO.ofExcept (← IO.wait written)
          unless (← IO.ofExcept (← IO.wait err)).trimAscii.isEmpty do
            throw (IO.userError "uncertain PostgreSQL read")
          let result := (← IO.ofExcept (← IO.wait out)).trimAscii.toString
          if (← IO.monoMsNow) ≥ deadline then throw expired
          return result
      IO.sleep (min remaining 5).toUInt32
    throw expired
  finally
    -- No-op after exit. Killing the single client closes the other pipe ends.
    -- Lean's event loop reaps it without an unbounded wait on this request.
    child.kill

/-- Run a bounded command using separate psql arguments for the transaction
boundaries. Return its output only after the client acknowledges COMMIT. -/
public def commandTransaction (client : IO.Process.SpawnArgs) : Transaction := fun command readOnly =>
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let args := client.args ++ batchArgs ++ #[
    "--command", "SET client_min_messages = warning",
    "--command", s!"BEGIN ISOLATION LEVEL READ COMMITTED {access}",
    "--command", "SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on",
    "--command", command,
    "--command", "COMMIT"
  ]
  Sql.runConfigured { client with args } (rejectStderr := true)

/-- Wrap a read-only SQL callback so accidental write calls fail before reaching `read`. -/
public def readOnlyTx (message : String) (read : String → IO String) : Transaction :=
  fun sql readOnly => do
    unless readOnly do throw (IO.userError message)
    read sql

/-- SQL `DO` guard asserting that the PostgreSQL session is a writable primary. -/
public def primaryWriteGuard (message : String := "expected a writable primary") : String :=
  let safe := (message.replace "\x00" "").replace "'" "''"
  s!"DO $writer$ BEGIN
  IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
    RAISE EXCEPTION '{safe}';
  END IF;
END $writer$;"

end Hydra.Sql.Postgres

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Postgres

export Hydra.Sql.Postgres (Transaction transactionOn commandTransaction)

end Hydra.Completion.Postgres
