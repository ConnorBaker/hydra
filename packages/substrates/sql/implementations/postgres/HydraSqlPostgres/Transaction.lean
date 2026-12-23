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

private def writerTag (body : String) : String :=
  let rec go (n fuel : Nat) : String :=
    let tag := if n == 0 then "$writer$" else s!"$writer{n}$"
    match fuel with
    | 0 => tag
    | fuel + 1 => if body.contains tag then go (n + 1) fuel else tag
  go 0 (body.length + 1)

/-- SQL `DO` guard asserting that the PostgreSQL session is a writable primary. -/
public def primaryWriteGuard (message : String := "expected a writable primary") : String :=
  let safe := (message.replace "\x00" "").replace "'" "''"
  let tag := writerTag safe
  s!"DO {tag} BEGIN
  IF pg_is_in_recovery() OR current_setting('default_transaction_read_only') <> 'off' THEN
    RAISE EXCEPTION '%', '{safe}';
  END IF;
END {tag};"

end Hydra.Sql.Postgres
