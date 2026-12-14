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

private def batchArgs : Array String :=
  #["--no-psqlrc", "--no-password", "--quiet", "--no-align", "--tuples-only", "--set", "ON_ERROR_STOP=1"]

/-- Execute trusted adapter SQL with the configured client, passing the
transaction on standard input so evidence need not fit one process argument. -/
public def transactionOn (client : IO.Process.SpawnArgs) : Transaction := fun statement readOnly => do
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  let input := s!"SET client_min_messages = warning;
BEGIN ISOLATION LEVEL READ COMMITTED {access};
SET LOCAL search_path = pg_catalog, pg_temp;
SET LOCAL synchronous_commit = on;
{statement};
COMMIT;\n"
  Sql.runConfiguredInput { client with args := client.args ++ batchArgs ++ #["--file", "-"] }
    input (rejectStderr := true)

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

end Hydra.Sql.Postgres

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Postgres

export Hydra.Sql.Postgres (Transaction transactionOn commandTransaction)

end Hydra.Completion.Postgres
