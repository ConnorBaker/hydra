module

public import Init.System.IO
public import HydraSql.Batch
public import HydraSqlSQLiteFfi.Pool

/-! Shared SQLite command execution for journals and registries. -/

namespace Hydra.Sql.SQLite

/-- Whether a configured SQLite executable should use the persistent in-process
`libsqlite3` C-FFI connection pool. Custom wrapper scripts (such as fault
injection hooks), `HYDRA_TEST_SHARD_CUT_SQLITE`, and `HYDRA_SQL_DISABLE_FFI`
transparently fall back to spawning `sqlite3`. -/
public def useFfi (executable : System.FilePath) : IO Bool := do
  unless executable.fileName == some "sqlite3" do
    return false
  if (← IO.getEnv "HYDRA_TEST_SHARD_CUT_SQLITE").isSome then
    return false
  return (← IO.getEnv "HYDRA_SQL_DISABLE_FFI").isNone

/-- Standard SQLite durability PRAGMAs (`synchronous = EXTRA`, optional `foreign_keys = ON`). -/
@[expose] public def durabilityPragmas (foreignKeys : Bool := true) : String :=
  if foreignKeys then
    "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;"
  else
    "PRAGMA synchronous = EXTRA;"

/-- SQLite transaction runner `(sql, readOnly) → IO String` matching `Postgres.Transaction`. -/
public abbrev Transaction := String → Bool → IO String

/-- Standard batch arguments for the SQLite CLI. -/
@[expose] public def batchArgs (database : System.FilePath)
    (create : Bool := false) (readOnly : Bool := false) (busyMs : Nat := 5000) :
    Array String :=
  let timeout := if busyMs == 5000 then ".timeout 5000" else s!".timeout {busyMs}"
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", timeout]
  let options := if create then options else options.push "-ifexists"
  let options := if readOnly then options.push "-readonly" else options
  options ++ #["--", database.toString]

/-- Execute a SQLite stdin batch and reject both nonzero exit status and
any stderr warning. -/
@[expose] public def runStrictInput (executable database : System.FilePath)
    (input errorPrefix : String) (create : Bool := false) (readOnly : Bool := false) :
    IO String := do
  let args := batchArgs database create readOnly
  let result ← IO.Process.output { cmd := executable.toString, args } (some input)
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"{errorPrefix} (status {result.exitCode})\n{result.stderr}")
  return result.stdout.trimAscii.toString

/-- Execute a SQLite query over stdin with `PRAGMA synchronous = EXTRA;` and
optional `PRAGMA foreign_keys = ON;`. -/
@[expose] public def queryStrict (executable database : System.FilePath)
    (sql errorPrefix : String) (create : Bool := false) (readOnly : Bool := false)
    (foreignKeys : Bool := false) : IO String :=
  let pragmas := if foreignKeys then
    "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n"
  else
    "PRAGMA synchronous = EXTRA;\n"
  runStrictInput executable database (pragmas ++ sql ++ "\n") errorPrefix create readOnly

/-- Run a SQLite batch and verify it reports `delete` journal mode. -/
@[expose] public def requireDeleteMode (executable database : System.FilePath)
    (sql commandErrorPrefix modeError : String)
    (create : Bool := false) (readOnly : Bool := false) (foreignKeys : Bool := false) :
    IO Unit := do
  unless (← queryStrict executable database sql commandErrorPrefix create readOnly foreignKeys) == "delete" do
    throw (IO.userError modeError)

/-- Execute a SQLite query via the persistent `libsqlite3` pool when `useFfi`
permits it, otherwise fall back to spawning `executable`. -/
public def queryStrictPooled (executable database : System.FilePath)
    (sql errorPrefix : String) (create : Bool := false) (readOnly : Bool := false)
    (busyMs : Nat := 5000) (foreignKeys : Bool := true) : IO String := do
  if ← useFfi executable then
    Hydra.Sql.SQLiteFfi.Pool.pooledQueryStrict database sql errorPrefix
      (create := create) (readOnly := readOnly)
      (busyMs := (min busyMs 2147483647).toUInt32) (foreignKeys := foreignKeys)
  else
    let pragmas := if foreignKeys then
      "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n"
    else
      "PRAGMA synchronous = EXTRA;\n"
    let args := batchArgs database create readOnly busyMs
    let result ← IO.Process.output { cmd := executable.toString, args } (some (pragmas ++ sql ++ "\n"))
    unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
      throw (IO.userError s!"{errorPrefix} (status {result.exitCode})\n{result.stderr}")
    return result.stdout.trimAscii.toString

/-- Run a pooled SQLite batch and verify it reports `delete` journal mode. -/
public def requireDeleteModePooled (executable database : System.FilePath)
    (sql commandErrorPrefix modeError : String)
    (create : Bool := false) (readOnly : Bool := false) (foreignKeys : Bool := false) :
    IO Unit := do
  unless (← queryStrictPooled executable database sql commandErrorPrefix create readOnly 5000 foreignKeys) == "delete" do
    throw (IO.userError modeError)

end Hydra.Sql.SQLite

namespace Hydra.Sql

/-- Run a read-only SQLite batch against an existing database. Ignore the
user's startup file and reject warnings as well as unsuccessful exits. -/
public def readOnlySQLite (sqlite file : System.FilePath) (sql : String) : IO String := do
  if ← SQLite.useFfi sqlite then
    SQLiteFfi.Pool.pooledQueryLines file sql
      (create := false) (readOnly := true) (busyMs := 5000)
      (foreignKeys := false) (requireDeleteMode := false)
  else
    Sql.runInput sqlite (SQLite.batchArgs file (readOnly := true)) sql (rejectStderr := true)

end Hydra.Sql

namespace Hydra.Sql.SQLite

private def run (executable database : System.FilePath) (commands : Array String)
    (create : Bool) (setup : String := "") (busyMs : Nat := 5000)
    (lines := false) : IO String := do
  -- SQLite 3.53.3 can continue within a single argument after a
  -- constraint error even with -bail. Keep each supplied command in a
  -- separate argument or on a fresh input line in the same shell.
  let pragmas := "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n"
  let args := batchArgs database create (busyMs := busyMs)
  let header := pragmas ++ setup
  let size := commands.foldl (fun n command => n + command.utf8ByteSize) header.utf8ByteSize
  if !lines && size < 64 * 1024 then
    let args := match setup.isEmpty, commands with
      | true, #[sql] => args.push (header ++ sql)
      | _, _ => args ++ #[header] ++ commands
    Sql.run executable args (rejectStderr := true)
  else
    Sql.runInput executable args (header ++ "\n" ++ String.intercalate "\n" commands.toList)
      (rejectStderr := true)

/-- Run one SQLite batch with the same connection settings for both input
transports. Send large batches over standard input to fit OS argument limits. -/
public def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  if ← useFfi executable then
    Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines database sql
      (create := create) (readOnly := false) (busyMs := 5000)
      (foreignKeys := true) (requireDeleteMode := false)
  else
    run executable database #[sql] create

/-- Force stdin even for short batches so that -bail stops before the next
statement. Each statement must end on its own line. Require a final
marker outside the result alphabet so EOF before COMMIT cannot make a
precommit SELECT alone look like a completed batch. -/
public def queryLines (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  let marker := "hydra-batch-finished"
  let output ← run executable database #[sql ++ s!"\nSELECT '{marker}';\n"] create (lines := true)
  if output = marker then return ""
  unless output.endsWith ("\n" ++ marker) do
    throw (IO.userError "SQLite batch missing completion marker")
  return (output.dropEnd (marker.length + 1)).toString.trimAscii.toString

/-- The exact stdin exchange for an existing file, including the final
statement whose output distinguishes success from premature EOF. -/
public def linesInput (exe db : System.FilePath) (sql : String) : IO String :=
  let marker := "hydra-batch-finished"
  let setup := ""
  Sql.runInput exe (batchArgs db)
    ("PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n" ++ setup ++ "\n" ++
      String.intercalate "\n" [sql ++ s!"\nSELECT '{marker}';\n"]) (rejectStderr := true)

/-- The final marker follows a distinct, ASCII-trimmed reply. -/
public def markedReply (output text : String) : Prop :=
  let marker := "hydra-batch-finished"
  output ≠ marker ∧ output.endsWith ("\n" ++ marker) = true ∧
    (output.dropEnd (marker.length + 1)).toString.trimAscii.toString = text

/-- Resolve a relative database path against the process's working directory. -/
@[expose] public def absoluteDatabasePath (database : System.FilePath) : IO System.FilePath := do
  if database.isAbsolute then return database
  return (← IO.currentDir) / database

/-- Create or open a database and apply its schema in DELETE journal mode. -/
private def initializeUsing (execute : System.FilePath → System.FilePath → String → Bool → IO String)
    (executable database : System.FilePath) (schema : String) :
    IO System.FilePath := do
  let database ← absoluteDatabasePath database
  let journalMode ← execute executable database ("PRAGMA journal_mode = DELETE;\n" ++ schema) true
  unless journalMode == "delete" do
    throw (IO.userError "SQLite database requires DELETE journal mode")
  return database

/-- Create or open a database and apply its schema in DELETE journal mode. -/
public def initializeStore (executable database : System.FilePath) (schema : String) :
    IO System.FilePath :=
  initializeUsing @query executable database schema

/-- Execute a line-oriented SQLite batch with completion-marker verification
via the persistent `libsqlite3` pool when `useFfi` permits it, otherwise fall
back to `queryLines`. -/
public def queryLinesPooled (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  if ← useFfi executable then
    let marker := "hydra-batch-finished"
    let output ← Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines database
      (sql ++ s!"\nSELECT '{marker}';\n")
      (create := create) (readOnly := false) (busyMs := 5000)
      (foreignKeys := true) (requireDeleteMode := false)
    if output = marker then return ""
    unless output.endsWith ("\n" ++ marker) do
      throw (IO.userError "SQLite batch missing completion marker")
    return (output.dropEnd (marker.length + 1)).toString.trimAscii.toString
  else
    queryLines executable database sql create

/-- Apply a schema with each statement terminated on its own line. -/
public def initializeStoreLines (executable database : System.FilePath) (schema : String) :
    IO System.FilePath :=
  initializeUsing @queryLines executable database schema

/-- Apply a schema with each statement terminated on its own line via the
persistent `libsqlite3` pool when `useFfi` permits it. -/
public def initializeStoreLinesPooled (executable database : System.FilePath) (schema : String) :
    IO System.FilePath :=
  initializeUsing @queryLinesPooled executable database schema

/-- Close and evict all cached persistent `libsqlite3` connections opened by this
process so pollers and services release database handles cleanly on shutdown. -/
public def closePool : IO Unit :=
  Hydra.Sql.SQLiteFfi.Pool.closeAll

end Hydra.Sql.SQLite

namespace Hydra.Completion.Sql

export Hydra.Sql (readOnlySQLite)

end Hydra.Completion.Sql
