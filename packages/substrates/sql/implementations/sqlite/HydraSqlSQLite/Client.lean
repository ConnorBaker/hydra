module

public import Init.System.IO
public import HydraSqlApi.Session
public import HydraSql.Batch
public import HydraSqlSQLiteFfi.Pool

/-! Shared SQLite command execution for journals and registries. -/

namespace Hydra.Sql.SQLite

/-- Whether a configured SQLite executable should use the persistent in-process
`libsqlite3` C-FFI connection pool. `HYDRA_TEST_SHARD_CUT_SQLITE` and
`HYDRA_SQL_DISABLE_FFI` fall back to spawning `sqlite3`; fault-injection tests
use `HYDRA_TEST_SQLITE_FAULT` directly around the FFI pool. -/
public def useFfi (executable : System.FilePath) : IO Bool := do
  if executable.fileName != some "sqlite3" then
    return false
  if (← IO.getEnv "HYDRA_TEST_SHARD_CUT_SQLITE").isSome then
    return false
  return (← IO.getEnv "HYDRA_SQL_DISABLE_FFI").isNone

private inductive SqliteFault where
  | redirect (fromDb toDb : String)
  | replace (oldStr newStr : String)
  | delay (needle missedFile resumeFile rereadFile : String)

private def readSqliteFault : IO (Option SqliteFault) := do
  let some spec ← IO.getEnv "HYDRA_TEST_SQLITE_FAULT" | return none
  match spec.splitOn "\t" with
  | ["redirect", fromDb, toDb] => return some (.redirect fromDb toDb)
  | ["replace", oldStr, newStr] => return some (.replace oldStr newStr)
  | ["delay", needle, missedFile, resumeFile, rereadFile] =>
    return some (.delay needle missedFile resumeFile rereadFile)
  | _ => throw (IO.userError s!"invalid HYDRA_TEST_SQLITE_FAULT: {spec}")

private def faultRedirect (database : System.FilePath) (readOnly : Bool) : IO System.FilePath := do
  if readOnly then return database
  let some (.redirect fromDb toDb) ← readSqliteFault | return database
  let toPath := System.FilePath.mk toDb
  if database.toString == fromDb && (← toPath.pathExists) then
    let marker ← IO.FS.Handle.mk (toDb ++ ".used") .writeNew
    marker.flush
    return toPath
  return database

private def faultTransformOutput (sql output : String) (readOnly : Bool) : IO String := do
  match ← readSqliteFault with
  | some (.replace oldStr newStr) =>
    return output.replace oldStr newStr
  | some (.delay needle missedFile resumeFile rereadFile) =>
    if readOnly && sql.contains needle then
      if !output.trimAscii.isEmpty then
        IO.FS.writeFile rereadFile ""
      else
        IO.FS.writeFile missedFile ""
        let deadline := (← IO.monoMsNow) + 20000
        let resumePath := System.FilePath.mk resumeFile
        while !(← resumePath.pathExists) do
          if (← IO.monoMsNow) ≥ deadline then
            throw (IO.userError "competing registration")
          IO.sleep 20
    return output
  | _ => return output

/-- Format raw bytes as a SQLite hexadecimal blob literal `X'...'`. -/
public def sqlBlob (bytes : ByteArray) : String :=
  s!"X'{Hydra.Sql.encodeBlob bytes}'"

/-- Format UTF-8 text as a SQLite hexadecimal blob literal `X'...'`. -/
public def sqlUtf8Blob (text : String) : String :=
  sqlBlob text.toUTF8

/-- Assert a SQL boolean condition inside a SQLite transaction using a temporary
table `CHECK (ok = 1)` constraint with `INSERT OR ROLLBACK` on a separate line
so violation rolls back the active transaction (safe under SQLite 3.53.3 `-bail`
and `queryLines`). -/
public def tempCheck (table cond : String) : String :=
  s!"CREATE TEMP TABLE {table} (ok INTEGER NOT NULL CHECK (ok = 1));\nINSERT OR ROLLBACK INTO {table} VALUES (CASE WHEN {cond} THEN 1 ELSE 0 END);"

/-- Assert a post-write SQL condition by updating an existing `tempCheck` table's
`ok` column, rolling back the transaction if the check fails. -/
public def tempCheckUpdate (table cond : String) : String :=
  s!"UPDATE OR ROLLBACK {table} SET ok = {cond};"

/-- Standard SQLite durability PRAGMAs (`synchronous = EXTRA`, optional `foreign_keys = ON`). -/
@[expose] public def durabilityPragmas (foreignKeys : Bool := true) : String :=
  if foreignKeys then
    "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;"
  else
    "PRAGMA synchronous = EXTRA;"

/-- SQLite transaction runner `(sql, readOnly) → IO String` matching `Postgres.Transaction`. -/
public abbrev Transaction := Hydra.Sql.Transaction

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
    (input errorPrefix : String) (create : Bool := false) (readOnly : Bool := false)
    (busyMs : Nat := 5000) : IO String := do
  let args := batchArgs database create readOnly busyMs
  try
    Sql.runConfiguredInput { cmd := executable.toString, args } input (rejectStderr := true)
  catch err =>
    throw (IO.userError s!"{errorPrefix}\n{err}")

/-- Execute a SQLite query over stdin with `PRAGMA synchronous = EXTRA;` and
optional `PRAGMA foreign_keys = ON;`. -/
@[expose] public def queryStrict (executable database : System.FilePath)
    (sql errorPrefix : String) (create : Bool := false) (readOnly : Bool := false)
    (foreignKeys : Bool := false) : IO String :=
  runStrictInput executable database (durabilityPragmas foreignKeys ++ "\n" ++ sql ++ "\n")
    errorPrefix create readOnly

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
    let target ← faultRedirect database readOnly
    let out ← Hydra.Sql.SQLiteFfi.Pool.pooledQueryStrict target sql errorPrefix
      (create := create) (readOnly := readOnly)
      (busyMs := (min busyMs 2147483647).toUInt32) (foreignKeys := foreignKeys)
    faultTransformOutput sql out readOnly
  else
    runStrictInput executable database (durabilityPragmas foreignKeys ++ "\n" ++ sql ++ "\n")
      errorPrefix create readOnly busyMs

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
    let out ← SQLiteFfi.Pool.pooledQueryLines file sql
      (create := false) (readOnly := true) (busyMs := 5000)
      (foreignKeys := false) (requireDeleteMode := false)
    SQLite.faultTransformOutput sql out true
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
  let pragmas := durabilityPragmas true ++ "\n"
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
    let target ← faultRedirect database false
    let out ← Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines target sql
      (create := create) (readOnly := false) (busyMs := 5000)
      (foreignKeys := true) (requireDeleteMode := false)
    faultTransformOutput sql out false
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
    (durabilityPragmas true ++ "\n" ++ setup ++ "\n" ++
      String.intercalate "\n" [sql ++ s!"\nSELECT '{marker}';\n"]) (rejectStderr := true)

/-- The final marker follows a distinct, ASCII-trimmed reply. -/
public def markedReply (output text : String) : Prop :=
  let marker := "hydra-batch-finished"
  output ≠ marker ∧ output.endsWith ("\n" ++ marker) = true ∧
    (output.dropEnd (marker.length + 1)).toString.trimAscii.toString = text

/-- Resolve a relative database path against the process's working directory. -/
@[expose] public def absoluteDatabasePath (database : System.FilePath) : IO System.FilePath :=
  SQLiteFfi.resolveConfigPath database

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

/-- Execute a line-oriented SQLite batch via the persistent `libsqlite3` pool
when `useFfi` permits it, otherwise fall back to `queryLines` (which verifies
the subprocess completion marker). -/
public def queryLinesPooled (executable database : System.FilePath) (sql : String)
    (create := false) : IO String := do
  if ← useFfi executable then
    let target ← faultRedirect database false
    let out ← Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines target sql
      (create := create) (readOnly := false) (busyMs := 5000)
      (foreignKeys := true) (requireDeleteMode := false)
    faultTransformOutput sql out false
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

private def toSQLiteParam : Hydra.Sql.SqlParam → IO Hydra.Sql.SQLiteFfi.Param
  | .null => pure .null
  | .int64 v => pure (.int v)
  | .text v => pure (.text v)
  | .bytes v => pure (.blob v)
  | .textArray _ => throw (IO.userError "SQLite does not support array bind parameters")

/-- Supply an interactive capability-typed `Hydra.Sql.Session` backed by the
persistent `libsqlite3` pool. -/
public def session (executable database : System.FilePath) (create : Bool := false) :
    Hydra.Sql.Session :=
  ⟨fun readOnly _ act => do
    unless ← useFfi executable do
      throw (IO.userError "SQLite.session requires libsqlite3 FFI (sqlite3 executable without FFI-disable flags)")
    let target ← faultRedirect database readOnly
    Hydra.Sql.SQLiteFfi.Pool.pooledWithTransactionCells target
      (fun q exec => act ⟨fun sql ps => do q sql (← ps.mapM toSQLiteParam), exec⟩)
      (create := create && !readOnly) (readOnly := readOnly) (busyMs := 5000)
      (foreignKeys := true) (requireDeleteMode := false)⟩

end Hydra.Sql.SQLite

namespace Hydra.Completion.Sql

export Hydra.Sql (readOnlySQLite)

end Hydra.Completion.Sql
