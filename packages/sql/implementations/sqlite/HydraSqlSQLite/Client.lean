module

public import Init.System.IO
import HydraSql.Batch

/-! Shared SQLite command execution for journals and registries. -/

namespace Hydra.Sql

/-- Run a read-only SQLite batch against an existing database. Ignore the
user's startup file and reject warnings as well as unsuccessful exits. -/
public def readOnlySQLite (sqlite file : System.FilePath) (sql : String) : IO String :=
  Sql.runInput sqlite #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", ".timeout 5000", "-ifexists", "-readonly", "--", file.toString] sql (rejectStderr := true)

end Hydra.Sql

namespace Hydra.Sql.SQLite

private def run (executable database : System.FilePath) (sql : String)
    (create : Bool) (setup : String := "") (busyMs : Nat := 5000) : IO String := do
  -- The SQLite 3.53.1 shell can continue within a single SQL argument
  -- after a failed CHECK even with -bail. A separate argument or
  -- complete input line terminates
  -- before either payload transport when the transaction guard fails.
  let pragmas := "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n"
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", s!".timeout {busyMs}"]
  let options := if create then options else options.push "-ifexists"
  let args := options ++ #["--", database.toString]
  let header := pragmas ++ setup
  if header.utf8ByteSize + sql.utf8ByteSize < 64 * 1024 then
    let args := if setup.isEmpty then args.push (header ++ sql) else args ++ #[header, sql]
    Sql.run executable args (rejectStderr := true)
  else
    Sql.runInput executable args (header ++ "\n" ++ sql) (rejectStderr := true)

/-- Run one SQLite batch with the same connection settings for both input
transports. Send large batches over standard input to fit OS argument limits. -/
public def query (executable database : System.FilePath) (sql : String)
    (create := false) : IO String :=
  run executable database sql create

/-- Resolve a relative database path against the process's working directory. -/
public def absoluteDatabasePath (database : System.FilePath) : IO System.FilePath := do
  if database.isAbsolute then return database
  return (← IO.currentDir) / database

/-- Create or open a database and apply its schema in DELETE journal mode. -/
public def initializeStore (executable database : System.FilePath) (schema : String) :
    IO System.FilePath := do
  let database ← absoluteDatabasePath database
  let journalMode ← query executable database ("PRAGMA journal_mode = DELETE;\n" ++ schema)
    (create := true)
  unless journalMode == "delete" do
    throw (IO.userError "SQLite database requires DELETE journal mode")
  return database

end Hydra.Sql.SQLite

namespace Hydra.Completion.Sql

export Hydra.Sql (readOnlySQLite)

end Hydra.Completion.Sql
