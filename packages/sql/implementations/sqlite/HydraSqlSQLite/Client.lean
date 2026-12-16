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

private def run (executable database : System.FilePath) (commands : Array String)
    (create : Bool) (setup : String := "") (busyMs : Nat := 5000)
    (lines := false) : IO String := do
  -- SQLite 3.53.3 can continue within a single argument after a
  -- constraint error even with -bail. Keep each supplied command in a
  -- separate argument or on a fresh input line in the same shell.
  let pragmas := "PRAGMA synchronous = EXTRA; PRAGMA foreign_keys = ON;\n"
  let options := #["-batch", "-bail", "-init", "/dev/null", "-noheader", "-list",
    "-cmd", s!".timeout {busyMs}"]
  let options := if create then options else options.push "-ifexists"
  let args := options ++ #["--", database.toString]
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
    (create := false) : IO String :=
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

/-- Resolve a relative database path against the process's working directory. -/
public def absoluteDatabasePath (database : System.FilePath) : IO System.FilePath := do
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

/-- Apply a schema with each statement terminated on its own line. -/
public def initializeStoreLines (executable database : System.FilePath) (schema : String) :
    IO System.FilePath :=
  initializeUsing @queryLines executable database schema

end Hydra.Sql.SQLite

namespace Hydra.Completion.Sql

export Hydra.Sql (readOnlySQLite)

end Hydra.Completion.Sql
