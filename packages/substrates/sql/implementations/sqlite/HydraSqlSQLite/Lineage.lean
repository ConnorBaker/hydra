module

public import HydraSqlSQLite.Client
import all HydraSqlSQLite.Client
import HydraSql.Batch

/-! Transaction guards for SQLite histories with a singleton lineage row. -/

namespace Hydra.Sql.SQLite.Lineage

public def validPrefix (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_')

private def setup (domain identity begin condition : String) : IO String := do
  unless validPrefix domain && identity.utf8ByteSize == 64 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "invalid SQLite ledger identity")
  let guard := s!"
    CREATE TEMP TABLE hydra_lineage_guard (matches INTEGER NOT NULL CHECK (matches = 1));
    INSERT INTO hydra_lineage_guard SELECT EXISTS (
      SELECT 1 FROM {domain}_lineage WHERE singleton = 1 AND identity = X'{identity}' AND ({condition}));"
  return "PRAGMA temp_store = MEMORY;\n" ++ begin ++ guard

private def runGuarded (domain identity : String) (executable database : System.FilePath)
    (begin : String) (commands : Array String) (busyMs : Nat) (condition : String) : IO String := do
  let hdr ← setup domain identity begin condition
  if ← Hydra.Sql.SQLite.useFfi executable then
    let sql := hdr ++ "\n" ++ String.intercalate "\n" commands.toList
    Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines database sql
      (create := false) (readOnly := false)
      (busyMs := (min busyMs 2147483647).toUInt32) (foreignKeys := true)
  else
    Hydra.Sql.SQLite.run executable database commands false hdr busyMs

private def transaction (sql : String) : String × String :=
  -- Each adapter batch is either one explicit transaction or a single
  -- statement. Keep the guard under the original transaction's lock.
  let body := sql.trimAsciiStart.toString
  if body.startsWith "BEGIN IMMEDIATE;" then
    ("BEGIN IMMEDIATE;", (body.drop "BEGIN IMMEDIATE;".length).toString)
  else if body.startsWith "BEGIN;" then
    ("BEGIN;", (body.drop "BEGIN;".length).toString)
  else
    let begin := if body.startsWith "SELECT" then "BEGIN;" else "BEGIN IMMEDIATE;"
    (begin, body ++ "\nCOMMIT;")

/-- Check the expected lineage and an adapter predicate under the same lock
as a single statement or an explicit BEGIN or BEGIN IMMEDIATE transaction.
The adapter supplies trusted SQL and its fixed table prefix. -/
public def guarded (domain identity : String) (executable database : System.FilePath)
    (sql : String) (busyMs : Nat := 5000) (condition : String := "1") : IO String := do
  let (begin, command) := transaction sql
  runGuarded domain identity executable database begin #[command] busyMs condition

/-- Guard a transaction sent line by line. Each statement must end on its
own line. Require the shell's completion marker after the commit. -/
public def guardedLines (domain identity : String) (executable database : System.FilePath)
    (sql : String) : IO String := do
  let (begin, command) := transaction sql
  let header ← setup domain identity begin "1"
  if ← Hydra.Sql.SQLite.useFfi executable then
    Hydra.Sql.SQLiteFfi.Pool.pooledQueryLines database (header ++ "\n" ++ command)
      (create := false) (readOnly := false) (busyMs := 5000) (foreignKeys := true)
  else
    queryLines executable database (header ++ "\n" ++ command)

/-- Run complete statements under one pinned write lock. The shell reaches
the separate commit only if every earlier command succeeded. -/
public def guardedWrite (domain identity : String) (executable database : System.FilePath)
    (statements : Array String) : IO String :=
  runGuarded domain identity executable database "BEGIN IMMEDIATE;" (statements.push "COMMIT;") 5000 "1"

end Hydra.Sql.SQLite.Lineage
