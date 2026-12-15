module

public import HydraSqlSQLite.Client
import all HydraSqlSQLite.Client
import HydraSql.Batch

/-! Transaction guards for SQLite histories with a singleton lineage row. -/

namespace Hydra.Sql.SQLite.Lineage

public def validPrefix (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_')

/-- Check the expected lineage and an adapter predicate under the same lock
as a single statement or an explicit BEGIN or BEGIN IMMEDIATE transaction.
The adapter supplies trusted SQL and its fixed table prefix. -/
public def guarded (domain identity : String) (executable database : System.FilePath)
    (sql : String) (busyMs : Nat := 5000) (condition : String := "1") : IO String := do
  unless validPrefix domain && identity.utf8ByteSize == 64 && (Sql.decodeBlob identity).isSome do
    throw (IO.userError "invalid SQLite ledger identity")
  let guard := s!"
    CREATE TEMP TABLE hydra_lineage_guard (matches INTEGER NOT NULL CHECK (matches = 1));
    INSERT INTO hydra_lineage_guard SELECT EXISTS (
      SELECT 1 FROM {domain}_lineage WHERE singleton = 1 AND identity = X'{identity}' AND ({condition}));"
  -- Each adapter batch is either one explicit transaction or a single
  -- statement. Keep the guard under the original transaction's lock.
  let body := sql.trimAsciiStart.toString
  let (begin, command) := if body.startsWith "BEGIN IMMEDIATE;" then
      ("BEGIN IMMEDIATE;", (body.drop "BEGIN IMMEDIATE;".length).toString)
    else if body.startsWith "BEGIN;" then
      ("BEGIN;", (body.drop "BEGIN;".length).toString)
    else
      let begin := if body.startsWith "SELECT" then "BEGIN;" else "BEGIN IMMEDIATE;"
      (begin, body ++ "\nCOMMIT;")
  Hydra.Sql.SQLite.run executable database command false ("PRAGMA temp_store = MEMORY;\n" ++ begin ++ guard) busyMs

end Hydra.Sql.SQLite.Lineage
