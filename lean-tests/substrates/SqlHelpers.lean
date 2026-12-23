import HydraSqlApi.Reply
import HydraSqlPostgres.Transaction

open Hydra.Sql
open Hydra.Sql.Postgres

private def require (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"SqlHelpers FAIL: {msg}")

private def requireFailure {α : Type} (act : IO α) (msg : String) : IO Unit := do
  match ← act.toBaseIO with
  | .ok _ => throw (IO.userError s!"SqlHelpers FAIL (expected error): {msg}")
  | .error _ => pure ()

public def main : IO Unit := do
  require (nonEmptyLines "a\n\nb\n" == ["a", "b"]) "nonEmptyLines"

  require ((← parseNatIO "nat" "0") == 0) "parseNatIO 0"
  require ((← parseNatIO "nat" "42") == 42) "parseNatIO 42"
  for bad in ["", "007", "01", "-1", "+1", "42a"] do
    requireFailure (parseNatIO "nat" bad) s!"parseNatIO {repr bad}"

  require ((← parseOptionalNatIO "optNat" "") == none) "parseOptionalNatIO empty"
  require ((← parseOptionalNatIO "optNat" "7") == some 7) "parseOptionalNatIO 7"
  requireFailure (parseOptionalNatIO "optNat" "07") "parseOptionalNatIO 07"

  require ((← decodeTextBlobIO "blob" "6869") == "hi") "decodeTextBlobIO hi"
  requireFailure (decodeTextBlobIO "blob" "6") "decodeTextBlobIO odd hex"
  requireFailure (decodeTextBlobIO "blob" "ff") "decodeTextBlobIO invalid UTF-8"

  let arr ← decodeJsonArr "arr" "[1, \"x\"]"
  require (arr.size == 2) "decodeJsonArr"
  requireFailure (decodeJsonArr "arr" "{}") "decodeJsonArr object"

  require ((← decodeJsonUInt64 (Lean.toJson "42")) == 42) "decodeJsonUInt64 42"
  requireFailure (decodeJsonUInt64 (Lean.toJson (42 : Nat))) "decodeJsonUInt64 nat"
  requireFailure (decodeJsonUInt64 (Lean.toJson "18446744073709551616")) "decodeJsonUInt64 overflow"

  require ((← parseSingleLine "single" "\n42\n" (parseNatIO "nat")) == 42) "parseSingleLine"
  requireFailure (parseSingleLine "single" "" (parseNatIO "nat")) "parseSingleLine empty"
  requireFailure (parseSingleLine "single" "1\n2" (parseNatIO "nat")) "parseSingleLine two lines"

  require ((← parseOptionalLine "" pure) == none) "parseOptionalLine empty"
  require ((← parseOptionalLine "hello" pure) == some "hello") "parseOptionalLine hello"
  requireFailure (parseOptionalLine "\n42\n" pure) "parseOptionalLine surrounding newlines"
  requireFailure (parseOptionalLine "a\nb" pure) "parseOptionalLine embedded newline"

  require ((← parseLines "1\n\n2\n" (parseNatIO "nat")) == #[1, 2]) "parseLines"

  require (sqlQuote "a'b''c" == "a''b''''c") "sqlQuote"
  require (sqlTextLiteral "a'b" == "'a''b'") "sqlTextLiteral"
  match sqlTextLiteral? "a'b" with
  | .ok "'a''b'" => pure ()
  | .ok v => throw (IO.userError s!"SqlHelpers FAIL: sqlTextLiteral? unexpected ok: {repr v}")
  | .error e => throw (IO.userError s!"SqlHelpers FAIL: sqlTextLiteral? failed: {e}")
  match sqlTextLiteral? "a\x00b" with
  | .error _ => pure ()
  | .ok v => throw (IO.userError s!"SqlHelpers FAIL: sqlTextLiteral? accepted NUL: {repr v}")
  require (sqlOptTextLiteral none == "NULL") "sqlOptTextLiteral none"
  require (sqlOptTextLiteral (some "x'y") == "'x''y'") "sqlOptTextLiteral some"

  let called ← IO.mkRef false
  let roTx := readOnlyTx "read-only only" fun sql => do
    called.set true
    return sql
  require ((← roTx "SELECT 1;" true) == "SELECT 1;") "readOnlyTx true"
  require (← called.get) "readOnlyTx callback invoked"
  called.set false
  requireFailure (roTx "INSERT INTO t VALUES (1);" false) "readOnlyTx false"
  require (!(← called.get)) "readOnlyTx false skipped callback"

  let guardSql := primaryWriteGuard "can't \x00 write"
  require (!guardSql.contains '\x00') "primaryWriteGuard stripped NUL"
  require (guardSql.contains "can''t  write") "primaryWriteGuard escaped quote"
  let tagGuard := primaryWriteGuard "x$writer$; DROP TABLE foo; --"
  require (tagGuard.startsWith "DO $writer1$ BEGIN") "primaryWriteGuard rotated delimiter"
  require (tagGuard.endsWith "END $writer1$;") "primaryWriteGuard matched rotated delimiter"

  IO.println "SqlHelpers: all reply and transaction helper tests passed"
