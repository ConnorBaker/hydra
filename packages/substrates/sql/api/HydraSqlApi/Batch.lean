module

public import Init.System.IO
import HydraFoundation.Hex

/-! Pure hexadecimal BLOB codecs and transaction primitives shared across SQL adapters. -/

namespace Hydra.Sql

/-- Execute trusted adapter SQL in one transaction. The boolean requests a
read-only transaction. -/
public abbrev Transaction := String → Bool → IO String

/-- Standard durability and search-path prelude for a PostgreSQL transaction. -/
public def beginTransactionSql (readOnly : Bool) (repeatableRead : Bool := false) : String :=
  let level := if repeatableRead then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {level} {access}; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;"

/-- Recover bytes from the lowercase hexadecimal representation emitted by SQL. -/
public def decodeBlob (encoded : String) : Option ByteArray :=
  Hex.decode encoded

/-- Recover bytes from lowercase hexadecimal or throw an I/O error with `message`. -/
public def decodeBlobIO (message : String) (encoded : String) : IO ByteArray := do
  let some bytes := decodeBlob encoded | throw (IO.userError message)
  return bytes

/-- Encode bytes for use in a hexadecimal SQL blob literal. -/
public def encodeBlob (bytes : ByteArray) : String :=
  Hex.encode bytes

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (encodeBlob decodeBlob decodeBlobIO)

end Hydra.Completion.Sql
