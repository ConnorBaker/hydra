module

public import Init.System.IO
public import HydraFoundation.Hex

/-! Pure hexadecimal BLOB codecs and transaction primitives shared across SQL adapters. -/

namespace Hydra.Sql

/-- Execute trusted adapter SQL in one transaction. The boolean requests a
read-only transaction. -/
public abbrev Transaction := String → Bool → IO String

/-- Access mode for a capability-typed SQL transaction handle. -/
public inductive TxAccess where
  /-- Read-only transaction (`BEGIN ... READ ONLY`). -/
  | readOnly
  /-- Read-write transaction (`BEGIN ... READ WRITE`). -/
  | readWrite
  deriving DecidableEq, BEq, Repr

/-- Capability-typed SQL transaction handle parameterized by its access mode. -/
public structure Tx (mode : TxAccess) where
  private mk ::
  runSql : String → IO String

/-- Capability handle for a read-only SQL transaction. -/
public abbrev ReadOnlyTx := Tx .readOnly

/-- Capability handle for a read-write SQL transaction. -/
public abbrev WriteTx := Tx .readWrite

/-- Execute a SQL query against a transaction handle of either access mode. -/
public def Tx.query {mode : TxAccess} (tx : Tx mode) (sql : String) : IO String :=
  tx.runSql sql

/-- Execute a mutating SQL statement against a read-write transaction handle. -/
public def WriteTx.exec (tx : WriteTx) (sql : String) : IO String :=
  tx.runSql sql

/-- Project a legacy boolean-flagged `Transaction` to a read-only handle. -/
public def Transaction.toReadOnly (tx : Transaction) : ReadOnlyTx :=
  ⟨(tx · true)⟩

/-- Project a legacy boolean-flagged `Transaction` to a read-write handle. -/
public def Transaction.toWrite (tx : Transaction) : WriteTx :=
  ⟨(tx · false)⟩

/-- Wrap a raw read-only SQL runner as a `ReadOnlyTx`. -/
public def ReadOnlyTx.ofReader (read : String → IO String) : ReadOnlyTx :=
  ⟨read⟩

/-- Adapt a `ReadOnlyTx` back to a legacy `Transaction`, rejecting write calls
(`ro = false`) with an `IO.userError`. -/
public def ReadOnlyTx.asTransaction (r : ReadOnlyTx)
    (role : String := "read-only transaction") : Transaction :=
  fun sql ro => do
    unless ro do
      throw (IO.userError s!"write rejected on {role}")
    r.runSql sql

/-- Standard durability and search-path prelude for a PostgreSQL transaction. -/
public def beginTransactionSql (readOnly : Bool) (repeatableRead : Bool := false) : String :=
  let level := if repeatableRead then "REPEATABLE READ" else "READ COMMITTED"
  let access := if readOnly then "READ ONLY" else "READ WRITE"
  s!"SET client_min_messages = warning; BEGIN ISOLATION LEVEL {level} {access}; SET LOCAL search_path = pg_catalog, pg_temp; SET LOCAL synchronous_commit = on;"

/-- Recover bytes from the lowercase hexadecimal representation emitted by SQL. -/
@[expose] public def decodeBlob (encoded : String) : Option ByteArray :=
  Hex.decode encoded

/-- Recover bytes from lowercase hexadecimal or return `message`. -/
@[expose] public def decodeBlobPure (message encoded : String) : Except String ByteArray :=
  match Hex.decode encoded with
  | some bytes => .ok bytes
  | none => .error message

/-- Recover bytes from canonical lowercase hexadecimal, optionally requiring an
exact byte length. -/
@[expose] public def decodeBlobExact (encoded : String) (size? : Option Nat := none) : Option ByteArray :=
  Hex.decodeExact encoded size?

/-- Recover UTF-8 text from lowercase hexadecimal bytes. -/
@[expose] public def decodeBlobUtf8 (encoded : String) : Option String :=
  Hex.decodeUtf8 encoded

/-- Recover bytes from lowercase hexadecimal or throw an I/O error with `message`. -/
@[expose] public def decodeBlobIO (message : String) (encoded : String) : IO ByteArray :=
  IO.ofExcept (decodeBlobPure message encoded)

/-- Encode bytes for use in a hexadecimal SQL blob literal. -/
@[expose] public def encodeBlob (bytes : ByteArray) : String :=
  Hex.encode bytes

end Hydra.Sql

-- Compatibility for callers using the original completion namespace.
namespace Hydra.Completion.Sql

export Hydra.Sql (encodeBlob decodeBlob decodeBlobIO)

end Hydra.Completion.Sql
