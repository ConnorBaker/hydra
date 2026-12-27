module

public import HydraSqlApi.Batch

/-! Interactive capability-typed SQL session with structured binary parameters
and null-preserving cell rows (`Array (Array (Option String))`). Enables pure
Lean domain engines to run multi-step transactions under `SELECT ... FOR UPDATE`
(PostgreSQL) or `BEGIN IMMEDIATE` (SQLite) without PL/pgSQL or `TEMP TABLE`
duplicates and without pipe-delimited string splitting. -/

namespace Hydra.Sql

/-- Backend-neutral typed SQL bind parameter. -/
public inductive SqlParam where
  | null
  | int64 (value : Int64)
  | text (value : String)
  | bytes (value : ByteArray)
  | textArray (values : Array String)
  deriving BEq

/-- Interactive handle for one open SQL transaction. -/
public structure ConnTx where
  /-- Execute one parameterized SQL statement and return null-preserving cell rows. -/
  queryCells : String → Array SqlParam → IO (Array (Array (Option String)))
  /-- Execute one or more raw SQL statements (DDL, locks, or multi-statement SQL). -/
  execSql : String → IO Unit

/-- Execute one parameterized statement discarding returned rows. -/
public def ConnTx.execParams (tx : ConnTx) (sql : String) (params : Array SqlParam := #[]) :
    IO Unit := do
  discard <| tx.queryCells sql params

/-- Execute one parameterized query expecting at most one row. -/
public def ConnTx.queryOneRow? (tx : ConnTx) (sql : String) (params : Array SqlParam := #[]) :
    IO (Option (Array (Option String))) := do
  let rows ← tx.queryCells sql params
  match rows.toList with
  | [] => return none
  | [row] => return some row
  | _ => throw (IO.userError s!"expected at most one SQL row, got {rows.size}")

/-- Execute one parameterized query expecting exactly one non-null text cell. -/
public def ConnTx.queryScalar (tx : ConnTx) (sql : String) (params : Array SqlParam := #[]) :
    IO String := do
  let some row ← tx.queryOneRow? sql params
    | throw (IO.userError "expected one SQL row, got none")
  match row[0]? with
  | some (some v) => return v
  | _ => throw (IO.userError "expected one non-null SQL cell")

/-- Interactive SQL session factory supporting pooled `READ COMMITTED` /
`REPEATABLE READ` (PostgreSQL) and `BEGIN IMMEDIATE` (SQLite) transactions. -/
public structure Session where
  withTx : {α : Type} → (readOnly : Bool) → (repeatableRead : Bool := false) →
    (ConnTx → IO α) → IO α

/-- Execute a read-write interactive transaction. -/
public def Session.withWrite {α : Type} (s : Session) (act : ConnTx → IO α) : IO α :=
  s.withTx false false act

/-- Execute a read-only interactive transaction. -/
public def Session.withRead {α : Type} (s : Session) (act : ConnTx → IO α)
    (repeatableRead : Bool := false) : IO α :=
  s.withTx true repeatableRead act

end Hydra.Sql
