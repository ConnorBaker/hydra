module

public import HydraFoundation.Hex
public import HydraSqlApi.Batch
public import HydraSqlApi.Contention
public import HydraSqlApi.Reply

/-! PostgreSQL literal encoding and immutability trigger DDL helpers. -/

namespace Hydra.Sql.Postgres

/-- Choose a dollar-quote tag (`$stem$`, `$stem1$`, ...) that does not occur in `body`. -/
public def dollarQuoteTag (body : String) (stem : String := "hydra") : String :=
  let rec go (n fuel : Nat) : String :=
    let tag := if n == 0 then s!"${stem}$" else s!"${stem}{n}$"
    match fuel with
    | 0 => tag
    | fuel + 1 => if body.contains tag then go (n + 1) fuel else tag
  go 0 (body.length + 1)

/-- Format raw bytes as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def sqlBytes (bytes : ByteArray) : String :=
  s!"pg_catalog.decode('{Hydra.Sql.encodeBlob bytes}', 'hex')"

/-- Format UTF-8 bytes as a PostgreSQL `bytea` `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def sqlUtf8Bytes (text : String) : String :=
  sqlBytes text.toUTF8

/-- Format UTF-8 text as a PostgreSQL `text` expression via
`pg_catalog.convert_from(pg_catalog.decode('...', 'hex'), 'UTF8')`. -/
@[expose] public def sqlUtf8Text (text : String) : String :=
  s!"pg_catalog.convert_from({sqlUtf8Bytes text}, 'UTF8')"

/-- Proof-carrying canonical lowercase hexadecimal byte literal for PostgreSQL
`pg_catalog.decode(..., 'hex')`. -/
public structure PgHex where
  private mk ::
  /-- Underlying even-length lowercase hexadecimal string. -/
  raw : String
  /-- Proof that `raw` has even length (whole bytes). -/
  even : raw.length % 2 = 0
  /-- Proof that every character in `raw` is a lowercase hexadecimal digit. -/
  lower : raw.toList.all Hydra.Hex.isLowerHexDigit = true
  deriving DecidableEq, Repr

/-- Parse a canonical lowercase hexadecimal string into a `PgHex`, optionally
requiring an exact byte count. -/
public def PgHex.parse (s : String) (exactBytes? : Option Nat := none) : Except String PgHex :=
  if hEven : s.length % 2 = 0 then
    if hLower : s.toList.all Hydra.Hex.isLowerHexDigit = true then
      match exactBytes? with
      | some n =>
        if s.length == 2 * n then .ok ⟨s, hEven, hLower⟩
        else .error s!"expected {2 * n} lowercase hex digits ({n} bytes), got {s.length}"
      | none => .ok ⟨s, hEven, hLower⟩
    else .error "expected even-length lowercase hex string"
  else .error "expected even-length lowercase hex string"

/-- Encode raw bytes into a proof-carrying `PgHex`. -/
public def PgHex.ofBytes (b : ByteArray) : PgHex :=
  ⟨Hydra.Sql.encodeBlob b, Hydra.Hex.encode_length_even b, Hydra.Hex.encode_all_isLowerHexDigit b⟩

/-- Parsing the canonical lowercase hexadecimal encoding of `b` always succeeds
and yields `PgHex.ofBytes b`. -/
public theorem PgHex.parse_ofBytes (b : ByteArray) :
    PgHex.parse (Hydra.Sql.encodeBlob b) = .ok (PgHex.ofBytes b) := by
  unfold PgHex.parse PgHex.ofBytes Hydra.Sql.encodeBlob
  rw [dite_eq_left (Hydra.Hex.encode_length_even b), dite_eq_left (Hydra.Hex.encode_all_isLowerHexDigit b)]

/-- Encode UTF-8 text bytes into a proof-carrying `PgHex`. -/
public def PgHex.ofUtf8 (s : String) : PgHex :=
  PgHex.ofBytes s.toUTF8

/-- Convert a validated `Hydra.Hex.HexDigest n` into a proof-carrying `PgHex`. -/
public def PgHex.ofDigest {n : Nat} (d : Hydra.Hex.HexDigest n) : PgHex :=
  ⟨d.1, by have h := Hydra.Hex.isLowerHex_length d.2; omega, Hydra.Hex.isLowerHex_all d.2⟩

/-- Format a proof-carrying `PgHex` as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def PgHex.sqlBytea (h : PgHex) : String :=
  s!"pg_catalog.decode('{h.raw}', 'hex')"

/-- Format a PL/pgSQL `RAISE EXCEPTION` statement tagged with an application
`SqlAppCode` (`P0401`–`P0409`). Uses `'%,'` format parameterization so `%` in
`detail` is emitted verbatim. -/
public def raiseAppCode (code : Hydra.Sql.SqlAppCode) (detail : String) : String :=
  let safe := Hydra.Sql.sqlQuote (detail.replace "\x00" "")
  s!"RAISE EXCEPTION '%', '{safe}' USING ERRCODE = '{code.code}';"

/-- Validate an even-length lowercase hexadecimal string and format it as a
PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
public def sqlHex? (hex : String) : Except String String :=
  PgHex.sqlBytea <$> PgHex.parse hex

/-- Format a `HexBytes` value as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def sqlHexBytes (value : Hydra.Hex.HexBytes) : String :=
  sqlBytes value.bytes

/-- Format a validated `HexDigest n` as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def sqlHexDigest {n : Nat} (digest : Hydra.Hex.HexDigest n) : String :=
  s!"pg_catalog.decode('{digest.1}', 'hex')"

/-- Build a PostgreSQL statement-level immutability trigger function and trigger
for `schema.tableName`, raising `message` on `UPDATE`, `DELETE`, or `TRUNCATE`.
When `ifMissing` is true, creates the function and trigger only if absent
(avoiding drop/replace privileges on already-provisioned tables). Otherwise,
when `idempotent` is true, drops any existing trigger with the same name first.
When `createFunction` is false, omits the trigger function DDL so multiple
triggers on the same schema can share one already-created function.

`schema`, `fnName`, `triggerName`, and `tableName` must be trusted static SQL
identifiers; they are interpolated unquoted. -/
public def immutableTableTriggerSql (schema fnName triggerName tableName message : String)
    (idempotent : Bool := true) (ifMissing : Bool := false)
    (createFunction : Bool := true) : String :=
  let safeMsg := Hydra.Sql.sqlQuote (message.replace "\x00" "")
  let body := s!"BEGIN\n  RAISE EXCEPTION '%', '{safeMsg}';\nEND"
  let tag := dollarQuoteTag body "trigger"
  let createTrigger := s!"CREATE TRIGGER {triggerName}
  BEFORE UPDATE OR DELETE OR TRUNCATE ON {schema}.{tableName}
  FOR EACH STATEMENT EXECUTE FUNCTION {schema}.{fnName}();"
  if ifMissing then
    let trgGuard := dollarQuoteTag createTrigger "trg"
    let trgBlock := s!"DO {trgGuard} BEGIN
  IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger WHERE tgname = '{triggerName}'
      AND tgrelid = '{schema}.{tableName}'::regclass) THEN
    {createTrigger}
  END IF;
END {trgGuard};"
    if createFunction then
      let fnStmt := s!"CREATE FUNCTION {schema}.{fnName}() RETURNS trigger LANGUAGE plpgsql AS {tag}
{body} {tag};"
      let fnGuard := dollarQuoteTag fnStmt "fn"
      s!"DO {fnGuard} BEGIN
  IF pg_catalog.to_regprocedure('{schema}.{fnName}()') IS NULL THEN
    {fnStmt}
  END IF;
END {fnGuard};
{trgBlock}"
    else
      trgBlock
  else
    let drop := if idempotent then
      s!"DROP TRIGGER IF EXISTS {triggerName} ON {schema}.{tableName};\n"
    else ""
    if createFunction then
      s!"CREATE OR REPLACE FUNCTION {schema}.{fnName}() RETURNS trigger LANGUAGE plpgsql AS {tag}
{body} {tag};
{drop}{createTrigger}"
    else
      s!"{drop}{createTrigger}"

/-- Wrap idempotent PostgreSQL DDL inside a `DO $tag$` block guarded by
`pg_advisory_xact_lock(hashtext(lockKey))`. -/
public def withSchemaLockSql (lockKey ddl : String) : String :=
  let keyLit := sqlUtf8Text lockKey
  let body := s!"  PERFORM pg_advisory_xact_lock(pg_catalog.hashtext({keyLit}));\n{ddl}"
  let tag := dollarQuoteTag body "schema_lock"
  s!"DO {tag}\nBEGIN\n{body}\nEND {tag};"

end Hydra.Sql.Postgres
