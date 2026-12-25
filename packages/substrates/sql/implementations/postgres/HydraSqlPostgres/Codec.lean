module

public import HydraFoundation.Hex
public import HydraSqlApi.Batch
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

/-- Validate an even-length lowercase hexadecimal string and format it as a
PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
public def sqlHex? (hex : String) : Except String String :=
  if hex.length % 2 == 0 && hex.toList.all Hydra.Hex.isLowerHexDigit then
    .ok s!"pg_catalog.decode('{hex}', 'hex')"
  else
    .error "expected even-length lowercase hex string"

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

end Hydra.Sql.Postgres
