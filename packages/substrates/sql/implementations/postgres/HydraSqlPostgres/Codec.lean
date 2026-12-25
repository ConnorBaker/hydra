module

public import HydraSqlApi.Batch
public import HydraSqlApi.Reply

/-! PostgreSQL literal encoding and immutability trigger DDL helpers. -/

namespace Hydra.Sql.Postgres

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

/-- Format a pre-encoded hex string as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
@[expose] public def sqlHex (hex : String) : String :=
  s!"pg_catalog.decode('{hex}', 'hex')"

/-- Build a PostgreSQL statement-level immutability trigger function and trigger
for `schema.tableName`, raising `message` on `UPDATE`, `DELETE`, or `TRUNCATE`.
When `idempotent` is true, drops any existing trigger with the same name first. -/
public def immutableTableTriggerSql (schema fnName triggerName tableName message : String)
    (idempotent : Bool := true) : String :=
  let safeMsg := Hydra.Sql.sqlQuote (message.replace "\x00" "")
  let drop := if idempotent then
    s!"DROP TRIGGER IF EXISTS {triggerName} ON {schema}.{tableName};\n"
  else ""
  s!"CREATE OR REPLACE FUNCTION {schema}.{fnName}() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  RAISE EXCEPTION '{safeMsg}';
END $$;
{drop}CREATE TRIGGER {triggerName}
  BEFORE UPDATE OR DELETE OR TRUNCATE ON {schema}.{tableName}
  FOR EACH STATEMENT EXECUTE FUNCTION {schema}.{fnName}();"

end Hydra.Sql.Postgres
