module

public import HydraQueue.DurableQueue.Cursor
public import HydraCompletionPostgres.ResourceReserved
public import HydraSqlApi.Reply
public import HydraSqlPostgres.Codec
public import HydraFoundation.Hex

namespace Hydra.Controller.DurableQueue.PostgresSql

open Hydra.Completion
local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Format raw bytes as a PostgreSQL `pg_catalog.decode('...', 'hex')` literal. -/
public def sqlBytes (b : ByteArray) : String := Hydra.Sql.Postgres.sqlBytes b
/-- Format UTF-8 bytes as a PostgreSQL `bytea` `pg_catalog.decode('...', 'hex')` literal. -/
public def sqlUtf8Bytes (s : String) : String := Hydra.Sql.Postgres.sqlUtf8Bytes s
/-- Format UTF-8 text as a PostgreSQL `text` expression via `pg_catalog.convert_from(pg_catalog.decode('...', 'hex'), 'UTF8')`. -/
public def sqlUtf8Text (s : String) : String := Hydra.Sql.Postgres.sqlUtf8Text s
/-- Format an even-length lowercase hex string as a PostgreSQL
`pg_catalog.decode('...', 'hex')` literal, failing safe to `NULL::bytea` on
invalid hex so unvalidated strings are never interpolated into SQL. -/
private def sqlHexOrNull (h : String) : String :=
  match Hydra.Sql.Postgres.PgHex.parse h with
  | .ok valid => valid.sqlBytea
  | .error _ => "NULL::bytea"
/-- Validate an even-length lowercase hex string and format it as a PostgreSQL
`pg_catalog.decode('...', 'hex')` literal. -/
public def sqlHex? (h : String) : Except String String :=
  Hydra.Sql.Postgres.sqlHex? h
/-- Decode lowercase hexadecimal bytes or throw `msg`. -/
public def decodeHex (msg h : String) : Except String ByteArray := do
  let some bytes := Hydra.Hex.decode h | throw msg
  return bytes
/-- Decode canonical lowercase hexadecimal bytes with optional exact length check. -/
public def decodeHexExact (msg h : String) (size? : Option Nat := none) : Except String ByteArray := do
  let some bytes := Hydra.Hex.decodeExact h size? | throw msg
  return bytes
/-- Decode UTF-8 bytes or throw `msg`. -/
public def decodeUtf8 (msg : String) (b : ByteArray) : Except String String := do
  let some text := String.fromUTF8? b | throw msg
  return text
/-- Decode a lowercase hexadecimal blob into UTF-8 text or throw `msg`. -/
public def decodeHexUtf8 (msg h : String) : Except String String := do
  let some text := Hydra.Hex.decodeUtf8 h | throw msg
  return text
/-- Parse JSON from `text` and decode as `α`, reporting byte length without echoing payloads. -/
public def parseJsonAs [Lean.FromJson α] (text : String) : Except String α :=
  if text.isEmpty then .error "empty JSON input (bytes=0)"
  else
    match Lean.Json.parse text with
    | .error err => .error s!"JSON parse error (bytes={text.utf8ByteSize}): {err}"
    | .ok json =>
      (Lean.fromJson? json).mapError fun _ =>
        s!"JSON decode error (bytes={text.utf8ByteSize})"
/-- Decode UTF-8 bytes and parse JSON as `α`. -/
public def parseUtf8Json [Lean.FromJson α] (msg : String) (b : ByteArray) : Except String α := do
  parseJsonAs (← decodeUtf8 msg b)
/-- Parse a canonical decimal natural number (no leading zeros). -/
public def parseCanonicalNat (invalid noncanonical text : String) : Except String Nat := do
  let some n := text.toNat? | throw invalid
  unless toString n == text do throw noncanonical
  return n
/-- Execute `sql` and require the exact reply `expected`, else throw `msg`. -/
public def checkReply (tx : Tx) (sql expected msg : String) (ro : Bool := false) : IO Unit := do
  unless (← tx sql ro) == expected do throw (IO.userError msg)
/-- Wrap a read-only SQL callback so accidental writes fail before reaching `read`.
Kept as a compatibility alias for `Hydra.Sql.Postgres.readOnlyTx` while external
callers migrate. -/
public def readOnlyTx (msg : String) (read : String → IO String) : Tx :=
  Hydra.Sql.Postgres.readOnlyTx msg read
/-- Validate a 16-byte canonical ledger lineage in `table` and return its raw bytes. -/
public def verifyLineage (pin : LedgerLineage) (table msg : String) : Except String ByteArray := do
  let bytes ← decodeHexExact msg pin.identity (some 16)
  unless pin.domain == table do throw msg
  return bytes
/-- SQL predicate pinning a request/generation pair. -/
public def parentKey (k : Key) : String :=
  s!"request_id = {k.request} AND generation = {k.generation}"
/-- SQL predicate matching the ordered warm fleet claimants against `warm_workers`. -/
public def warmClaimantsMatch (table claimants : String) : String :=
  s!"f.claimants = ARRAY[{claimants}]::numeric[]
    AND f.claimants = ARRAY(SELECT claimant FROM {table}.warm_workers ORDER BY claimant)"
/-- SQL predicate pinning `warm_fleet` wire history, scope, and ordered claimants,
validating both hex arguments with `PgHex.parse`. -/
public def warmFleetMatch? (table history scope claimants : String) : Except String String := do
  let h ← Hydra.Sql.Postgres.PgHex.parse history
  let s ← Hydra.Sql.Postgres.PgHex.parse scope
  return s!"f.wire_history = {h.sqlBytea} AND f.scope = {s.sqlBytea}
    AND {warmClaimantsMatch table claimants}"
/-- SQL predicate pinning `warm_fleet` wire history, scope, and ordered claimants.
Invalid hex arguments fail safe to `NULL::bytea` (non-matching). -/
public def warmFleetMatch (table history scope claimants : String) : String :=
  s!"f.wire_history = {sqlHexOrNull history} AND f.scope = {sqlHexOrNull scope}
    AND {warmClaimantsMatch table claimants}"

end Hydra.Controller.DurableQueue.PostgresSql

namespace Hydra.Controller.DurableQueue.PostgresCursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres PostgresSql
local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- Independent installations for distinct scheduler observations. -/
public inductive Stream where
  /-- The original charged-grant scan. -/
  | held
  /-- The scan for fresh admission. -/
  | registration
  /-- Independent visits to accepted evaluation triggers. -/
  | trigger
  deriving DecidableEq

private def Stream.relation : Stream → String
  | .held => "held_cursor"
  | .registration => "registration_cursor"
  | .trigger => "trigger_cursor"

/-- Provider parameters supplied by a trusted stream adapter. -/
public structure Scope where
  /-- Physical table selected by the adapter. -/
  stream : Stream
  /-- Retained reservation ledger. -/
  pin : LedgerLineage
  /-- Exact bytes of the original pool and limits. -/
  binding : ByteArray
  /-- Canonical scope bytes. The digest is only an index. -/
  key : ByteArray
  /-- Stream-specific configuration checks. -/
  valid : Bool
  /-- Validate the complete scoped marker. -/
  validate : String → Except String Unit

private def header (s : Scope) : Except String String := do
  let bytes ← verifyLineage s.pin table "invalid cursor ledger"
  unless s.valid do throw "invalid cursor scope"
  return s!"p.singleton AND uuid_send(p.lineage) = {sqlBytes bytes} AND p.binding = {sqlBytes s.binding}"

/-- Pin one cursor row to its pool and exact scope. -/
public def guardScope (s : Scope) : Except String String := do
  let guard ← header s
  let k := sqlBytes s.key
  return s!"{guard} AND c.lineage = p.lineage AND c.binding = p.binding AND c.id = sha256({k}) AND c.scope = {k}"

/-- Install the complete roster list once. Normal startup never initializes
a missing cursor. The digest serves only as an index on the exact scope. -/
public def provision (tx : Tx) (stream : Stream) (scopes : Array Scope) : IO Unit := do
  if scopes.isEmpty then throw (IO.userError "missing cursor scopes")
  let inserts ← scopes.mapM fun scope => do
    unless scope.stream = stream do throw (IO.userError "mixed cursor streams")
    let guard ← IO.ofExcept (header scope)
    return s!"INSERT INTO {table}.{stream.relation} (scope, lineage, binding)
        SELECT {sqlBytes scope.key}, p.lineage, p.binding FROM {table}.pool p WHERE {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'missing cursor pool'; END IF;"
  checkReply tx s!"CREATE TABLE {table}.{stream.relation} (
      scope bytea NOT NULL, id bytea GENERATED ALWAYS AS (sha256(scope)) STORED PRIMARY KEY,
      lineage uuid NOT NULL, binding bytea NOT NULL,
      revision bigint NOT NULL DEFAULT 0 CHECK (revision >= 0), marker bytea,
      CHECK ((revision = 0) = (marker IS NULL)), CHECK (octet_length(marker) > 0));
    DO $install$ BEGIN {String.intercalate "\n" inserts.toList} END $install$;
    SELECT 'installed'" "installed" "unconfirmed cursor installation"

/-- Prepare the revision comparison for the exact observed predecessor.
Only a matching pool and cursor can return a lost comparison. -/
public def update (s : Scope) (revision : Nat) (before : Option String) (next : String) :
    Except String String := do
  let guard ← guardScope s
  s.validate next
  let previous := before.elim "NULL" sqlUtf8Bytes
  return s!"WITH locked AS MATERIALIZED (
      SELECT c.id, c.revision, c.marker FROM {table}.{s.stream.relation} c, {table}.pool p
      WHERE {guard} FOR UPDATE OF c), moved AS (
      UPDATE {table}.{s.stream.relation} c SET revision = c.revision + 1, marker = {sqlUtf8Bytes next}
      FROM locked l WHERE c.id = l.id AND l.revision = {revision}
        AND l.marker IS NOT DISTINCT FROM {previous} RETURNING c.revision)
    SELECT CASE WHEN EXISTS (SELECT FROM moved) THEN 'advanced'
      WHEN EXISTS (SELECT FROM locked WHERE revision > {revision}) THEN 'lost'
      ELSE 'unknown' END"

private def answer (reply : String) : Except String Bool :=
  if reply == "advanced" then .ok true else if reply == "lost" then .ok false
  else .error "unconfirmed cursor comparison"

/-- Compare once. An uncertain reply requires observing the cursor again. -/
public def advance (tx : Tx) (s : Scope) (revision : Nat) (before : Option String) (next : String) : IO Bool := do
  let sql ← IO.ofExcept (update s revision before next)
  IO.ofExcept (answer (← tx sql false))

/-- A scope match is mandatory even when there is no saved marker. -/
public def statement (s : Scope) : Except String String := do
  let guard ← guardScope s
  return s!"SELECT c.revision::text || ':' || coalesce(encode(c.marker, 'hex'), '')
    FROM {table}.{s.stream.relation} c, {table}.pool p WHERE {guard}"

/-- Require a scoped, bounded marker for every positive revision. -/
public def snapshot (s : Scope) (reply : String) : Except String (Nat × Option String) := do
  let invalid := "missing or malformed cursor"
  let [rev, raw] := reply.splitOn ":" | throw invalid
  let revision ← parseCanonicalNat invalid invalid rev
  unless (revision == 0) == raw.isEmpty do throw invalid
  let before ← if raw.isEmpty then pure none else do
    let text ← decodeHexUtf8 invalid raw
    s.validate text
    pure (some text)
  return (revision, before)

/-- Recover the marker and capture its revision for this single observer. -/
public def observe (tx : Tx) (s : Scope) : IO WindowCursor := do
  let sql ← IO.ofExcept (statement s)
  let (revision, before) ← IO.ofExcept (snapshot s (← tx sql true))
  return ⟨before, advance tx s revision before, true⟩

end Hydra.Controller.DurableQueue.PostgresCursor
