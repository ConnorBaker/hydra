module

public import HydraQueue.DurableQueue.Cursor
public import HydraCompletionPostgres.ResourceReserved.HeldPage
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresCursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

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
  let some bytes := Sql.decodeBlob s.pin.identity | throw "invalid cursor ledger"
  unless s.pin.domain == table && bytes.size == 16 && Sql.encodeBlob bytes == s.pin.identity &&
      s.valid do throw "invalid cursor scope"
  return s!"p.singleton AND uuid_send(p.lineage) = decode('{Sql.encodeBlob bytes}', 'hex')
    AND p.binding = decode('{Sql.encodeBlob s.binding}', 'hex')"

/-- Pin one cursor row to its pool and exact scope. -/
public def guardScope (s : Scope) : Except String String := do
  let guard ← header s
  return s!"{guard} AND c.lineage = p.lineage AND c.binding = p.binding
    AND c.id = sha256(decode('{Sql.encodeBlob s.key}', 'hex')) AND c.scope = decode('{Sql.encodeBlob s.key}', 'hex')"

/-- Install the complete roster list once. Normal startup never initializes
a missing cursor. The digest serves only as an index on the exact scope. -/
public def provision (tx : Tx) (stream : Stream) (scopes : Array Scope) : IO Unit := do
  if scopes.isEmpty then throw (IO.userError "missing cursor scopes")
  let inserts ← scopes.mapM fun scope => do
    unless scope.stream = stream do throw (IO.userError "mixed cursor streams")
    let guard ← IO.ofExcept (header scope)
    return s!"INSERT INTO {table}.{stream.relation} (scope, lineage, binding)
        SELECT decode('{Sql.encodeBlob scope.key}', 'hex'), p.lineage, p.binding FROM {table}.pool p WHERE {guard};
      IF NOT FOUND THEN RAISE EXCEPTION 'missing cursor pool'; END IF;"
  let result ← tx s!"CREATE TABLE {table}.{stream.relation} (
      scope bytea NOT NULL, id bytea GENERATED ALWAYS AS (sha256(scope)) STORED PRIMARY KEY,
      lineage uuid NOT NULL, binding bytea NOT NULL,
      revision bigint NOT NULL DEFAULT 0 CHECK (revision >= 0), marker bytea,
      CHECK ((revision = 0) = (marker IS NULL)), CHECK (octet_length(marker) > 0));
    DO $install$ BEGIN {String.intercalate "\n" inserts.toList} END $install$;
    SELECT 'installed'" false
  unless result == "installed" do throw (IO.userError "unconfirmed cursor installation")

/-- Prepare the revision comparison for the exact observed predecessor.
Only a matching pool and cursor can return a lost comparison. -/
public def update (s : Scope) (revision : Nat) (before : Option String) (next : String) :
    Except String String := do
  let guard ← guardScope s
  s.validate next
  let previous := before.elim "NULL" fun m => s!"decode('{Sql.encodeBlob m.toUTF8}', 'hex')"
  return s!"WITH locked AS MATERIALIZED (
      SELECT c.id, c.revision, c.marker FROM {table}.{s.stream.relation} c, {table}.pool p
      WHERE {guard} FOR UPDATE OF c), moved AS (
      UPDATE {table}.{s.stream.relation} c SET revision = c.revision + 1,
        marker = decode('{Sql.encodeBlob next.toUTF8}', 'hex')
      FROM locked l WHERE c.id = l.id AND l.revision = {revision}
        AND l.marker IS NOT DISTINCT FROM {previous} RETURNING c.revision)
    SELECT CASE WHEN EXISTS (SELECT FROM moved) THEN 'advanced'
      WHEN EXISTS (SELECT FROM locked WHERE revision > {revision}) THEN 'lost'
      ELSE 'unknown' END"

private def answer (reply : String) : Except String Bool :=
  if reply == "advanced" then .ok true else if reply == "lost" then .ok false
  else .error "unconfirmed cursor comparison"

/-- Compare once. An uncertain reply requires observing the cursor again. -/
public def advance (tx : Tx) (s : Scope) (revision : Nat) (before : Option String)
    (next : String) : IO Bool := do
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
  let some revision := rev.toNat? | throw invalid
  unless toString revision == rev && (revision == 0) == raw.isEmpty do throw invalid
  let before ← if raw.isEmpty then pure none else do
    let some text := Sql.decodeBlob raw >>= String.fromUTF8? | throw invalid
    s.validate text
    pure (some text)
  return (revision, before)

/-- Recover the marker and capture its revision for this single observer. -/
public def observe (tx : Tx) (s : Scope) : IO WindowCursor := do
  let sql ← IO.ofExcept (statement s)
  let (revision, before) ← IO.ofExcept (snapshot s (← tx sql true))
  return ⟨before, advance tx s revision before, true⟩

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {tx : Tx} {s : Scope} {u v : Token}
/-- Successful validated decoding leaves the IO state unchanged. -/
public theorem ofExcept_ok {α : Type} {x : Except String α} {a : α} :
    IO.ofExcept x u = .ok a v ↔ x = .ok a ∧ u = v := by
  cases x <;> constructor
  · intro h; cases h
  · rintro ⟨h, _⟩; cases h
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h, rfl⟩; cases h; rfl

/-- The returned action compares exactly the read revision and marker. -/
public theorem observed {cursor : WindowCursor} (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision, statement s = .ok sql ∧ tx sql true u = .ok reply v ∧
      snapshot s reply = .ok (revision, cursor.after) ∧
      cursor.advance = advance tx s revision cursor.after := by
  unfold observe at ok
  obtain ⟨sql, _, formed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨h, rfl⟩ := ofExcept_ok.mp formed
  obtain ⟨reply, _, sent, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨revision, marker⟩, _, parsed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨p, rfl⟩ := ofExcept_ok.mp parsed
  cases ok
  exact ⟨sql, reply, revision, h, sent, p, rfl⟩

/-- Each returned Boolean requires its corresponding transaction reply. -/
public theorem advanced {revision before next won}
    (ok : advance tx s revision before next u = .ok won v) :
    ∃ sql, update s revision before next = .ok sql ∧
      tx sql false u = .ok (if won then "advanced" else "lost") v := by
  unfold advance at ok
  obtain ⟨sql, _, formed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨h, rfl⟩ := ofExcept_ok.mp formed
  obtain ⟨reply, _, sent, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨p, rfl⟩ := ofExcept_ok.mp ok
  refine ⟨sql, h, ?_⟩
  unfold answer at p
  split at p
  · cases p; simp_all
  · split at p
    · cases p; simp_all
    · contradiction

/-- A dropped transaction reply is an error, including after commit. -/
public theorem interrupted {revision before next sql err}
    (formed : update s revision before next = .ok sql)
    (failed : tx sql false u = .error err v) :
    advance tx s revision before next u = .error err v := by
  unfold advance
  exact EST.bind_error.mpr (.inr ⟨sql, u, ofExcept_ok.mpr ⟨formed, rfl⟩,
    EST.bind_error.mpr (.inl failed)⟩)

end Hydra.Controller.DurableQueue.PostgresCursor
