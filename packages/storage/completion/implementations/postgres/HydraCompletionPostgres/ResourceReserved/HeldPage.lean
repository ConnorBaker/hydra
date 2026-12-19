module

public import HydraCompletionPostgres.ResourceReserved
public import HydraAuthority.GrantProposal
import all HydraCompletionPostgres.ResourceReserved
import HydraSqlApi.Identifier

/-! Read charged grants in one PostgreSQL statement. Logical completion and
supersession do not settle capacity. Readers must recheck before acting. -/

namespace Hydra.Completion.ResourceReservedPostgres.HeldPage

open Hydra.Completion.ResourceReservation (Limit)
open Lean (Json fromJson? toJson)

/-- The canonical resource order is part of the original pool binding. -/
public structure Window where
  /-- Hex identity of the named reservation ledger. -/
  history : String
  /-- Name of the configured reservation pool. -/
  pool : String
  /-- Resource limits in the writer’s canonical order. -/
  limits : Array Limit
  /-- Inclusive lower request bound. -/
  minimum : UInt64
  /-- Inclusive upper request bound. -/
  maximum : UInt64
  /-- Expected launch and completion binding. -/
  mode : Mode := .ordinary
  deriving DecidableEq

/-- The SQL position orders requests numerically, then generation and
operation as canonical decimal text, as in the SQLite inventory. -/
public structure Position where
  /-- Original request and generation. -/
  key : Key
  /-- Comparison within this generation. -/
  operation : UInt64
  deriving DecidableEq

/-- Retain the same request interval and protected ledger across calls.
Each page has its own statement snapshot. -/
public structure Cursor where
  /-- Original history, pool, limits and request interval. -/
  window : Window
  /-- Exclusive lower position for the next page. -/
  position : Position

/-- Exact successful comparison inputs, assignment and physical charges. -/
public structure Row where
  /-- Original inputs to the grant comparison. -/
  call : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- Assignment retained by that operation. -/
  assignment : Authorized.Assignment
  /-- Ordered resource vector with omissions preserved. -/
  charges : Array (Option Nat)
  deriving DecidableEq

/-- Project the cursor position of one comparison. -/
public def Row.position (row : Row) : Position := ⟨row.call.key, row.call.operation⟩

/-- The strict order shared by both reservation inventories. -/
public def Position.before (x y : Position) : Bool :=
  decide (x.key.request < y.key.request) ||
    (x.key.request == y.key.request &&
      (decide (toString x.key.generation < toString y.key.generation) ||
       (x.key.generation == y.key.generation && decide (toString x.operation < toString y.operation))))

/-- Apply the request bounds and optional exclusive cursor. -/
public def Window.contains (w : Window) (after : Option Position) (r : Row) : Bool :=
  decide (w.minimum ≤ r.call.key.request ∧ r.call.key.request ≤ w.maximum) &&
    after.all (·.before r.position)

/-- Decode the exact canonical descriptor with the writer's vector rule.
Missing charge entries remain distinct from explicit zeroes. -/
public def Row.exact (row : Row) (w : Window) : Bool :=
  (chargeVector w.limits row.call.request.descriptor).toOption == some row.charges

/-- Canonical bytes retained by the reservation pool. -/
public def Window.binding (w : Window) := (poolBinding w.pool w.limits w.mode).toUTF8

/-- A page contains only the bounded suffix and a cursor for the final row. -/
public def checked (w : Window) (after : Option Position) (limit : Nat)
    (history : String) (binding : ByteArray) (rows : List Row) :
    Except String (List Row × Option Cursor) := do
  unless history == w.history && binding == w.binding && decide (rows.length ≤ limit) &&
      rows.all (fun r => w.contains after r && r.exact w) &&
      decide (rows.IsChain (fun a b => a.position.before b.position = true)) do
    throw "inconsistent held grant page"
  return (rows, rows.getLast?.map fun r => ⟨w, r.position⟩)

private def decodeRow (json : Json) : Except String Row := do
  let #[req, gen, op, claimant, expected, descriptor, assignment, charges] ← json.getArr?
    | throw "invalid held grant row"
  let id := fun field => do
    let some n := Hydra.Sql.parseUInt64 (← fromJson? field) | throw "invalid held grant identifier"
    return n
  let number := fun (text : String) => do
    let some n := text.toNat? | throw "invalid held assignment"
    unless toString n == text do throw "noncanonical held assignment"
    return n
  let expected : Option String ← fromJson? expected
  let some work := Sql.decodeBlob (← fromJson? descriptor) >>= String.fromUTF8?
    | throw "invalid held grant descriptor"
  let key : Key := ⟨← id req, ← id gen⟩
  return ⟨⟨key, ← id op, ⟨← id claimant, ← expected.mapM number, work⟩⟩,
    ← number (← fromJson? assignment), ← fromJson? charges⟩

private def columns (qualifier : String) :=
  s!"{qualifier}.request_id, {qualifier}.generation::text COLLATE \"C\", {qualifier}.operation::text COLLATE \"C\""

-- Successful comparison projection shared by held inventory and point reads.
-- JSON drops PostgreSQL array bounds, so validate the index origin first.
private def grantRow (g slot : String) :=
  s!"json_build_array({g}.request_id::text, {g}.generation::text, {g}.operation::text,
    {g}.claimant::text, {g}.expected, encode({g}.descriptor, 'hex'), {g}.assignment::text,
    CASE WHEN cardinality({slot}.charges) = 0 OR
      (array_ndims({slot}.charges) = 1 AND array_lower({slot}.charges, 1) = 1)
      THEN {slot}.charges END)"

private def statement (w : Window) (after : Option Position) (limit : Nat) :=
  let lower := after.elim "" fun p =>
    s!"AND ({columns "s"}) > ({p.key.request}, '{p.key.generation}', '{p.operation}')"
  s!"SELECT json_build_array(encode(uuid_send(p.lineage), 'hex'), encode(p.binding, 'hex'),
      COALESCE((SELECT json_agg({grantRow "g" "g"} ORDER BY {columns "g"})
        FROM (SELECT r.*, s.charges FROM {table}.slot_grants s
          JOIN {table}.recoverable_grants r USING (request_id, generation, operation)
          WHERE s.held AND s.request_id BETWEEN {w.minimum} AND {w.maximum} {lower}
          ORDER BY {columns "s"} LIMIT {limit}) g), '[]'::json))
    FROM {table}.pool p WHERE p.singleton AND uuid_send(p.lineage) = decode('{w.history}', 'hex')
      AND p.binding = decode('{Sql.encodeBlob w.binding}', 'hex')"

/-- One untrusted query reply, before checking the header and vector. -/
public structure Observation where
  /-- Ledger identity returned by the statement. -/
  history : String
  /-- Exact pool and limits bytes. -/
  binding : ByteArray
  /-- Successful comparisons observed as still held. -/
  rows : List Row

/-- Decode one complete response, including the header for an empty page. -/
public def parse (reply : String) : Except String Observation := do
  if reply.isEmpty then throw "missing held page"
  let #[history, binding, rows] ← (← Json.parse reply).getArr? | throw "missing held page"
  let some raw := Sql.decodeBlob (← fromJson? binding) | throw "invalid pool binding"
  return ⟨← fromJson? history, raw, ← (← rows.getArr?).toList.mapM decodeRow⟩

/-- One read-only statement. The range and history are checked before
query construction and the writer supplies the protected snapshot. -/
public def query (execute : Postgres.Transaction) (w : Window)
    (after : Option Cursor) (limit : Nat) : IO Observation := do
  unless w.history.length == 32 && (Sql.decodeBlob w.history).isSome &&
      0 < limit && limit ≤ 1024 && w.minimum ≤ w.maximum &&
      after.all (fun c => decide (c.window = w ∧ w.minimum ≤ c.position.key.request ∧
        c.position.key.request ≤ w.maximum)) do
    throw (IO.userError "invalid held grant window or cursor")
  IO.ofExcept (parse (← execute (statement w (after.map Cursor.position) limit) true))

/-- Construct a window from an opened authority and its configured limits. -/
public def window (lineage : LedgerLineage) (pool : String)
    (limits : Array Limit) (minimum maximum : UInt64)
    (mode : Mode := .ordinary) : Window :=
  ⟨lineage.identity, pool, limits.qsort (fun a b => a.name < b.name), minimum, maximum, mode⟩

/-- The pool header guards even an empty page. The supplied transaction
must read one protected writer and the original reservation history. -/
public def read (execute : Postgres.Transaction) (lineage : LedgerLineage)
    (pool : String) (limits : Array Limit) (minimum maximum : UInt64)
    (after : Option Cursor) (limit : Nat) (mode : Mode := .ordinary) : IO (List Row × Option Cursor) := do
  unless lineage.domain == table do throw (IO.userError "expected the named reservation ledger")
  let w := window lineage pool limits minimum maximum mode
  let observed ← query execute w after limit
  IO.ofExcept (checked w (after.map Cursor.position) limit observed.history observed.binding observed.rows)

end Hydra.Completion.ResourceReservedPostgres.HeldPage
