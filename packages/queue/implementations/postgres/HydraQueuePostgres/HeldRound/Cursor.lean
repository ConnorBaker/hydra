module

public import HydraQueuePostgres.HeldRound
import HydraQueuePostgres.Cursor
import all HydraCompletionPostgres.ResourceReserved
import HydraSql.Identifier
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Hydra.Completion.ResourceReservation (Limit)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- One named reservation history and one roster's immutable interval. -/
public structure Scope where
  /-- Authorized scheduler role. -/
  role : Role
  /-- Expected ledger identity retained independently of reconnection. -/
  pin : LedgerLineage
  /-- Provisioned resource pool. -/
  pool : String
  /-- Limits checked in canonical order. -/
  limits : Array Limit
  /-- Include the exact completion mode in both cursor and page reads. -/
  mode : Mode := .ordinary

private def Scope.window (s : Scope) (through : UInt64) :=
  HeldPage.window s.pin s.pool s.limits s.role.first through s.mode

private def Scope.bytes (s : Scope) : ByteArray :=
  let roster := match s.role with
    | .evaluation _ names => Lean.toJson ("evaluation", names.qsort (fun a b =>
      decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 < b.2))))
    | .realization _ _ ids => Lean.toJson ("realization", ids.qsort (· < ·))
  let binding := (s.window s.role.last).binding
  (Lean.toJson ("held-v1", s.pin.identity, Sql.encodeBlob binding, roster,
    toString s.role.first, toString s.role.last)).compress.toUTF8

private def Scope.key (s : Scope) := Sql.encodeBlob s.bytes

/-- Serialize the checked position and fixed bound with the full scope. -/
public def token (s : Scope) (p : HeldPage.Position) (through : UInt64) :=
  s!"{s.key}:{p.key.request}:{p.key.generation}:{p.operation}:{through}"

/-- A marker includes the complete canonical scope, position and bound. -/
public def decode (s : Scope) (text : String) : Except String HeldPage.Cursor := do
  let [_, request, generation, operation, high] := text.splitOn ":" | throw "invalid held marker"
  let id := fun n => (Hydra.Sql.parseUInt64 n).elim (.error "invalid held identifier") Except.ok
  let through ← id high
  let pos : HeldPage.Position := ⟨⟨← id request, ← id generation⟩, ← id operation⟩
  unless token s pos through == text && s.role.first ≤ pos.key.request &&
      pos.key.request ≤ through && through ≤ s.role.last do throw "crossed held marker"
  return ⟨s.window through, pos⟩

private def Scope.cursor (s : Scope) : PostgresCursor.Scope :=
  ⟨.held, s.pin, (s.window s.role.last).binding, s.bytes, decide (s.role.first ≤ s.role.last),
    fun text => discard (decode s text)⟩

/-- Install the complete roster list once. Normal startup never initializes
a missing cursor. The digest serves only as an index on the exact scope. -/
public def provision (tx : Tx) (pin : LedgerLineage) (pool : String) (limits : Array Limit)
    (roles : Array Role) (mode : Mode := .ordinary) : IO Unit :=
  PostgresCursor.provision tx .held (roles.map fun role => Scope.cursor ⟨role, pin, pool, limits, mode⟩)

/-- Install or acknowledge the complete held roster without replacing an
existing observation position. The caller selects and locks the pinned writer. -/
public def ensureProvisioned (tx : Tx) (pin : LedgerLineage) (pool : String) (limits : Array Limit)
    (roles : Array Role) (mode : Mode := .ordinary) : IO Unit :=
  PostgresCursor.ensureHeldRoster tx
    (roles.map fun role => Scope.cursor ⟨role, pin, pool, limits, mode⟩)

/-- Prepare the revision comparison for the exact observed predecessor.
Only a matching pool and cursor can return a lost comparison. -/
public def update (s : Scope) (revision : Nat) (before : Option String) (next : String) :
    Except String String :=
  PostgresCursor.update s.cursor revision before next

/-- Compare once. An uncertain reply requires observing the cursor again. -/
public def advance (tx : Tx) (s : Scope) (revision : Nat) (before : Option String)
    (next : String) : IO Bool :=
  PostgresCursor.advance tx s.cursor revision before next

/-- A scope match is mandatory even when there is no saved marker. -/
public def statement (s : Scope) : Except String String :=
  PostgresCursor.statement s.cursor

/-- Require a scoped, bounded marker for every positive revision. -/
public def snapshot (s : Scope) (reply : String) : Except String (Nat × Option String) :=
  PostgresCursor.snapshot s.cursor reply

/-- Recover the marker and capture its revision for this single observer. -/
public def observe (tx : Tx) (s : Scope) : IO WindowCursor :=
  PostgresCursor.observe tx s.cursor

private def latest (tx : Tx) (s : Scope) : IO (Option UInt64) := do
  let guard ← IO.ofExcept (PostgresCursor.guardScope s.cursor)
  let high ← tx s!"SELECT coalesce((SELECT max(request_id)::text FROM {table}.slot_grants
      WHERE held AND request_id BETWEEN {s.role.first} AND {s.role.last}), 'empty')
    FROM {table}.held_cursor c, {table}.pool p WHERE {guard}" true
  if high == "empty" then return none
  let n ← Hydra.Sql.decodeUInt64 high
  unless toString n == high && s.role.first ≤ n && n ≤ s.role.last do
    throw (IO.userError "invalid held upper bound")
  return some n

/-- Read a suffix at the fixed upper bound. Retain the final position
and the bound in the same opaque token. -/
public def page (tx : Tx) (s : Scope) (through : UInt64) (after : Option HeldPage.Cursor)
    (batch : Nat) : IO (Array (Grant s.role s.pin) × Option String) := do
  unless through ≤ s.role.last do throw (IO.userError "invalid held upper bound")
  let (rows, cursor) ← HeldPage.read tx s.pin s.pool s.limits s.role.first through after batch s.mode
  return (rows.toArray.map (grant s.role s.pin), cursor.map fun c => token s c.position through)

/-- Continue under the existing high mark. Only a successful empty suffix
allows a fresh bound. A fresh empty round leaves the revision untouched. -/
public def read (tx : Tx) (s : Scope) (batch : Nat) (after : Option String) :
    IO (Array (Grant s.role s.pin) × Option String) := do
  unless 0 < batch && batch ≤ 1024 do throw (IO.userError "invalid held batch")
  if let some text := after then
    let cursor ← IO.ofExcept (decode s text)
    let suffix ← page tx s cursor.window.maximum (some cursor) batch
    unless suffix.1.isEmpty do return suffix
  let some high ← latest tx s | return (#[], none)
  page tx s high none batch

/-- Attach a previously provisioned reader to the common round.
Reopening never repairs or resets a missing observer. -/
public def openSource (tx : Tx) (s : Scope) (batch : Nat) : IO (Source s.role s.pin) := do
  unless 0 < batch && batch ≤ 1024 do throw (IO.userError "invalid held batch")
  discard <| observe tx s
  return ⟨observe tx s, read tx s batch⟩

local notation "Token" => ST.Internal.Void IO.RealWorld
variable {tx : Tx} {s : Scope} {u v : Token}
/-- The returned action compares exactly the read revision and marker. -/
public theorem observed {cursor : WindowCursor} (ok : observe tx s u = .ok cursor v) :
    ∃ sql reply revision, statement s = .ok sql ∧ tx sql true u = .ok reply v ∧
      snapshot s reply = .ok (revision, cursor.after) ∧
      cursor.advance = advance tx s revision cursor.after :=
  PostgresCursor.observed (s := s.cursor) ok

/-- Each returned Boolean requires its corresponding transaction reply. -/
public theorem advanced {revision before next won}
    (ok : advance tx s revision before next u = .ok won v) :
    ∃ sql, update s revision before next = .ok sql ∧
      tx sql false u = .ok (if won then "advanced" else "lost") v :=
  PostgresCursor.advanced (s := s.cursor) ok

/-- A dropped transaction reply is an error, including after commit. -/
public theorem interrupted {revision before next sql err}
    (formed : update s revision before next = .ok sql)
    (failed : tx sql false u = .error err v) :
    advance tx s revision before next u = .error err v :=
  PostgresCursor.interrupted (s := s.cursor) formed failed

/-- The selected page uses the mode-pinned reader and the same bound
on the last returned position. -/
public theorem page_ok {high after batch rows marker}
    (ok : page tx s high after batch u = .ok (rows, marker) v) :
    high ≤ s.role.last ∧ ∃ original cursor,
      HeldPage.read tx s.pin s.pool s.limits s.role.first high after batch s.mode u =
        .ok (original, cursor) v ∧
      rows = original.toArray.map (grant s.role s.pin) ∧
      marker = cursor.map (fun c => token s c.position high) := by
  unfold page at ok
  split at ok
  · obtain ⟨⟨original, cursor⟩, _, read, he⟩ := EST.bind_ok.mp ok
    cases he
    exact ⟨by assumption, original, cursor, read, rfl, rfl⟩
  · contradiction

/-- A nonempty resumed suffix returns directly, without reading a fresh
maximum, including after the previous position ceases to be held. -/
public theorem retained {batch text cursor rows marker}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .ok (rows, marker) v)
    (present : rows.isEmpty = false) :
    read tx s batch (some text) u = .ok (rows, marker) v := by
  unfold read
  simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]
  refine EST.bind_ok.mpr ⟨cursor, u, PostgresCursor.ofExcept_ok.mpr ⟨saved, rfl⟩, ?_⟩
  refine EST.bind_ok.mpr ⟨_, v, suffix, ?_⟩
  simp only [present, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A failed suffix cannot initiate a new round. -/
public theorem failed_suffix {batch text cursor err}
    (size : 0 < batch ∧ batch ≤ 1024) (saved : decode s text = .ok cursor)
    (suffix : page tx s cursor.window.maximum (some cursor) batch u = .error err v) :
    read tx s batch (some text) u = .error err v := by
  unfold read
  simp only [size.1, size.2, decide_true, Bool.true_and, ↓reduceIte]
  exact EST.bind_error.mpr (.inr ⟨cursor, u, PostgresCursor.ofExcept_ok.mpr ⟨saved, rfl⟩,
    EST.bind_error.mpr (.inl suffix)⟩)

/-- Reopening retains this observer and the scoped suffix reader. -/
public theorem opened {batch source}
    (ok : openSource tx s batch u = .ok source v) :
    source.observe = observe tx s ∧ source.read = read tx s batch ∧
      ∃ initial, observe tx s u = .ok initial v := by
  unfold openSource at ok
  split at ok
  · obtain ⟨_, _, checked, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨initial, _, seen, he⟩ := EST.bind_ok.mp checked
    cases ok
    cases he
    exact ⟨rfl, rfl, initial, seen⟩
  · contradiction

/-- A marker-bearing consideration uses the observed predecessor in its
acknowledged comparison. The read and write can be separated by visits
and competing transactions. An empty round does not call the writer. -/
public theorem considered {batch source visit verify once start stop}
    (installed : openSource tx s batch u = .ok source v)
    (ok : run source visit verify once start = .ok () stop) :
    ∃ query reply revision before a rows marker b failed c d,
      statement s = .ok query ∧ tx query true start = .ok reply a ∧
      snapshot s reply = .ok (revision, before) ∧
      read tx s batch before a = .ok (rows, marker) b ∧
      consider visit rows b = .ok failed c ∧ verify c = .ok () d ∧
      match marker with
      | none => d = stop
      | some next => ∃ (sql : String) (won : Bool), update s revision before next = .ok sql ∧
          tx sql false d = .ok (if won then "advanced" else "lost") stop := by
  obtain ⟨observer, reader, _⟩ := opened installed
  obtain ⟨cursor, a, rows, marker, b, failed, c, d, seen, got, joined, checked, _, moved⟩ :=
    run_ok source visit verify once ok
  rw [observer] at seen
  rw [reader] at got
  obtain ⟨query, reply, revision, formed, sent, parsed, callback⟩ := observed seen
  refine ⟨query, reply, revision, cursor.after, a, rows, marker, b, failed, c, d,
    formed, sent, parsed, got, joined, checked, ?_⟩
  cases marker with
  | none => exact moved
  | some next =>
    obtain ⟨won, result⟩ := moved
    rw [callback] at result
    obtain ⟨sql, h, ack⟩ := advanced result
    exact ⟨sql, won, h, ack⟩

end Hydra.Controller.DurableQueue.HeldRound.Postgres.Cursor
