module

/-! Immutable keyed receipts: core types, lookup, commit, and idempotent replay-or-run combinator. -/

namespace Hydra.Semantics.WithReceipts

universe u v w

/-- Outcome of proposing a `(request, receipt)` commit at a receipted key. -/
public inductive Result where
  /-- No entry existed yet, so the request and receipt were recorded. -/
  | fresh
  /-- The key already held this exact request and receipt. -/
  | replay
  /-- The key already held the same request with a different receipt. -/
  | conflict
  /-- The key was already bound to a different request. -/
  | mismatch
  deriving DecidableEq, BEq, Repr

/-- Outcome of replaying or computing a receipt for `(key, request)`. -/
public inductive ReplayResult (Receipt : Type u) where
  /-- The original or newly computed receipt for this key and request. -/
  | recorded (receipt : Receipt)
  /-- The key already held a different request. -/
  | conflict
  deriving DecidableEq, BEq, Repr

/-- Outcome of a receipt-backed transition that checks replay before evaluating a guard. -/
public inductive GuardOutcome (Receipt : Type u) where
  /-- No entry existed and the guard accepted; `receipt` was freshly frozen at the key. -/
  | fresh (receipt : Receipt)
  /-- The key already held this exact request; its retained receipt was replayed without checking the guard. -/
  | replay (receipt : Receipt)
  /-- The key already held a different request. -/
  | conflict
  /-- No entry existed and the guard rejected; the map is unchanged. -/
  | rejected
  deriving DecidableEq, BEq, Repr

/-- An immutable request-and-receipt pair retained at a key. -/
@[ext]
public structure Record (Request : Type u) (Receipt : Type v) where
  /-- The immutable request bound to the key. -/
  request : Request
  /-- The immutable receipt recorded for that request. -/
  receipt : Receipt
  deriving DecidableEq, Repr

/-- A total map from keys to optional immutable receipt records. -/
public abbrev Map (Key : Type u) (Request : Type v) (Receipt : Type w) :=
  Key → Option (Record Request Receipt)

section Core

variable {Key : Type u} {Request : Type v} {Receipt : Type w}

/-- Update a single key in a receipt map without importing `Mathlib`. -/
@[expose] public def updateKey [DecidableEq Key]
    (map : Map Key Request Receipt) (key : Key) (value : Option (Record Request Receipt)) :
    Map Key Request Receipt :=
  fun other => if other = key then value else map other

/-- The empty receipt map with no recorded keys. -/
@[expose] public def empty : Map Key Request Receipt := fun _ => none

/-- Classify a proposed `(request, receipt)` against an already recorded entry. -/
@[expose] public def Record.classify [DecidableEq Request] [DecidableEq Receipt]
    (record : Record Request Receipt) (request : Request) (receipt : Receipt) : Result :=
  if record.request ≠ request then .mismatch
  else if record.receipt = receipt then .replay
  else .conflict

/-- Look up the receipt recorded for an exact request at `key`. -/
@[expose] public def lookup [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request) : Option Receipt :=
  match map key with
  | none => none
  | some record => if record.request = request then some record.receipt else none

/-- Commit a `(request, receipt)` pair if `key` is fresh, or classify against the existing record. -/
@[expose] public def commit [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    (map : Map Key Request Receipt) (key : Key) (request : Request) (receipt : Receipt) :
    Result × Map Key Request Receipt :=
  match map key with
  | none => (.fresh, updateKey map key (some ⟨request, receipt⟩))
  | some record => (record.classify request receipt, map)

/-- Replay the recorded receipt if `(key, request)` already exists, record `compute` if `key`
is fresh, or return `.conflict` if `key` holds a different request. -/
@[expose] public def replayOrRun [DecidableEq Key] [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request) (compute : Receipt) :
    ReplayResult Receipt × Map Key Request Receipt :=
  match map key with
  | none => (.recorded compute, updateKey map key (some ⟨request, compute⟩))
  | some record =>
    if record.request = request then (.recorded record.receipt, map)
    else (.conflict, map)

/-- Check an existing receipt at `key` before evaluating `guard`.
If `key` already holds `request`, replay its receipt even if `guard` is false.
If `key` holds a different request, return `.conflict`.
If `key` is fresh and `guard` holds, freeze the candidate `mkReceipt h` into `map`.
If `key` is fresh and `guard` fails, leave `map` unchanged and return `.rejected`. -/
@[expose] public def replayOrGuard [DecidableEq Key] [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request)
    (guard : Prop) [Decidable guard] (mkReceipt : guard → Receipt) :
    GuardOutcome Receipt × Map Key Request Receipt :=
  match map key with
  | some record =>
    if record.request = request then (.replay record.receipt, map)
    else (.conflict, map)
  | none =>
    if h : guard then
      let receipt := mkReceipt h
      (.fresh receipt, updateKey map key (some ⟨request, receipt⟩))
    else (.rejected, map)

/-- A map transition preserves every previously recorded `(request, receipt)` entry. -/
@[expose] public def Preserves (before after : Map Key Request Receipt) : Prop :=
  ∀ key record, before key = some record → after key = some record

public theorem Preserves.refl (map : Map Key Request Receipt) : Preserves map map :=
  fun _ _ recorded => recorded

public theorem Preserves.trans {a b c : Map Key Request Receipt}
    (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  fun key record recorded => bc key record (ab key record recorded)

/-- Filling an empty slot never overwrites any recorded request or receipt. -/
public theorem preserves_insert [DecidableEq Key] {map : Map Key Request Receipt} {key : Key}
    (emptySlot : map key = none) (row : Record Request Receipt) :
    Preserves map (updateKey map key (some row)) := by
  intro other prior recorded
  have diff : other ≠ key := fun eq => by rw [eq, emptySlot] at recorded; contradiction
  exact (ite_eq_right diff).trans recorded

end Core

end Hydra.Semantics.WithReceipts
