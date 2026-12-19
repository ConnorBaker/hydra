module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-! Immutable keyed receipts and monotonic receipt-preserving transitions.

Once a key records a request and its receipt, subsequent attempts at that key
cannot overwrite the entry. Exact replays agree with the recorded receipt,
same-request differing receipts conflict, and differing requests mismatch. -/

namespace Hydra.Semantics.WithReceipts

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

/-- An immutable request-and-receipt pair retained at a key. -/
@[ext]
public structure Record (Request Receipt : Type*) where
  /-- The immutable request bound to the key. -/
  request : Request
  /-- The immutable receipt recorded for that request. -/
  receipt : Receipt
  deriving DecidableEq, Repr

/-- A total map from keys to optional immutable receipt records. -/
public abbrev Map (Key Request Receipt : Type*) := Key → Option (Record Request Receipt)

section Core

variable {Key Request Receipt : Type*}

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
  | none => (.fresh, Function.update map key (some ⟨request, receipt⟩))
  | some record => (record.classify request receipt, map)

/-- A map transition preserves every previously recorded `(request, receipt)` entry. -/
@[expose] public def Preserves (before after : Map Key Request Receipt) : Prop :=
  ∀ key record, before key = some record → after key = some record

public theorem Preserves.refl (map : Map Key Request Receipt) : Preserves map map :=
  fun _ _ recorded => recorded

public theorem Preserves.trans {a b c : Map Key Request Receipt}
    (ab : Preserves a b) (bc : Preserves b c) : Preserves a c :=
  fun key record recorded => bc key record (ab key record recorded)

/-- A request-scoped lookup returns `none` exactly when no matching record is stored. -/
public theorem lookup_eq_none_iff [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request) :
    lookup map key request = none ↔
      map key = none ∨ ∃ record, map key = some record ∧ record.request ≠ request := by
  cases atKey : map key with
  | none => simp [lookup, atKey]
  | some record =>
    by_cases same : record.request = request
    · simp [lookup, atKey, same]
    · simp [lookup, atKey, same]

/-- A stored record for `request` is returned by `lookup`. -/
public theorem lookup_recorded [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {receipt : Receipt}
    (recorded : map key = some ⟨request, receipt⟩) :
    lookup map key request = some receipt := by
  simp [lookup, recorded]

/-- Committing against an existing or fresh key agrees with `lookup` on replays,
conflicts, and mismatches. -/
public theorem lookup_agrees_with_commit [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    (map : Map Key Request Receipt) (key : Key) (request : Request) (receipt : Receipt) :
    ((commit map key request receipt).1 = .fresh ↔ map key = none) ∧
    ((commit map key request receipt).1 = .replay ↔ lookup map key request = some receipt) ∧
    ((commit map key request receipt).1 = .conflict ↔
      ∃ prior, lookup map key request = some prior ∧ prior ≠ receipt) ∧
    ((commit map key request receipt).1 = .mismatch ↔
      ∃ record, map key = some record ∧ record.request ≠ request) := by
  cases atKey : map key with
  | none => simp [commit, lookup, atKey]
  | some record =>
    by_cases sameReq : record.request = request
    · by_cases sameRec : record.receipt = receipt
      · simp [commit, Record.classify, lookup, atKey, sameReq, sameRec]
      · simp [commit, Record.classify, lookup, atKey, sameReq, sameRec]
    · simp [commit, Record.classify, lookup, atKey, sameReq]

/-- Committing at an unoccupied key records the pair and returns `.fresh`. -/
public theorem commit_fresh [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    {map : Map Key Request Receipt} {key : Key} (fresh : map key = none)
    (request : Request) (receipt : Receipt) :
    commit map key request receipt = (.fresh, Function.update map key (some ⟨request, receipt⟩)) := by
  simp [commit, fresh]

/-- Replaying the exact same request and receipt returns `.replay` without changing the map. -/
public theorem commit_replay [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {receipt : Receipt}
    (recorded : map key = some ⟨request, receipt⟩) :
    commit map key request receipt = (.replay, map) := by
  simp [commit, Record.classify, recorded]

/-- Proposing a different receipt for the same recorded request returns `.conflict`
without overwriting the original receipt. -/
public theorem commit_conflict [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {prior receipt : Receipt}
    (recorded : map key = some ⟨request, prior⟩) (different : prior ≠ receipt) :
    commit map key request receipt = (.conflict, map) := by
  simp [commit, Record.classify, recorded, different]

/-- Proposing a different request at an occupied key returns `.mismatch` without modifying the map. -/
public theorem commit_mismatch [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    {map : Map Key Request Receipt} {key : Key} {record : Record Request Receipt}
    {request : Request} (recorded : map key = some record)
    (different : record.request ≠ request) (receipt : Receipt) :
    commit map key request receipt = (.mismatch, map) := by
  simp [commit, Record.classify, recorded, different]

/-- Every commit preserves all previously recorded entries. -/
public theorem commit_preserves [DecidableEq Key] [DecidableEq Request] [DecidableEq Receipt]
    (map : Map Key Request Receipt) (key : Key) (request : Request) (receipt : Receipt) :
    Preserves map (commit map key request receipt).2 := by
  cases atKey : map key with
  | none =>
    intro other rec h
    have diff : other ≠ key := by
      intro same
      subst same
      rw [atKey] at h
      contradiction
    simpa [commit, atKey, Function.update_of_ne diff] using h
  | some existing =>
    simpa [commit, atKey] using Preserves.refl map

end Core

/-- A transition system whose steps preserve a projected `WithReceipts.Map`. -/
public structure Hom (State Key Request Receipt : Type*) where
  /-- Project concrete state to its immutable receipt map. -/
  records : State → Map Key Request Receipt
  /-- Step relation on concrete states. -/
  step : State → State → Prop
  /-- Every concrete step preserves all previously recorded receipts. -/
  preserves : ∀ {before after}, step before after → Preserves (records before) (records after)

namespace Hom

variable {State Key Request Receipt : Type*}

/-- Any finite sequence of steps preserves all previously recorded receipts. -/
public theorem preserves_steps (h : Hom State Key Request Receipt) {before after : State}
    (steps : Relation.ReflTransGen h.step before after) :
    Preserves (h.records before) (h.records after) := by
  induction steps with
  | refl => exact Preserves.refl _
  | tail _ step ih => exact ih.trans (h.preserves step)

/-- Any single recorded entry survives an arbitrary finite sequence of steps. -/
public theorem record_survives_steps (h : Hom State Key Request Receipt) {before after : State}
    (steps : Relation.ReflTransGen h.step before after) {key : Key}
    {record : Record Request Receipt} (recorded : h.records before key = some record) :
    h.records after key = some record :=
  h.preserves_steps steps key record recorded

/-- Any request-scoped receipt observation survives an arbitrary finite sequence of steps. -/
public theorem lookup_survives_steps [DecidableEq Request] (h : Hom State Key Request Receipt)
    {before after : State} (steps : Relation.ReflTransGen h.step before after) {key : Key}
    {request : Request} {receipt : Receipt}
    (found : lookup (h.records before) key request = some receipt) :
    lookup (h.records after) key request = some receipt := by
  cases atKey : h.records before key with
  | none => simp [lookup, atKey] at found
  | some record =>
    have survives := h.record_survives_steps steps atKey
    simpa [lookup, atKey, survives] using found

end Hom

end Hydra.Semantics.WithReceipts
