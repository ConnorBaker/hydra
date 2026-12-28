module

public import HydraFoundationAlgebras.WithReceipts
public import Cslib.Foundations.Relation.Preserves
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.PartialOrder

/-! Immutable keyed receipts and monotonic receipt-preserving transitions.

Once a key records a request and its receipt, subsequent attempts at that key
cannot overwrite the entry. Exact replays agree with the recorded receipt,
same-request differing receipts conflict, and differing requests mismatch. -/

namespace Hydra.Semantics.WithReceipts

section Core

variable {Key Request Receipt : Type*}

public theorem updateKey_eq_update [DecidableEq Key]
    (map : Map Key Request Receipt) (key : Key) (value : Option (Record Request Receipt)) :
    updateKey map key value = Function.update map key value := by
  funext k
  by_cases h : k = key
  · subst h; simp [updateKey]
  · simp [updateKey, h]

/-- Flat-domain partial order on receipt maps: `a ≤ b` iff `b` preserves every entry recorded in `a`. -/
public scoped instance instPartialOrderMap : PartialOrder (Map Key Request Receipt) where
  le := Preserves
  le_refl := Preserves.refl
  le_trans _ _ _ := Preserves.trans
  le_antisymm a b ab ba := by
    funext k
    cases ha : a k with
    | none =>
      cases hb : b k with
      | none => rfl
      | some record =>
        have := ba k record hb
        rw [ha] at this
        contradiction
    | some record =>
      exact (ab k record ha).symm

/-- Every `replayOrGuard` step preserves all previously recorded entries. -/
public theorem replayOrGuard_preserves [DecidableEq Key] [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request)
    (guard : Prop) [Decidable guard] (mkReceipt : guard → Receipt) :
    Preserves map (replayOrGuard map key request guard mkReceipt).2 := by
  cases atKey : map key with
  | some record =>
    by_cases eq : record.request = request <;>
      simpa [replayOrGuard, atKey, eq] using Preserves.refl map
  | none =>
    by_cases h : guard
    · intro other rec hrec
      have diff : other ≠ key := fun same => by subst same; rw [atKey] at hrec; contradiction
      simpa [replayOrGuard, atKey, h, updateKey_eq_update, Function.update_of_ne diff] using hrec
    · simpa [replayOrGuard, atKey, h] using Preserves.refl map

/-- On a fresh key where `guard` holds, `replayOrGuard` freezes `mkReceipt h` and tags it `.fresh`. -/
public theorem replayOrGuard_fresh [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {guard : Prop} [Decidable guard]
    (unseen : map key = none) (h : guard) (request : Request) (mkReceipt : guard → Receipt) :
    replayOrGuard map key request guard mkReceipt =
      (.fresh (mkReceipt h), Function.update map key (some ⟨request, mkReceipt h⟩)) := by
  simp [replayOrGuard, unseen, h, updateKey_eq_update]

/-- On an existing matching key, `replayOrGuard` replays the original receipt regardless of `guard`. -/
public theorem replayOrGuard_replay [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {receipt : Receipt}
    {guard : Prop} [Decidable guard] (mkReceipt : guard → Receipt)
    (recorded : map key = some ⟨request, receipt⟩) :
    replayOrGuard map key request guard mkReceipt = (.replay receipt, map) := by
  simp [replayOrGuard, recorded]

/-- On an existing key bound to a different request, `replayOrGuard` returns `.conflict` without changing `map`. -/
public theorem replayOrGuard_conflict [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {record : Record Request Receipt}
    {guard : Prop} [Decidable guard] (mkReceipt : guard → Receipt)
    (recorded : map key = some record) (different : record.request ≠ request) :
    replayOrGuard map key request guard mkReceipt = (.conflict, map) := by
  simp [replayOrGuard, recorded, different]

/-- On a fresh key where `guard` fails, `replayOrGuard` returns `.rejected` without changing `map`. -/
public theorem replayOrGuard_rejected [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {guard : Prop} [Decidable guard]
    (mkReceipt : guard → Receipt) (unseen : map key = none) (denied : ¬ guard) (request : Request) :
    replayOrGuard map key request guard mkReceipt = (.rejected, map) := by
  simp [replayOrGuard, unseen, denied]

/-- Every `replayOrRun` step preserves all previously recorded entries. -/
public theorem replayOrRun_preserves [DecidableEq Key] [DecidableEq Request]
    (map : Map Key Request Receipt) (key : Key) (request : Request) (compute : Receipt) :
    Preserves map (replayOrRun map key request compute).2 := by
  cases atKey : map key with
  | none =>
    intro other rec h
    have diff : other ≠ key := by
      intro same; subst same; rw [atKey] at h; contradiction
    simpa [replayOrRun, atKey, updateKey_eq_update, Function.update_of_ne diff] using h
  | some existing =>
    by_cases eq : existing.request = request <;>
      simpa [replayOrRun, atKey, eq] using Preserves.refl map

/-- Replaying or running at a fresh key records `compute` and returns `.recorded compute`. -/
public theorem replayOrRun_fresh [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} (fresh : map key = none)
    (request : Request) (compute : Receipt) :
    replayOrRun map key request compute =
      (.recorded compute, Function.update map key (some ⟨request, compute⟩)) := by
  simp [replayOrRun, fresh, updateKey_eq_update]

/-- Replaying the exact same request returns the original recorded receipt without changing `map`. -/
public theorem replayOrRun_replay [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {request : Request} {receipt : Receipt}
    (recorded : map key = some ⟨request, receipt⟩) (compute : Receipt) :
    replayOrRun map key request compute = (.recorded receipt, map) := by
  simp [replayOrRun, recorded]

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

/-- Any single recorded entry survives an arbitrary finite sequence of steps. -/
public theorem record_survives_steps (h : Hom State Key Request Receipt) {before after : State}
    (steps : Relation.ReflTransGen h.step before after) {key : Key}
    {record : Record Request Receipt} (recorded : h.records before key = some record) :
    h.records after key = some record := by
  have hpres : Relation.Preserves h.step (fun s => h.records s key = some record) :=
    fun _ _ step held => h.preserves step key record held
  exact (Relation.preserves_reflTransGen_iff.mpr hpres) steps recorded

end Hom

namespace BoundedAllocator

/-- A cursor and the immutable rows allocated before it. The native row is
also the receipt: a retry observes all its fields, not the new candidate. -/
public structure State (Key Row : Type*) where
  history : Key → Option Row
  next : Nat

variable {Key Row Request : Type*}

@[expose] public def empty (first : Nat) : State Key Row := ⟨fun _ => none, first⟩

/-- All allocations precede the cursor. Equal allocated keys identify the same
origin. Equality of the whole key can be stricter than equality of its number. -/
@[expose] public def Valid (idOf : Row → Nat) (s : State Key Row)
    (sameKey : Row → Row → Prop := fun a b => idOf a = idOf b) : Prop :=
  (∀ k r, s.history k = some r → idOf r < s.next) ∧
  (∀ k₁ k₂ r₁ r₂, s.history k₁ = some r₁ → s.history k₂ = some r₂ → sameKey r₁ r₂ → k₁ = k₂)

public theorem valid_empty (idOf : Row → Nat) (sameKey : Row → Row → Prop) (first : Nat) :
    Valid idOf (empty first : State Key Row) sameKey := by simp [Valid, empty]

section Allocation
variable [DecidableEq Key] [DecidableEq Request]

/-- Replay or conflict before testing the exclusive bound. A fresh row must
retain the submitted request, but may carry additional immutable fields. -/
@[expose, inline] public def allocate (s : State Key Row) (bound : Nat) (key : Key)
    (observe : Row → Request) (request : Request)
    (fresh : (n : Nat) → n < bound → {r : Row // observe r = request}) : GuardOutcome Row × State Key Row :=
  match s.history key with
  | some row => (if observe row = request then .replay row else .conflict, s)
  | none =>
    if room : s.next < bound then
      let row := (fresh s.next room).val
      (.fresh row, ⟨Function.update s.history key (some row), s.next.succ⟩)
    else (.rejected, s)

variable {s : State Key Row} {bound : Nat} {key : Key} {observe : Row → Request} {request : Request}
  {fresh : (n : Nat) → n < bound → {r : Row // observe r = request}}

public theorem allocate_fresh (unseen : s.history key = none) (room : s.next < bound) :
    allocate s bound key observe request fresh =
      let row := (fresh s.next room).val
      (.fresh row, ⟨Function.update s.history key (some row), s.next.succ⟩) := by
  simp [allocate, unseen, room]

public theorem allocate_replay {r : Row} (recorded : s.history key = some r) (same : observe r = request) :
    allocate s bound key observe request fresh = (.replay r, s) := by simp [allocate, recorded, same]

public theorem allocate_conflict {r : Row} (recorded : s.history key = some r) (different : observe r ≠ request) :
    allocate s bound key observe request fresh = (.conflict, s) := by simp [allocate, recorded, different]

public theorem allocate_exhausted (unseen : s.history key = none) (full : ¬ s.next < bound) :
    allocate s bound key observe request fresh = (.rejected, s) := by simp [allocate, unseen, full]

public theorem allocate_preserves {k : Key} {r : Row} (recorded : s.history k = some r) :
    (allocate s bound key observe request fresh).2.history k = some r := by
  unfold allocate
  split
  · exact recorded
  · rename_i missing
    have different : k ≠ key := fun e => by subst k; rw [missing] at recorded; contradiction
    split <;> simpa [different] using recorded

public theorem allocate_preserves_valid {idOf : Row → Nat} {sameKey : Row → Row → Prop}
    (proj : ∀ {a b}, sameKey a b → idOf a = idOf b)
    (freshId : ∀ n (h : n < bound), idOf (fresh n h).val = n) (valid : Valid idOf s sameKey) :
    Valid idOf (allocate s bound key observe request fresh).2 sameKey := by
  unfold allocate
  split
  · exact valid
  split
  case isFalse => exact valid
  rename_i room
  have alloc := freshId s.next room
  refine ⟨fun k r h => ?_, fun k₁ k₂ r₁ r₂ h₁ h₂ same => ?_⟩
  · simp only [Function.update_apply] at h
    split at h
    · cases h; exact Nat.lt_succ_of_le alloc.le
    · exact Nat.lt_succ_of_lt (valid.1 k r h)
  · simp only [Function.update_apply] at h₁ h₂
    split at h₁ <;> split at h₂
    · exact (‹k₁ = key›).trans (‹k₂ = key›).symm
    · cases h₁; exact ((valid.1 k₂ r₂ h₂).ne ((proj same).symm.trans alloc)).elim
    · cases h₂; exact ((valid.1 k₁ r₁ h₁).ne ((proj same).trans alloc)).elim
    · exact valid.2 k₁ k₂ r₁ r₂ h₁ h₂ same

end Allocation

/-- The frontier starts at `first` on an empty history and otherwise lies
immediately after the greatest allocated number. -/
@[expose] public def Frontier (idOf : Row → Nat) (first : Nat) (s : State Key Row) : Prop :=
  (∀ k r, s.history k = some r → idOf r < s.next) ∧
  ((s.next = first ∧ ∀ k, s.history k = none) ∨ ∃ k r, s.history k = some r ∧ idOf r + 1 = s.next)

/-- Agreement on the rows and the empty-or-max cursor rule recovers the exact state. -/
public theorem recover_iff (idOf : Row → Nat) (first : Nat) (s₁ s₂ : State Key Row)
    (h₁ : Frontier idOf first s₁) :
    s₂ = s₁ ↔ (∀ k, s₂.history k = s₁.history k) ∧ Frontier idOf first s₂ := by
  refine ⟨by rintro rfl; exact ⟨fun _ => rfl, h₁⟩, fun ⟨rows, above, alt⟩ => congrArg₂ State.mk (funext rows) ?_⟩
  rcases alt with ⟨start, empty⟩ | ⟨k, r, stored, last⟩ <;> rcases h₁.2 with ⟨start', empty'⟩ | ⟨j, t, kept, top⟩
  · exact start.trans start'.symm
  · cases (empty j).symm.trans ((rows j).trans kept)
  · cases stored.symm.trans ((rows k).trans (empty' k))
  · have := h₁.1 k r ((rows k).symm.trans stored); have := above j t ((rows j).trans kept); omega

end BoundedAllocator

end Hydra.Semantics.WithReceipts
