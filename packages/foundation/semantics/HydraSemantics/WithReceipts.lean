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

/-- Outcome of a receipt-backed transition that checks replay before evaluating a guard. -/
public inductive GuardOutcome (Receipt : Type*) where
  /-- No entry existed and the guard accepted; `receipt` was freshly frozen at the key. -/
  | fresh (receipt : Receipt)
  /-- The key already held this exact request; its retained receipt was replayed without checking the guard. -/
  | replay (receipt : Receipt)
  /-- The key already held a different request. -/
  | conflict
  /-- No entry existed and the guard rejected; the map is unchanged. -/
  | rejected
  deriving DecidableEq, BEq, Repr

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

section BoundedAllocator
namespace BoundedAllocator

public structure State (Key Request Receipt : Type*) where
  next : Nat
  records : Map Key Request Receipt

public inductive Outcome (Receipt : Type*) where
  | fresh (receipt : Receipt) | replay (receipt : Receipt) | conflict | exhausted
  deriving DecidableEq, Repr

variable {Key Request Receipt : Type*}

@[expose] public def empty (first : Nat) : State Key Request Receipt := ⟨first, WithReceipts.empty⟩

/-- Allocate a contiguous batch of `count` identifiers starting at `state.next`, checking
replay before the capacity guard and freezing the candidate receipt on a fresh write. -/
@[expose] public def allocateBatch [DecidableEq Key] [DecidableEq Request]
    (state : State Key Request Receipt) (bound count : Nat) (key : Key) (request : Request)
    (mkReceipt : (start : Nat) → start + count ≤ bound → Receipt) :
    Outcome Receipt × State Key Request Receipt :=
  match state.records key with
  | some record => if record.request = request then (.replay record.receipt, state) else (.conflict, state)
  | none => if room : state.next + count ≤ bound then
      let receipt := mkReceipt state.next room
      (.fresh receipt, ⟨state.next + count, updateKey state.records key (some ⟨request, receipt⟩)⟩)
    else (.exhausted, state)

@[expose] public def allocate [DecidableEq Key] [DecidableEq Request]
    (state : State Key Request Receipt) (bound : Nat) (key : Key) (request : Request)
    (mkReceipt : (n : Nat) → n < bound → Receipt) : Outcome Receipt × State Key Request Receipt :=
  match state.records key with
  | some record => if record.request = request then (.replay record.receipt, state) else (.conflict, state)
  | none => if room : state.next < bound then
      let receipt := mkReceipt state.next room
      (.fresh receipt, ⟨state.next.succ, updateKey state.records key (some ⟨request, receipt⟩)⟩)
    else (.exhausted, state)

@[expose] public def ValidRel (idOf : Receipt → Nat) (sameKey : Receipt → Receipt → Prop)
    (state : State Key Request Receipt) : Prop :=
  (∀ key rec, state.records key = some rec → idOf rec.receipt < state.next) ∧
  (∀ k₁ k₂ r₁ r₂, state.records k₁ = some r₁ → state.records k₂ = some r₂ → sameKey r₁.receipt r₂.receipt → k₁ = k₂)

@[expose] public def Valid (idOf : Receipt → Nat) (state : State Key Request Receipt) : Prop :=
  ValidRel idOf (fun a b => idOf a = idOf b) state

public theorem valid_empty (idOf : Receipt → Nat) (first : Nat) :
    Valid idOf (empty first : State Key Request Receipt) := by simp [Valid, ValidRel, empty, WithReceipts.empty]

variable [DecidableEq Key] [DecidableEq Request]

public theorem allocateBatch_fresh {state : State Key Request Receipt} {bound count : Nat}
    {key : Key} {request : Request}
    {mkReceipt : (start : Nat) → start + count ≤ bound → Receipt}
    (unseen : state.records key = none) (room : state.next + count ≤ bound) :
    allocateBatch state bound count key request mkReceipt =
      (.fresh (mkReceipt state.next room),
        ⟨state.next + count, Function.update state.records key (some ⟨request, mkReceipt state.next room⟩)⟩) := by
  simp [allocateBatch, unseen, room, updateKey_eq_update]

public theorem allocateBatch_replay {state : State Key Request Receipt} {bound count : Nat}
    {key : Key} {request : Request} {receipt : Receipt}
    (mkReceipt : (start : Nat) → start + count ≤ bound → Receipt)
    (recorded : state.records key = some ⟨request, receipt⟩) :
    allocateBatch state bound count key request mkReceipt = (.replay receipt, state) := by
  simp [allocateBatch, recorded]

public theorem allocateBatch_conflict {state : State Key Request Receipt} {bound count : Nat}
    {key : Key} {request : Request} {record : Record Request Receipt}
    (mkReceipt : (start : Nat) → start + count ≤ bound → Receipt)
    (recorded : state.records key = some record) (different : record.request ≠ request) :
    allocateBatch state bound count key request mkReceipt = (.conflict, state) := by
  simp [allocateBatch, recorded, different]

public theorem allocateBatch_exhausted {state : State Key Request Receipt} {bound count : Nat}
    {key : Key} {request : Request}
    (mkReceipt : (start : Nat) → start + count ≤ bound → Receipt)
    (unseen : state.records key = none) (full : ¬ state.next + count ≤ bound) :
    allocateBatch state bound count key request mkReceipt = (.exhausted, state) := by
  simp [allocateBatch, unseen, full]

public theorem allocateBatch_preserves (state : State Key Request Receipt) (bound count : Nat)
    (key : Key) (request : Request)
    (mkReceipt : (start : Nat) → start + count ≤ bound → Receipt) :
    Preserves state.records (allocateBatch state bound count key request mkReceipt).2.records := by
  cases atKey : state.records key with
  | some r => by_cases eq : r.request = request <;> simp [allocateBatch, atKey, eq, Preserves.refl]
  | none =>
    by_cases room : state.next + count ≤ bound
    · intro k r h; have diff : k ≠ key := fun same => by subst k; rw [atKey] at h; contradiction
      simpa [allocateBatch_fresh atKey room, Function.update_of_ne diff] using h
    · simp [allocateBatch_exhausted mkReceipt atKey room, Preserves.refl]

public theorem allocate_fresh {state : State Key Request Receipt} {bound : Nat} {key : Key} {request : Request}
    {mkReceipt : (n : Nat) → n < bound → Receipt} (unseen : state.records key = none) (room : state.next < bound) :
    allocate state bound key request mkReceipt = (.fresh (mkReceipt state.next room),
      ⟨state.next.succ, Function.update state.records key (some ⟨request, mkReceipt state.next room⟩)⟩) := by
  simp [allocate, unseen, room, updateKey_eq_update]

public theorem allocate_replay {state : State Key Request Receipt} {bound : Nat} {key : Key} {request : Request}
    {receipt : Receipt} (mkReceipt : (n : Nat) → n < bound → Receipt) (recorded : state.records key = some ⟨request, receipt⟩) :
    allocate state bound key request mkReceipt = (.replay receipt, state) := by simp [allocate, recorded]

public theorem allocate_conflict {state : State Key Request Receipt} {bound : Nat} {key : Key} {request : Request}
    {record : Record Request Receipt} (mkReceipt : (n : Nat) → n < bound → Receipt)
    (recorded : state.records key = some record) (different : record.request ≠ request) :
    allocate state bound key request mkReceipt = (.conflict, state) := by simp [allocate, recorded, different]

public theorem allocate_exhausted {state : State Key Request Receipt} {bound : Nat} {key : Key} {request : Request}
    (mkReceipt : (n : Nat) → n < bound → Receipt) (unseen : state.records key = none) (full : ¬ state.next < bound) :
    allocate state bound key request mkReceipt = (.exhausted, state) := by simp [allocate, unseen, full]

public theorem allocate_preserves (state : State Key Request Receipt) (bound : Nat) (key : Key)
    (request : Request) (mkReceipt : (n : Nat) → n < bound → Receipt) :
    Preserves state.records (allocate state bound key request mkReceipt).2.records := by
  cases atKey : state.records key with
  | some r => by_cases eq : r.request = request <;> simp [allocate, atKey, eq, Preserves.refl]
  | none =>
    by_cases room : state.next < bound
    · intro k r h; have diff : k ≠ key := fun same => by subst k; rw [atKey] at h; contradiction
      simpa [allocate_fresh atKey room, Function.update_of_ne diff] using h
    · simp [allocate_exhausted mkReceipt atKey room, Preserves.refl]

public theorem allocate_preserves_validRel {idOf : Receipt → Nat} {sameKey : Receipt → Receipt → Prop}
    (proj : ∀ {a b}, sameKey a b → idOf a = idOf b) {state : State Key Request Receipt} (bound : Nat)
    (key : Key) (request : Request) {mkReceipt : (n : Nat) → n < bound → Receipt}
    (freshId : ∀ n (h : n < bound), idOf (mkReceipt n h) = n) (valid : ValidRel idOf sameKey state) :
    ValidRel idOf sameKey (allocate state bound key request mkReceipt).2 := by
  cases atKey : state.records key with
  | some existing => by_cases eq : existing.request = request <;> simpa [allocate, atKey, eq] using valid
  | none =>
    by_cases room : state.next < bound
    case neg => simpa [allocate_exhausted mkReceipt atKey room] using valid
    rw [allocate_fresh atKey room]
    have alloc : idOf (mkReceipt state.next room) = state.next := freshId _ room
    refine ⟨fun k r h => ?_, fun k₁ k₂ r₁ r₂ h₁ h₂ same => ?_⟩
    · by_cases eq : k = key
      · subst k; simp_all; subst r; simp [freshId]
      · simp_all; exact Nat.lt_succ_of_lt (valid.1 k r h)
    · by_cases e₁ : k₁ = key <;> by_cases e₂ : k₂ = key
      · exact e₁.trans e₂.symm
      · subst k₁; simp only [Function.update_self, Option.some.injEq, Function.update_of_ne e₂] at h₁ h₂
        subst r₁; exact (Nat.lt_irrefl _ (((proj same).symm.trans alloc) ▸ valid.1 k₂ r₂ h₂)).elim
      · subst k₂; simp only [Function.update_of_ne e₁, Function.update_self, Option.some.injEq] at h₁ h₂
        subst r₂; exact (Nat.lt_irrefl _ (((proj same).trans alloc) ▸ valid.1 k₁ r₁ h₁)).elim
      · simp only [Function.update_of_ne e₁, Function.update_of_ne e₂] at h₁ h₂; exact valid.2 k₁ k₂ r₁ r₂ h₁ h₂ same

public theorem allocate_preserves_valid {idOf : Receipt → Nat} {state : State Key Request Receipt}
    (bound : Nat) (key : Key) (request : Request) {mkReceipt : (n : Nat) → n < bound → Receipt}
    (freshId : ∀ n (h : n < bound), idOf (mkReceipt n h) = n) (valid : Valid idOf state) :
    Valid idOf (allocate state bound key request mkReceipt).2 :=
  allocate_preserves_validRel (fun h => h) bound key request freshId valid

omit [DecidableEq Key] [DecidableEq Request] in
public theorem recover_iff (idOf : Receipt → Nat) (first : Nat) (s₁ s₂ : State Key Request Receipt)
    (h₁ : (∀ k r, s₁.records k = some r → idOf r.receipt < s₁.next) ∧
      ((s₁.next = first ∧ ∀ k, s₁.records k = none) ∨ ∃ k r, s₁.records k = some r ∧ idOf r.receipt + 1 = s₁.next)) :
    s₂ = s₁ ↔ (∀ k, s₂.records k = s₁.records k) ∧
      (∀ k r, s₂.records k = some r → idOf r.receipt < s₂.next) ∧
      ((s₂.next = first ∧ ∀ k, s₂.records k = none) ∨ ∃ k r, s₂.records k = some r ∧ idOf r.receipt + 1 = s₂.next) := by
  refine ⟨by rintro rfl; exact ⟨fun _ => rfl, h₁⟩, fun ⟨rows, above, alt⟩ => congrArg₂ State.mk ?_ (funext rows)⟩
  rcases alt with ⟨start, empty⟩ | ⟨k, r, stored, last⟩ <;> rcases h₁.2 with ⟨start', empty'⟩ | ⟨j, t, kept, top⟩
  · exact start.trans start'.symm
  · cases (empty j).symm.trans ((rows j).trans kept)
  · cases stored.symm.trans ((rows k).trans (empty' k))
  · have := h₁.1 k r ((rows k).symm.trans stored); have := above j t ((rows j).trans kept); omega

end BoundedAllocator
end BoundedAllocator

end Hydra.Semantics.WithReceipts
