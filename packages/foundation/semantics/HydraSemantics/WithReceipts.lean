module

public import HydraFoundationAlgebras.WithReceipts
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-! Immutable keyed receipts and monotonic receipt-preserving transitions.

Once a key records a request and its receipt, subsequent attempts at that key
cannot overwrite the entry. Exact replays agree with the recorded receipt,
same-request differing receipts conflict, and differing requests mismatch. -/

namespace Hydra.Semantics.WithReceipts

section Core

variable {Key Request Receipt : Type*}

private theorem updateKey_eq_update [DecidableEq Key]
    (map : Map Key Request Receipt) (key : Key) (value : Option (Record Request Receipt)) :
    updateKey map key value = Function.update map key value := by
  funext k
  by_cases h : k = key
  · subst h; simp [updateKey]
  · simp [updateKey, h]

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
  simp [commit, fresh, updateKey_eq_update]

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
    simpa [commit, atKey, updateKey_eq_update, Function.update_of_ne diff] using h
  | some existing =>
    simpa [commit, atKey] using Preserves.refl map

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

/-- Proposing a different request at an occupied key returns `.conflict` without changing `map`. -/
public theorem replayOrRun_conflict [DecidableEq Key] [DecidableEq Request]
    {map : Map Key Request Receipt} {key : Key} {record : Record Request Receipt}
    {request : Request} (recorded : map key = some record) (different : record.request ≠ request)
    (compute : Receipt) :
    replayOrRun map key request compute = (.conflict, map) := by
  simp [replayOrRun, recorded, different]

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

public theorem last_then_exhausted {state : State Key Request Receipt} {bound : Nat} {k₁ k₂ : Key} {r₁ r₂ : Request}
    (mkReceipt : (n : Nat) → n < bound → Receipt) (last : state.next.succ = bound)
    (unseen₁ : state.records k₁ = none) (unseen₂ : state.records k₂ = none) (distinct : k₂ ≠ k₁) :
    let step := allocate state bound k₁ r₁ mkReceipt
    ∃ receipt, step.1 = .fresh receipt ∧ receipt = mkReceipt state.next (last ▸ Nat.lt_succ_self state.next) ∧
      allocate step.2 bound k₂ r₂ mkReceipt = (.exhausted, step.2) ∧
      allocate step.2 bound k₁ r₁ mkReceipt = (.replay receipt, step.2) := by
  have room : state.next < bound := last ▸ Nat.lt_succ_self state.next
  dsimp only; rw [allocate_fresh unseen₁ room]
  exact ⟨_, rfl, rfl, allocate_exhausted mkReceipt (by simpa [Function.update_of_ne distinct] using unseen₂)
    (last ▸ Nat.lt_irrefl _), allocate_replay mkReceipt (Function.update_self ..)⟩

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
