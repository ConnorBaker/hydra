module

public import HydraRegistryRealizationApi.Types
import all HydraRegistryRealizationApi.Types
public import HydraSemantics.WithReceipts

/-! A recoverable registration binds a realization intent to a completion
generation. The report address and attributed payload remain evidence for the
binding. Current demand, placement, and assignment are separate decisions. -/

namespace Hydra.Realization.Registration

open Hydra.Completion (Key)
open Hydra.Semantics.WithReceipts

/-- Immutable evidence and its associated completion generation. -/
public structure Binding (Evidence : Type*) where
  /-- The accepted report position recorded by the first registration. -/
  ordinal : Nat
  /-- The exact evidence recorded by the first registration. -/
  evidence : Evidence
  /-- The completion generation allocated to this logical intent. -/
  key : Key

/-- One reference registry. The service gives this registry an exclusive
request-ID range disjoint from other users of the completion key space. -/
public structure State (Attempt Name Selection Evidence : Type*) where
  /-- The next request identifier, represented without fixed-width overflow. -/
  next : Nat
  /-- The committed bindings, indexed by exact logical origin. -/
  bindings : Origin Attempt Name Selection → Option (Binding Evidence)

namespace State

variable {Attempt Name Selection Evidence : Type*}

/-- The empty registry begins at the lower bound of its supplied range. -/
public def empty (first : Nat) : State Attempt Name Selection Evidence :=
  ⟨first, fun _ => none⟩

/-- Allocated requests are below the cursor and each completion key identifies
one logical origin within this registry's scope. -/
public def Valid (state : State Attempt Name Selection Evidence) : Prop :=
  (∀ origin bound, state.bindings origin = some bound → bound.key.request.toNat < state.next) ∧
  (∀ left right first second, state.bindings left = some first → state.bindings right = some second →
    first.key = second.key → left = right)

/-- An empty range has no prior allocations or key aliases. -/
public theorem valid_empty (first : Nat) : (empty first : State Attempt Name Selection Evidence).Valid := by
  simp [Valid, empty]

private abbrev toBA (s : State Attempt Name Selection Evidence) :
    BoundedAllocator.State (Origin Attempt Name Selection) (Nat × Evidence) Key :=
  ⟨s.next, fun o => (s.bindings o).map fun b => ⟨(b.ordinal, b.evidence), b.key⟩⟩

private abbrev ofBA (s : BoundedAllocator.State (Origin Attempt Name Selection) (Nat × Evidence) Key) :
    State Attempt Name Selection Evidence :=
  ⟨s.next, fun o => (s.records o).map fun r => ⟨r.request.1, r.request.2, r.receipt⟩⟩

private abbrev mkKey {upper : Nat} (n : Nat) (h : n < min upper UInt64.size) : Key :=
  ⟨UInt64.ofNatLT n (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)), 0⟩

private theorem ofBA_update [DecidableEq (Origin Attempt Name Selection)]
    (state : State Attempt Name Selection Evidence) (next : Nat)
    (origin : Origin Attempt Name Selection) (ordinal : Nat) (evidence : Evidence) (key : Key) :
    ofBA ⟨next, Function.update (toBA state).records origin (some ⟨(ordinal, evidence), key⟩)⟩ =
      ⟨next, Function.update state.bindings origin (some ⟨ordinal, evidence, key⟩)⟩ := by
  refine congrArg (State.mk next) (funext fun o => ?_)
  by_cases h : o = origin <;> cases ho : state.bindings o <;> simp [h, ho]

private theorem toBA_ofBA (s : BoundedAllocator.State (Origin Attempt Name Selection) (Nat × Evidence) Key) :
    toBA (ofBA s) = s :=
  congrArg (BoundedAllocator.State.mk s.next) (funext fun o => by cases ho : s.records o <;> simp [ho])

private theorem valid_iff_ba (state : State Attempt Name Selection Evidence) :
    state.Valid ↔ BoundedAllocator.ValidRel (fun k : Key => k.request.toNat) (· = ·) (toBA state) := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨fun o r hr => ?_, fun l r r₁ r₂ hr₁ hr₂ eq => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hr; exact h₁ o b hb
  · obtain ⟨b₁, hb₁, rfl⟩ := Option.map_eq_some_iff.mp hr₁
    obtain ⟨b₂, hb₂, rfl⟩ := Option.map_eq_some_iff.mp hr₂; exact h₂ l r b₁ b₂ hb₁ hb₂ eq
  · exact h₁ o ⟨(r.ordinal, r.evidence), r.key⟩ (by simp [hr])
  · exact h₂ l r ⟨(r₁.ordinal, r₁.evidence), r₁.key⟩ ⟨(r₂.ordinal, r₂.evidence), r₂.key⟩
      (by simp [hr₁]) (by simp [hr₂]) eq

variable [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]

/-- Replay the immutable binding or allocate a fresh request at generation zero. -/
public def ensure (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) : Result × State Attempt Name Selection Evidence :=
  let (out, next) := BoundedAllocator.allocate (toBA state) (min upper UInt64.size)
    intent.origin (intent.ordinal, intent.evidence) mkKey
  (match out with | .fresh k | .replay k => .registered k | .conflict => .conflict | .exhausted => .exhausted,
    match out with | .fresh _ => ofBA next | _ => state)

/-- An exact replay recovers the original key with no state change, even after exhaustion. -/
public theorem ensure_replay (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (key : Key)
    (recorded : state.bindings intent.origin = some ⟨intent.ordinal, intent.evidence, key⟩) :
    state.ensure upper intent = (.registered key, state) := by
  rw [ensure, BoundedAllocator.allocate_replay (key := intent.origin) (receipt := key) mkKey (by simp [recorded])]

/-- Changing the accepted ordinal or evidence for a bound origin conflicts and preserves the binding. -/
public theorem ensure_conflict (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (bound : Binding Evidence)
    (recorded : state.bindings intent.origin = some bound)
    (different : ¬ (bound.ordinal = intent.ordinal ∧ bound.evidence = intent.evidence)) :
    state.ensure upper intent = (.conflict, state) := by
  rw [ensure, BoundedAllocator.allocate_conflict (key := intent.origin)
    (record := ⟨(bound.ordinal, bound.evidence), bound.key⟩) mkKey (by simp [recorded])
    (fun eq => different (Prod.mk.inj eq))]

/-- New registrations install their first binding and advance the cursor. -/
public theorem ensure_fresh (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (unseen : state.bindings intent.origin = none)
    (room : state.next < upper ∧ state.next < UInt64.size) :
    let key : Key := ⟨UInt64.ofNatLT state.next room.2, 0⟩
    state.ensure upper intent = (.registered key, ⟨state.next.succ,
      Function.update state.bindings intent.origin (some ⟨intent.ordinal, intent.evidence, key⟩)⟩) := by
  rw [ensure, BoundedAllocator.allocate_fresh (by simp [unseen] : (toBA state).records _ = _) (Nat.lt_min.mpr room)]
  exact Prod.ext rfl (ofBA_update state state.next.succ intent.origin intent.ordinal intent.evidence _)

/-- Fresh requests are refused once the configured or key-type limit is reached. -/
public theorem ensure_exhausted (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (unseen : state.bindings intent.origin = none)
    (full : ¬ (state.next < upper ∧ state.next < UInt64.size)) :
    state.ensure upper intent = (.exhausted, state) := by
  rw [ensure, BoundedAllocator.allocate_exhausted (key := intent.origin) mkKey
    (by simp [unseen]) (by simpa [Nat.lt_min] using full)]

/-- The first binding remains available through further registrations. -/
public theorem binding_preserved (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (origin : Origin Attempt Name Selection)
    (bound : Binding Evidence) (recorded : state.bindings origin = some bound) :
    (state.ensure upper intent).2.bindings origin = some bound := by
  have pres := BoundedAllocator.allocate_preserves (toBA state) (min upper UInt64.size)
    intent.origin (intent.ordinal, intent.evidence) mkKey origin
    ⟨(bound.ordinal, bound.evidence), bound.key⟩ (by simp [recorded])
  dsimp only [ensure]
  cases BoundedAllocator.allocate (toBA state) (min upper UInt64.size)
    intent.origin (intent.ordinal, intent.evidence) mkKey |>.1 <;> simp_all

/-- Registration preserves key uniqueness and the frontier for fresh allocation. -/
public theorem ensure_preserves_valid (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (valid : state.Valid) :
    (state.ensure upper intent).2.Valid := by
  have v := BoundedAllocator.allocate_preserves_validRel (sameKey := (· = ·))
    (fun {a b : Key} h => congrArg (fun k : Key => k.request.toNat) h)
    (min upper UInt64.size) intent.origin (intent.ordinal, intent.evidence) (mkReceipt := mkKey)
    (fun _ _ => UInt64.toNat_ofNatLT) ((valid_iff_ba state).mp valid)
  dsimp only [ensure]
  cases BoundedAllocator.allocate (toBA state) (min upper UInt64.size)
    intent.origin (intent.ordinal, intent.evidence) mkKey |>.1
  · rw [valid_iff_ba, toBA_ofBA]; exact v
  all_goals exact valid

/-- After granting the last id in range, an unbound origin is refused and replay succeeds. -/
public theorem last_id_then_exhausted (state : State Attempt Name Selection Evidence) (upper : Nat)
    (first second : Intent Attempt Name Selection Evidence) (last : state.next.succ = min upper UInt64.size)
    (firstUnseen : state.bindings first.origin = none) (secondUnseen : state.bindings second.origin = none)
    (distinct : second.origin ≠ first.origin) :
    let step := state.ensure upper first
    ∃ key, step.1 = .registered key ∧ key.request.toNat = state.next ∧
      step.2.ensure upper second = (.exhausted, step.2) ∧
      step.2.ensure upper first = (.registered key, step.2) := by
  have room : state.next < upper ∧ state.next < UInt64.size := Nat.lt_min.mp (last ▸ Nat.lt_succ_self _)
  have full : ¬ (state.next.succ < upper ∧ state.next.succ < UInt64.size) :=
    fun spare => Nat.lt_irrefl _ (last.symm ▸ Nat.lt_min.mpr spare)
  dsimp only; rw [ensure_fresh state upper first firstUnseen room]
  exact ⟨_, rfl, UInt64.toNat_ofNatLT,
    ensure_exhausted _ upper second (by simpa [Function.update_of_ne distinct] using secondUnseen) full,
    ensure_replay _ upper first _ (Function.update_self ..)⟩

end State

/-- Two selected outputs of one report and a differently segmented name in
the same attempt get distinct keys. Changing the canonical ordinal conflicts.
The exact earlier receipt survives all subsequent registrations. -/
public theorem distinct_jobs_and_selections :
    let initial : State Unit (List String) String String := .empty 0
    let output : Intent Unit (List String) String String := ⟨⟨(), ["ci", "job"], "out"⟩, 0, "report A"⟩
    let headers : Intent Unit (List String) String String := ⟨⟨(), ["ci", "job"], "dev"⟩, 0, "report A"⟩
    let other : Intent Unit (List String) String String := ⟨⟨(), ["ci.job"], "out"⟩, 1, "report B"⟩
    let first := initial.ensure 3 output
    let second := first.2.ensure 3 headers
    let third := second.2.ensure 3 other
    first.1 = .registered ⟨0, 0⟩ ∧ second.1 = .registered ⟨1, 0⟩ ∧
      third.1 = .registered ⟨2, 0⟩ ∧ (third.2.ensure 3 { output with ordinal := 2 }).1 = .conflict ∧
      (third.2.ensure 3 output).1 = .registered ⟨0, 0⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Hydra.Realization.Registration
