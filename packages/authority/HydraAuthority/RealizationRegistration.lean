module

public import HydraCompletionApi.Completion

/-! A recoverable registration binds a realization intent to a completion
generation. The report address and attributed payload remain evidence for the
binding. Current demand, placement, and assignment are separate decisions. -/

namespace Hydra.Realization.Registration

open Hydra.Completion (Key)

/-- The logical identity of one selection from an accepted evaluator report. -/
public structure Origin (Attempt Name Selection : Type*) where
  /-- The identity of the producer attempt with its immutable input binding. -/
  attempt : Attempt
  /-- The accepted job name, preserving its segmentation when it has segments. -/
  name : Name
  /-- The request under the caller's chosen identity policy. -/
  selection : Selection
  deriving DecidableEq, Repr

/-- An accepted selection together with the immutable evidence that justifies it. -/
public structure Intent (Attempt Name Selection Evidence : Type*) where
  /-- The logical identity protected by registration. -/
  origin : Origin Attempt Name Selection
  /-- The canonical ordinal of the accepted report for this name. -/
  ordinal : Nat
  /-- The exact attributed source and report or their immutable reference. -/
  evidence : Evidence
  deriving DecidableEq, Repr

/-- Immutable evidence and its associated completion generation. -/
public structure Binding (Evidence : Type*) where
  /-- The accepted report position recorded by the first registration. -/
  ordinal : Nat
  /-- The exact evidence recorded by the first registration. -/
  evidence : Evidence
  /-- The completion generation allocated to this logical intent. -/
  key : Key

/-- The semantic reply to an atomic registration. -/
public inductive Result where
  /-- The committed binding, including when recovering a prior reply. -/
  | registered (key : Key)
  /-- The origin already has a different ordinal or immutable evidence. -/
  | conflict
  /-- No new request identifier remains in the configured allocation range. -/
  | exhausted
  deriving DecidableEq, BEq, Repr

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

variable [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]

/-- Replay the immutable binding or allocate a fresh request at generation zero.
The exclusive upper bound is fixed by the configured registration scope. -/
public def ensure (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) :
    Result × State Attempt Name Selection Evidence :=
  match state.bindings intent.origin with
  | some bound =>
    if bound.ordinal = intent.ordinal ∧ bound.evidence = intent.evidence then
      (.registered bound.key, state)
    else
      (.conflict, state)
  | none =>
    if room : state.next < upper ∧ state.next < UInt64.size then
      let key : Key := ⟨UInt64.ofNatLT state.next room.2, 0⟩
      let bound : Binding Evidence := ⟨intent.ordinal, intent.evidence, key⟩
      (.registered key, ⟨state.next.succ, Function.update state.bindings intent.origin (some bound)⟩)
    else
      (.exhausted, state)

/-- An exact replay recovers the original key with no state change, even after
the allocator has exhausted its range. -/
public theorem ensure_replay (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (key : Key)
    (recorded : state.bindings intent.origin = some ⟨intent.ordinal, intent.evidence, key⟩) :
    state.ensure upper intent = (.registered key, state) := by
  simp [ensure, recorded]

/-- Changing the accepted ordinal or evidence for a bound origin conflicts
and preserves the original binding. -/
public theorem ensure_conflict (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (bound : Binding Evidence)
    (recorded : state.bindings intent.origin = some bound)
    (different : ¬ (bound.ordinal = intent.ordinal ∧ bound.evidence = intent.evidence)) :
    state.ensure upper intent = (.conflict, state) := by
  simp [ensure, recorded, different]

/-- New registrations install exactly their first binding and advance the
cursor in the unbounded integer representation. -/
public theorem ensure_fresh (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence)
    (unseen : state.bindings intent.origin = none)
    (room : state.next < upper ∧ state.next < UInt64.size) :
    let key : Key := ⟨UInt64.ofNatLT state.next room.2, 0⟩
    state.ensure upper intent = (.registered key, ⟨state.next.succ,
      Function.update state.bindings intent.origin (some ⟨intent.ordinal, intent.evidence, key⟩)⟩) := by
  simp [ensure, unseen, room]

/-- Fresh requests are refused once the configured limit or the key type's
limit is reached. The state and previous bindings are preserved. -/
public theorem ensure_exhausted (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence)
    (unseen : state.bindings intent.origin = none)
    (full : ¬ (state.next < upper ∧ state.next < UInt64.size)) :
    state.ensure upper intent = (.exhausted, state) := by
  simp [ensure, unseen, full]

/-- The first binding remains available through further registrations. -/
public theorem binding_preserved (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (origin : Origin Attempt Name Selection)
    (bound : Binding Evidence) (recorded : state.bindings origin = some bound) :
    (state.ensure upper intent).2.bindings origin = some bound := by
  cases existing : state.bindings intent.origin with
  | none =>
    have different : origin ≠ intent.origin := by
      intro same
      subst origin
      rw [existing] at recorded
      contradiction
    simp only [ensure, existing]
    split
    · simpa only [Function.update_of_ne different] using recorded
    · exact recorded
  | some prior =>
    simp only [ensure, existing]
    split <;> exact recorded

omit [DecidableEq Evidence] in
private theorem valid_insert (state : State Attempt Name Selection Evidence)
    (intent : Intent Attempt Name Selection Evidence) (range : state.next < UInt64.size)
    (valid : state.Valid) :
    let key : Key := ⟨UInt64.ofNatLT state.next range, 0⟩
    (⟨state.next.succ,
      Function.update state.bindings intent.origin (some ⟨intent.ordinal, intent.evidence, key⟩)⟩ :
        State Attempt Name Selection Evidence).Valid := by
  intro key
  have allocated : key.request.toNat = state.next := UInt64.toNat_ofNatLT
  have differentKey {origin : Origin Attempt Name Selection} {bound : Binding Evidence}
      (recorded : state.bindings origin = some bound) : bound.key ≠ key := by
    intro same
    have previous := valid.1 origin bound recorded
    rw [same, allocated] at previous
    exact (Nat.lt_irrefl _ previous)
  refine ⟨?_, ?_⟩
  · intro origin bound recorded
    by_cases same : origin = intent.origin
    · subst origin
      simp only [Function.update_self, Option.some.injEq] at recorded
      rw [← recorded]
      exact allocated ▸ Nat.lt_succ_self state.next
    · simp only [Function.update_of_ne same] at recorded
      exact Nat.lt_succ_of_lt (valid.1 origin bound recorded)
  · intro left right first second leftRecorded rightRecorded keyEqual
    by_cases sameLeft : left = intent.origin <;> by_cases sameRight : right = intent.origin
    · exact sameLeft.trans sameRight.symm
    · subst left
      simp only [Function.update_self, Option.some.injEq] at leftRecorded
      simp only [Function.update_of_ne sameRight] at rightRecorded
      rw [← leftRecorded] at keyEqual
      exact (differentKey rightRecorded keyEqual.symm).elim
    · subst right
      simp only [Function.update_self, Option.some.injEq] at rightRecorded
      simp only [Function.update_of_ne sameLeft] at leftRecorded
      rw [← rightRecorded] at keyEqual
      exact (differentKey leftRecorded keyEqual).elim
    · simp only [Function.update_of_ne sameLeft] at leftRecorded
      simp only [Function.update_of_ne sameRight] at rightRecorded
      exact valid.2 left right first second leftRecorded rightRecorded keyEqual

/-- Registration preserves key uniqueness and the frontier for fresh allocation. -/
public theorem ensure_preserves_valid (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (valid : state.Valid) :
    (state.ensure upper intent).2.Valid := by
  cases existing : state.bindings intent.origin with
  | none =>
    by_cases room : state.next < upper ∧ state.next < UInt64.size
    · rw [ensure_fresh state upper intent existing room]
      exact valid_insert state intent room.2 valid
    · rw [ensure_exhausted state upper intent existing room]
      exact valid
  | some bound =>
    simp only [ensure, existing]
    split <;> exact valid

/-- After granting the last identifier in the fixed range, an unbound origin
is refused and replay of the final binding still returns its original key. -/
public theorem last_id_then_exhausted (state : State Attempt Name Selection Evidence) (upper : Nat)
    (first second : Intent Attempt Name Selection Evidence)
    (last : state.next.succ = min upper UInt64.size)
    (firstUnseen : state.bindings first.origin = none)
    (secondUnseen : state.bindings second.origin = none)
    (distinct : second.origin ≠ first.origin) :
    let step := state.ensure upper first
    ∃ key, step.1 = .registered key ∧ key.request.toNat = state.next ∧
      step.2.ensure upper second = (.exhausted, step.2) ∧
      step.2.ensure upper first = (.registered key, step.2) := by
  have room : state.next < upper ∧ state.next < UInt64.size :=
    Nat.lt_min.mp (last ▸ Nat.lt_succ_self state.next)
  have full : ¬ (state.next.succ < upper ∧ state.next.succ < UInt64.size) := by
    intro spare
    exact Nat.lt_irrefl _ (last.symm ▸ Nat.lt_min.mpr spare)
  dsimp only
  rw [ensure_fresh state upper first firstUnseen room]
  refine ⟨_, rfl, UInt64.toNat_ofNatLT, ?_, ?_⟩
  · apply ensure_exhausted
    · simpa only [Function.update_of_ne distinct] using secondUnseen
    · exact full
  · apply ensure_replay
    exact Function.update_self _ _ _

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
