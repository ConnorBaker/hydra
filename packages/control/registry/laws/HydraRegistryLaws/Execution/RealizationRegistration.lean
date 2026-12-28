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

@[inline] private def cursor (s : State Attempt Name Selection Evidence) :
    BoundedAllocator.State (Origin Attempt Name Selection) (Binding Evidence) := ⟨s.bindings, s.next⟩

/-- Allocated requests are below the cursor and each completion key identifies
one logical origin within this registry's scope. -/
public def Valid (state : State Attempt Name Selection Evidence) : Prop :=
  BoundedAllocator.Valid (fun b => b.key.request.toNat) state.cursor (fun a b => a.key = b.key)

/-- An empty range has no prior allocations or key aliases. -/
public theorem valid_empty (first : Nat) : (empty first : State Attempt Name Selection Evidence).Valid :=
  BoundedAllocator.valid_empty _ _ first

@[inline] private def submission (b : Binding Evidence) := (b.ordinal, b.evidence)

private def freshBinding (intent : Intent Attempt Name Selection Evidence) {upper : Nat}
    (n : Nat) (h : n < min upper UInt64.size) :
    {b : Binding Evidence // submission b = (intent.ordinal, intent.evidence)} :=
  ⟨⟨intent.ordinal, intent.evidence, UInt64.ofNatLT n (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)), 0⟩, rfl⟩

variable [DecidableEq (Origin Attempt Name Selection)] [DecidableEq Evidence]

/-- Replay the immutable binding or allocate a fresh request at generation zero. -/
public def ensure (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) : Result × State Attempt Name Selection Evidence :=
  let (out, next) := BoundedAllocator.allocate state.cursor (min upper UInt64.size)
    intent.origin submission (intent.ordinal, intent.evidence) (freshBinding intent)
  let result := match out with
    | .fresh b | .replay b => Result.registered b.key
    | .conflict => .conflict
    | .rejected => .exhausted
  (result, ⟨next.next, next.history⟩)

/-- Register a list of intents sequentially in positional order under one lock. -/
@[expose] public def ensureBatch (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intents : List (Intent Attempt Name Selection Evidence)) :
    List Result × State Attempt Name Selection Evidence :=
  match intents with
  | [] => ([], state)
  | intent :: rest =>
    let (res, mid) := state.ensure upper intent
    let (results, final) := mid.ensureBatch upper rest
    (res :: results, final)

/-- An exact replay recovers the original key with no state change, even after exhaustion. -/
public theorem ensure_replay (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (key : Key)
    (recorded : state.bindings intent.origin = some ⟨intent.ordinal, intent.evidence, key⟩) :
    state.ensure upper intent = (.registered key, state) := by
  rw [ensure, BoundedAllocator.allocate_replay (fresh := freshBinding intent) recorded rfl]
  rfl

/-- Changing the accepted ordinal or evidence for a bound origin conflicts and preserves the binding. -/
public theorem ensure_conflict (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (bound : Binding Evidence)
    (recorded : state.bindings intent.origin = some bound)
    (different : ¬ (bound.ordinal = intent.ordinal ∧ bound.evidence = intent.evidence)) :
    state.ensure upper intent = (.conflict, state) := by
  rw [ensure, BoundedAllocator.allocate_conflict (fresh := freshBinding intent) recorded
    (fun eq => different (Prod.mk.inj eq))]
  rfl

/-- New registrations install their first binding and advance the cursor. -/
public theorem ensure_fresh (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (unseen : state.bindings intent.origin = none)
    (room : state.next < upper ∧ state.next < UInt64.size) :
    let key : Key := ⟨UInt64.ofNatLT state.next room.2, 0⟩
    state.ensure upper intent = (.registered key, ⟨state.next.succ,
      Function.update state.bindings intent.origin (some ⟨intent.ordinal, intent.evidence, key⟩)⟩) := by
  rw [ensure, BoundedAllocator.allocate_fresh unseen (Nat.lt_min.mpr room)]
  rfl

/-- Fresh requests are refused once the configured or key-type limit is reached. -/
public theorem ensure_exhausted (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (unseen : state.bindings intent.origin = none)
    (full : ¬ (state.next < upper ∧ state.next < UInt64.size)) :
    state.ensure upper intent = (.exhausted, state) := by
  rw [ensure, BoundedAllocator.allocate_exhausted unseen (mt Nat.lt_min.mp full)]
  rfl

/-- The first binding remains available through further registrations. -/
public theorem binding_preserved (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (origin : Origin Attempt Name Selection)
    (bound : Binding Evidence) (recorded : state.bindings origin = some bound) :
    (state.ensure upper intent).2.bindings origin = some bound := by
  unfold ensure
  exact BoundedAllocator.allocate_preserves recorded

/-- Registration preserves key uniqueness and the frontier for fresh allocation. -/
public theorem ensure_preserves_valid (state : State Attempt Name Selection Evidence) (upper : Nat)
    (intent : Intent Attempt Name Selection Evidence) (valid : state.Valid) :
    (state.ensure upper intent).2.Valid := by
  unfold ensure
  exact BoundedAllocator.allocate_preserves_valid
    (fun h => congrArg (fun k : Key => k.request.toNat) h)
    (fun _ _ => UInt64.toNat_ofNatLT) valid

end State

end Hydra.Realization.Registration
