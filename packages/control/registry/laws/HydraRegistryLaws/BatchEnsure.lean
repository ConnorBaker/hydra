module

public import HydraRegistryLaws.Execution.RealizationRegistration

/-!
# Batched realization registration equivalence

Thin compatibility aliases over `Hydra.Realization.Registration.State.{ensure,ensureBatch,ensureBatch_append}`,
preserving the Blueprint `"batched-sql-equivalence"` claim attachment.
-/

namespace Hydra.Realization.Registration.Batch

open Hydra.Semantics.WithReceipts

/-- Pure allocator and binding state for realization intent registration,
expressed directly over `BoundedAllocator.State`. -/
public abbrev AllocState (Origin Payload : Type*) :=
  BoundedAllocator.State Origin Payload Hydra.Completion.Key

/-- Upper bound corresponding to an inclusive `lastRequest` cursor. -/
@[expose] public def rangeBound (lastRequest : UInt64) : Nat :=
  lastRequest.toNat + 1

/-- Construct an `AllocState` from the legacy `(bindings, nextRequest, lastRequest)` view. -/
@[expose] public def AllocState.ofLegacy {Origin Payload : Type*}
    (bindings : Origin → Option (Payload × UInt64))
    (nextRequest : Option UInt64) (lastRequest : UInt64) : AllocState Origin Payload :=
  ⟨nextRequest.elim (rangeBound lastRequest) UInt64.toNat,
   fun o => (bindings o).map fun (payload, reqId) => ⟨payload, ⟨reqId, 0⟩⟩⟩

@[expose] public def toRegState {Origin Payload : Type*} (st : AllocState Origin Payload) :
    Hydra.Realization.Registration.State Origin Unit Unit Payload :=
  ⟨st.next, fun o => (st.records o.attempt).map fun r => ⟨0, r.request, r.receipt⟩⟩

@[expose] public def ofRegState {Origin Payload : Type*}
    (st : Hydra.Realization.Registration.State Origin Unit Unit Payload) :
    AllocState Origin Payload :=
  ⟨st.next, fun o => (st.bindings ⟨o, (), ()⟩).map fun b => ⟨b.evidence, b.key⟩⟩

/-- Register one intent in the pure model via `Registration.State.ensure`. -/
@[expose] public def ensureOne {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (origin : Origin) (payload : Payload) :
    Result × AllocState Origin Payload :=
  let (res, next) := (toRegState st).ensure bound ⟨⟨origin, (), ()⟩, 0, payload⟩
  (res, ofRegState next)

/-- Register a list of intents in positional order under one allocator lock. -/
@[expose] public def ensureBatch {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (items : List (Origin × Payload)) :
    List Result × AllocState Origin Payload :=
  let (results, final) := (toRegState st).ensureBatch bound
    (items.map fun (o, p) => ⟨⟨o, (), ()⟩, 0, p⟩)
  (results, ofRegState final)

private theorem ensure_preserves_ord0 {Origin Payload : Type*}
    [DecidableEq Origin] [DecidableEq Payload]
    (st : Hydra.Realization.Registration.State Origin Unit Unit Payload) (bound : Nat)
    (origin : Origin) (payload : Payload)
    (hord : ∀ o b, st.bindings o = some b → b.ordinal = 0) :
    ∀ o b, (st.ensure bound ⟨⟨origin, (), ()⟩, 0, payload⟩).2.bindings o = some b → b.ordinal = 0 := by
  intro o b hb
  cases hrec : st.bindings ⟨origin, (), ()⟩ with
  | some existing =>
    by_cases heq : existing.ordinal = 0 ∧ existing.evidence = payload
    · have hst := Hydra.Realization.Registration.State.ensure_replay st bound
        ⟨⟨origin, (), ()⟩, 0, payload⟩ existing.key (by
          rw [hrec]; congr 1; cases existing; simp_all)
      rw [hst] at hb; exact hord o b hb
    · have hst := Hydra.Realization.Registration.State.ensure_conflict st bound
        ⟨⟨origin, (), ()⟩, 0, payload⟩ existing hrec heq
      rw [hst] at hb; exact hord o b hb
  | none =>
    by_cases room : st.next < bound ∧ st.next < UInt64.size
    · have hst := Hydra.Realization.Registration.State.ensure_fresh st bound
        ⟨⟨origin, (), ()⟩, 0, payload⟩ hrec room
      rw [hst] at hb
      dsimp only at hb
      by_cases heq : o = ⟨origin, (), ()⟩
      · subst heq; simp [Function.update] at hb; rw [← hb]
      · simp [Function.update, heq] at hb; exact hord o b hb
    · have hst := Hydra.Realization.Registration.State.ensure_exhausted st bound
        ⟨⟨origin, (), ()⟩, 0, payload⟩ hrec room
      rw [hst] at hb; exact hord o b hb

private theorem ensureBatch_preserves_ord0 {Origin Payload : Type*}
    [DecidableEq Origin] [DecidableEq Payload]
    (st : Hydra.Realization.Registration.State Origin Unit Unit Payload) (bound : Nat)
    (items : List (Origin × Payload))
    (hord : ∀ o b, st.bindings o = some b → b.ordinal = 0) :
    ∀ o b, (st.ensureBatch bound (items.map fun (o, p) => ⟨⟨o, (), ()⟩, 0, p⟩)).2.bindings o = some b →
      b.ordinal = 0 := by
  induction items generalizing st with
  | nil => simpa [Hydra.Realization.Registration.State.ensureBatch] using hord
  | cons x xs ih =>
    rcases x with ⟨o, p⟩
    simp only [List.map_cons, Hydra.Realization.Registration.State.ensureBatch]
    exact ih _ (ensure_preserves_ord0 st bound o p hord)

private theorem toReg_ofReg_of_ord0 {Origin Payload : Type*}
    (st : Hydra.Realization.Registration.State Origin Unit Unit Payload)
    (hord : ∀ o b, st.bindings o = some b → b.ordinal = 0) :
    toRegState (ofRegState st) = st := by
  refine congrArg (Hydra.Realization.Registration.State.mk st.next) (funext fun o => ?_)
  rcases o with ⟨a, ⟨⟩, ⟨⟩⟩
  cases h : st.bindings ⟨a, (), ()⟩ with
  | none => simp [ofRegState, h]
  | some b =>
    have hb0 : b.ordinal = 0 := hord ⟨a, (), ()⟩ b h
    cases b with
    | mk ord ev k =>
      dsimp only at hb0
      subst hb0
      simp [ofRegState, h]

/-- Executing two consecutive batches equals executing their concatenation in one lock. -/
public theorem ensureBatch_append {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (xs ys : List (Origin × Payload)) :
    ensureBatch st bound (xs ++ ys) =
      let (r1, mid) := ensureBatch st bound xs
      let (r2, final) := ensureBatch mid bound ys
      (r1 ++ r2, final) := by
  have hord0 : ∀ o b, (toRegState st).bindings o = some b → b.ordinal = 0 := by
    intro o b hb
    rcases o with ⟨a, ⟨⟩, ⟨⟩⟩
    cases h : st.records a with
    | none => simp [toRegState, h] at hb
    | some r => simp [toRegState, h] at hb; rw [← hb]
  have hmid := toReg_ofReg_of_ord0 _ (ensureBatch_preserves_ord0 (toRegState st) bound xs hord0)
  simp only [ensureBatch, List.map_append]
  rw [Hydra.Realization.Registration.State.ensureBatch_append]
  dsimp only
  rw [hmid]

end Hydra.Realization.Registration.Batch
