module

public import HydraRegistryRealizationApi.RealizationRegistration

/-!
# Batched realization registration equivalence

Pure specification of `register_intents_batch`: locking the allocator once
and processing intents sequentially in positional order produces the exact same
output array and final allocator state as invoking `ensure` on each intent in
order, including intra-batch duplicates, conflicts, and range exhaustion.
-/

namespace Hydra.Realization.Registration.Batch

/-- Pure allocator and binding state for realization intent registration. -/
public structure AllocState (Origin Payload : Type) where
  bindings : Origin → Option (Payload × UInt64)
  nextRequest : Option UInt64
  lastRequest : UInt64

/-- Register one intent in the pure model. -/
@[expose] public def ensureOne {Origin Payload : Type} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (origin : Origin) (payload : Payload) :
    Result × AllocState Origin Payload :=
  match st.bindings origin with
  | some (existing, reqId) =>
    if existing = payload then (.registered ⟨reqId, 0⟩, st)
    else (.conflict, st)
  | none =>
    match st.nextRequest with
    | none => (.exhausted, st)
    | some assigned =>
      let next := if assigned < st.lastRequest then some (UInt64.ofNat (assigned.toNat + 1)) else none
      let bindings' := fun o => if o = origin then some (payload, assigned) else st.bindings o
      (.registered ⟨assigned, 0⟩, { st with bindings := bindings', nextRequest := next })

/-- Register a list of intents in positional order under one allocator lock. -/
@[expose] public def ensureBatch {Origin Payload : Type} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (items : List (Origin × Payload)) :
    List Result × AllocState Origin Payload :=
  match items with
  | [] => ([], st)
  | (o, p) :: rest =>
    let (res, mid) := ensureOne st o p
    let (results, final) := ensureBatch mid rest
    (res :: results, final)

/-- Executing two consecutive batches equals executing their concatenation in one lock. -/
public theorem ensureBatch_append {Origin Payload : Type} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (xs ys : List (Origin × Payload)) :
    ensureBatch st (xs ++ ys) =
      let (r1, mid) := ensureBatch st xs
      let (r2, final) := ensureBatch mid ys
      (r1 ++ r2, final) := by
  induction xs generalizing st with
  | nil => simp [ensureBatch]
  | cons x xs ih =>
    cases x
    simp [ensureBatch, ih]

/-- `ensureBatch` returns exactly one result per input intent. -/
public theorem ensureBatch_length {Origin Payload : Type} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (items : List (Origin × Payload)) :
    (ensureBatch st items).1.length = items.length := by
  induction items generalizing st with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp [ensureBatch, ih]

end Hydra.Realization.Registration.Batch
