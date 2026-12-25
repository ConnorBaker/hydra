module

public import HydraRegistryRealizationApi.RealizationRegistration
public import HydraSemantics.WithReceipts

/-!
# Batched realization registration equivalence

Pure specification of `register_intents_batch` backed by `BoundedAllocator.State`
and `BoundedAllocator.allocate`: locking the allocator once and processing intents
sequentially in positional order produces the exact same output array and final
allocator state as invoking `ensure` on each intent in order, including intra-batch
duplicates, conflicts, and range exhaustion.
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

/-- Register one intent in the pure model via `BoundedAllocator.allocate`. -/
@[expose] public def ensureOne {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (origin : Origin) (payload : Payload) :
    Result × AllocState Origin Payload :=
  let (out, next) := BoundedAllocator.allocate st (min bound UInt64.size) origin payload
    (fun n h => ⟨UInt64.ofNatLT n (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)), 0⟩)
  (match out with
   | .fresh key | .replay key => .registered key
   | .conflict => .conflict
   | .exhausted => .exhausted,
   next)

/-- Register a list of intents in positional order under one allocator lock. -/
@[expose] public def ensureBatch {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (items : List (Origin × Payload)) :
    List Result × AllocState Origin Payload :=
  match items with
  | [] => ([], st)
  | (o, p) :: rest =>
    let (res, mid) := ensureOne st bound o p
    let (results, final) := ensureBatch mid bound rest
    (res :: results, final)

/-- Executing two consecutive batches equals executing their concatenation in one lock. -/
public theorem ensureBatch_append {Origin Payload : Type*} [DecidableEq Origin] [DecidableEq Payload]
    (st : AllocState Origin Payload) (bound : Nat) (xs ys : List (Origin × Payload)) :
    ensureBatch st bound (xs ++ ys) =
      let (r1, mid) := ensureBatch st bound xs
      let (r2, final) := ensureBatch mid bound ys
      (r1 ++ r2, final) := by
  induction xs generalizing st with
  | nil => simp [ensureBatch]
  | cons x xs ih =>
    cases x
    simp [ensureBatch, ih]

end Hydra.Realization.Registration.Batch
