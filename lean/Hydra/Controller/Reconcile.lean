module

public import Hydra.Completion.Discovery
public import Hydra.Controller.Recoverable
import Init.Data.Array.QSort
import Std.Data.HashSet.Basic
import Std.Sync.Mutex

/-! Reconcile one inventory of generations with durable dispatches. -/

namespace Hydra.Controller.Reconcile

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- A failure before any generation is dispatched in this sweep. -/
public inductive SweepError where
  /-- A sweep requires a positive worker limit. -/
  | invalidConcurrency
  /-- The discovery call failed before any generation was attempted. -/
  | discoveryFailed (cause : IO.Error)

private def uniqueKeys (keys : Array Key) : Array Key :=
  letI : Hashable Key := ⟨fun key => hash (key.request, key.generation)⟩
  Id.run do
    let mut seen : Std.HashSet Key := ∅
    let mut unique := #[]
    for key in keys do
      let (present, nextSeen) := seen.containsThenInsert key
      seen := nextSeen
      unless present do
        unique := unique.push key
    return unique

/-- Read a supplied inventory once and look up each listed generation through the
execution capability. The inventory can describe a particular eligibility
scope, such as current assignments holding capacity. Results follow the order
of the first occurrence of each key. An empty inventory succeeds, and a zero
concurrency limit is rejected before the read. Individual results include
lookup and worker failures.

The limit bounds concurrent attempts within this call, which waits for all its
attempts to finish. Assignment authority, capacity settlement, and replay
safety at an external destination still apply to each attempt. -/
public def runWith {OperationId Claimant Descriptor Evidence : Type}
    (observe : IO (Array Key)) (execution : Execution OperationId Claimant Descriptor)
    (maxConcurrent : Nat)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Except SweepError (Array (Key ×
      Recoverable.Result (Dispatch OperationId Claimant Descriptor) Evidence))) := do
  if maxConcurrent == 0 then
    return .error .invalidConcurrency
  let keys ← match ← observe.toBaseIO with
    | .error cause => return .error (.discoveryFailed cause)
    | .ok keys => pure (uniqueKeys keys)

  let next ← Std.Mutex.new 0
  let workers ← (List.range (min maxConcurrent keys.size)).mapM fun _ =>
    BaseIO.asTask (prio := .dedicated) do
      let mut results := #[]
      repeat
        let index ← next.atomically (modifyGet fun index => (index, index + 1))
        let some key := keys[index]? | break
        let result ← Recoverable.runWith execution key work accept
        results := results.push (index, key, result)
      return results

  let results ← workers.foldlM (fun results worker => return results ++ (← IO.wait worker)) #[]
  return .ok ((results.qsort (fun left right => left.1 < right.1)).map Prod.snd)

/-- Sweep the ordinary recoverable completion store using its discovery handle. -/
public def run {OperationId Claimant Descriptor Evidence : Type}
    (discovery : DispatchDiscovery) (store : RecoverableStore OperationId Claimant Descriptor)
    (maxConcurrent : Nat)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Evidence))
    (accept : Key → Dispatch OperationId Claimant Descriptor → Evidence → IO Bool) :
    BaseIO (Except SweepError (Array (Key ×
      Recoverable.Result (Dispatch OperationId Claimant Descriptor) Evidence))) :=
  runWith discovery.observe store.execution maxConcurrent work accept

end Hydra.Controller.Reconcile
