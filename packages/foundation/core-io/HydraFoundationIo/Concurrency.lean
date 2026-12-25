module

public import Std.Sync.Mutex

/-! Bounded-concurrency parallel traversal preserving input order with optional
cooperative cancellation via `IO.Promise Unit`. JSON-free. -/

namespace Hydra.Concurrency

/-- Run `f` across `xs` with at most `maxConcurrent` worker tasks (floored at 1
when `xs` is non-empty), returning results in the original input order.

When `stop?` resolves or the calling task is canceled before all elements are
claimed, no further elements are started, running workers are joined cleanly,
and only already-completed results are returned in input order (so callers that
need exact index attribution under cancellation should include it in `β`). -/
public def mapBounded {α β : Type} (maxConcurrent : Nat) (xs : Array α)
    (f : α → BaseIO β) (stop? : Option (IO.Promise Unit) := none) : BaseIO (Array β) := do
  if xs.isEmpty then return #[]
  let workerCount := min (max 1 maxConcurrent) xs.size
  let next ← Std.Mutex.new 0
  let internalStop ← IO.Promise.new
  let workers ← (List.range workerCount).mapM fun _ =>
    BaseIO.asTask (prio := .dedicated) do
      let mut localResults : Array (Nat × β) := #[]
      repeat
        if ← internalStop.isResolved then break
        if let some stop := stop? then
          if ← stop.isResolved then break
        let index ← next.atomically (modifyGet fun i => (i, i + 1))
        let some item := xs[index]? | break
        let value ← f item
        localResults := localResults.push (index, value)
      return localResults
  let mut combined : Array (Nat × β) := #[]
  for worker in workers do
    while !(← IO.hasFinished worker) do
      if ← IO.checkCanceled then
        internalStop.resolve ()
        if let some stop := stop? then stop.resolve ()
        break
      IO.sleep 10
    combined := combined ++ (← IO.wait worker)
  return (combined.qsort (fun a b => a.1 < b.1)).map Prod.snd

end Hydra.Concurrency