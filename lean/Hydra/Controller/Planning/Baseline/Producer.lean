module

public import Hydra.Controller.Planning.Baseline
import Std.Sync.Mutex

/-! One writer measures one operator-selected population independently
of requests. Reading the latest completed sample cannot trigger a new
measurement. The consumer checks identity, time and replay at use. -/

namespace Hydra.Controller.Planning.Baseline

/-- Private latest-value cell with a single writer. A sample action waits
for and checks a whole interval before returning one pair. -/
public structure Producer where
  private mk ::
  private sample : IO Pair
  private cell : Std.Mutex (Option Pair)

/-- No evidence is available before the first completed observation. -/
public def Producer.new (sample : IO Pair) : IO Producer := do
  return ⟨sample, ← Std.Mutex.new none⟩

/-- Read one complete result without waiting for a collection interval.
A previous pair can remain visible while a new collection is in flight. -/
public def Producer.latest (source : Producer) : IO (Option Pair) :=
  source.cell.atomically get

/-- Called by the sole writer. Keep collection outside the critical
section. An observation failure clears the previous result. -/
public def Producer.refresh (source : Producer) : IO Bool := do
  let observed ← source.sample.toBaseIO
  let pair := if ← IO.checkCanceled then none else observed.toOption
  source.cell.atomically (set pair)
  return pair.isSome

/-- Wait between readings or retries. Check for listener shutdown during
long intervals. This cannot interrupt a blocked external manager call. -/
public def Producer.pause (ms : UInt32) : IO Unit := do
  let mut left := ms
  while left > 0 do
    if ← IO.checkCanceled then throw (IO.userError "population sampling canceled")
    let step := min left 100
    IO.sleep step
    left := left - step

/-- Collect on one dedicated task. Successive successful intervals are
paced by the sampler itself. Failure waits before reattaching. The listener
receives only the read operation. Shutdown joins the writer and therefore
requires bounded external reads. -/
public def Producer.withLatest (sample : IO Pair) (retryMs : UInt32)
    (serve : IO (Option Pair) → IO Unit) : IO Unit := do
  if retryMs == 0 then throw (IO.userError "expected a positive retry interval")
  let source ← Producer.new sample
  let writer ← IO.asTask (prio := .dedicated) do
    repeat
      if ← IO.checkCanceled then return
      unless ← source.refresh do Producer.pause retryMs
  try serve source.latest
  finally
    IO.cancel writer
    discard <| IO.wait writer
    source.cell.atomically (set (none : Option Pair))

end Hydra.Controller.Planning.Baseline
