module

public import HydraJobsetApi.Service
import Std.Time.DateTime.Timestamp

namespace Hydra.Web.Jobsets
open Hydra.Jobset

/-- Two successive clock reads at a local observation boundary. Only
the wall reading is meaningful outside this process. -/
public structure Stamp where
  /-- Unix epoch milliseconds, absent if the wall clock could not be read. -/
  wall : Option Int
  /-- Monotonic milliseconds in the local service. -/
  tick : Nat

/-- A failed timestamp read must not change the result of the operation. -/
public def Stamp.now : BaseIO Stamp := do
  let wall ← Std.Time.Timestamp.now.toBaseIO
  return ⟨wall.toOption.map (fun t => t.toMillisecondsSinceUnixEpoch.val), ← IO.monoMsNow⟩

/-- Expose only an available wall reading. -/
public def Stamp.start (s : Stamp) : Option Timing :=
  s.wall.map Timing.started

/-- Close a sample only when both wall observations are available. A
regressing monotonic clock makes the duration unknown. -/
public def Stamp.finish (s e : Stamp) : Option Timing :=
  match s.wall, e.wall with
  | some a, some b =>
    some (.finished a b (if s.tick ≤ e.tick then some (e.tick - s.tick) else none))
  | _, _ => s.start

end Hydra.Web.Jobsets
