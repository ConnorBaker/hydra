module

public import HydraMetering.PhaseProfile
public import Lean.Data.Json

/-! Units and rounding shared by interval observers and forecast grids. -/

namespace Hydra.Scheduler.PhaseTelemetry

open Lean
open Hydra.Usage.PhaseProfile

/-- Keep consumed CPU distinct from observed runnable demand. -/
public inductive Metric where
  | cpuMilli
  | runnableMilli
  | memoryBytes
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, FromJson, ToJson

/-- A measurement basis shared by independently identified providers. -/
public structure Measurement where
  /-- The population over which the requested series is measured. -/
  domain : Domain
  /-- The memory basis for a byte series. Other series need only the domain. -/
  memoryBasis : Option MemoryBasis
  deriving FromJson, ToJson

/-- Round interval CPU averages up to milli-threads and keep sampled gauges in their original units. -/
public def pointValue (point : Point) : Metric → Option Nat
  | .cpuMilli => do
    guard (point.runningUsec != 0)
    let cpuUsec ← point.cpuUsec
    return (cpuUsec * 1000 + point.runningUsec - 1) / point.runningUsec
  | .runnableMilli => point.runnableMilli
  | .memoryBytes => point.memoryBytes

end Hydra.Scheduler.PhaseTelemetry
