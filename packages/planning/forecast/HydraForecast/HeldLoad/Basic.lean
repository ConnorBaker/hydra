module

public import HydraForecast.PhaseTelemetry.Metric
public import HydraMetering.PhaseSampler

/-! Population identity, time bounds and measurement units shared by
baseline providers and held-load forecasts. -/

namespace Hydra.Scheduler.HeldLoad

open Hydra.Usage
open PhaseTelemetry (Metric Measurement)

/-- One physical meter on a worker-local elapsed clock. -/
public structure Meter where
  /-- Worker owning the budget. -/
  worker : String
  /-- Provider, measured population and memory basis. -/
  scope : PhaseProfile.Scope
  /-- Identity of this meter's uninterrupted accounting lifetime. -/
  incarnation : String
  /-- Distinguish hosts and clock epochs even when their counters agree. -/
  clockId : String
  deriving DecidableEq

/-- Supply a binding only for a meter covering all other load charged to
the worker budget, including unsettled work, excluding every proposed
charge. Worker populations must be disjoint. Nested groups or aliases
across providers require a deployment check. Omit uncertain bindings. -/
public structure Binding where
  /-- Independently expected source for this decision. -/
  expected : Meter
  /-- Local elapsed reading corresponding to the plan's UTC cut.
  The caller warrants this map and common elapsed rate through the grid. -/
  cutUsec : Nat
  /-- Inclusive maximum age of the first reading at the cut. -/
  maxAgeUsec : Nat
  /-- Predict the measured value this far beyond the last reading. -/
  persistUsec : Nat

/-- A budget has no caller-supplied held values. -/
public structure Budget where
  /-- Destination worker. -/
  worker : String
  /-- Quantity measured against the limit. -/
  metric : Metric
  /-- Advisory limit in this metric's units. -/
  limit : Nat
  /-- Common measurement basis of the limit, baseline and charges. -/
  measurement : Measurement

end Hydra.Scheduler.HeldLoad
