module

public import Hydra.Scheduler.RecordingForecast

/-! Forecast other load from one whole-population meter per worker.
A placement adds only its own incremental load. Persisting an observed
interval average or gauge is advisory and gives no future capacity bound.
The authority supplies bindings independently of the measurements. -/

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

/-- A provider's consecutive readings. The provider owns continuity of
the counter and attribution of both readings to this population. -/
public structure Sample where
  /-- Actual source, independent of the authority's expectation. -/
  meter : Meter
  /-- Start of the observed interval. -/
  first : PhaseSampler.Reading
  /-- End of the interval and time of the sampled gauges. -/
  last : PhaseSampler.Reading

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

/-- Authority input for one comparison. The caller maintains snapshot
identity across deployments and checks the proposed start alignment. -/
public structure Plan where
  /-- Parent hard snapshot in the authority's namespace. -/
  snapshotId : String
  /-- Observation cut on the Unix clock, in milliseconds. -/
  cutMs : Nat
  /-- Start of the first slot in Unix milliseconds. -/
  originMs : Nat
  /-- Exclusive use deadline in Unix milliseconds. This restricts
  consumption separately from each meter's prediction horizon. -/
  validUntilMs : Nat
  /-- At most one complete population per worker. -/
  bindings : Array Binding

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

/-- A comparison on a finite elapsed grid. -/
public structure Config where
  /-- Name of the selected history. -/
  history : String
  /-- Authority input for these offers. -/
  plan : Plan
  /-- Width of each slot in microseconds. -/
  slotUsec : Nat
  /-- Number of slots. -/
  slots : Nat
  /-- Unique worker and metric pairs in grid order. -/
  budgets : Array Budget
  /-- All placements participating in this decision. -/
  offers : Array RecordingForecast.Offer

private def aliases (x y : Meter) : Bool :=
  x.clockId == y.clockId && x.scope.provider == y.scope.provider &&
    (x.scope.identity == y.scope.identity || x.incarnation == y.incarnation)

/-- A matched source and interval, before freshness and persistence checks. -/
public structure Observation where
  /-- Policy for this resource population. -/
  binding : Binding
  /-- Observed interval start on the local clock. -/
  firstUsec : Nat
  /-- Observed interval end on the local clock. -/
  lastUsec : Nat
  /-- Rounded-up CPU interval average or endpoint gauge. -/
  value : Nat

/-- Match exactly one binding and sample for the worker. Reuse the same
pair for every metric. Missing counters affect only their own metric. -/
public def observe (plan : Plan) (samples : Array Sample) (budget : Budget) : Option Observation := do
  let #[b] := plan.bindings.filter (·.expected.worker == budget.worker) | none
  let #[s] := samples.filter (·.meter.worker == budget.worker) | none
  let m := b.expected
  guard (s.meter == m && s.first.incarnation == m.incarnation)
  guard ([m.worker, m.scope.provider, m.scope.identity, m.incarnation, m.clockId].all
    fun field => !field.trimAscii.isEmpty)
  guard (!plan.bindings.any fun other =>
    other.expected.worker != budget.worker && aliases m other.expected)
  guard (m.scope.domain == budget.measurement.domain)
  if budget.metric == .memoryBytes then
    guard (m.scope.memoryBasis.isSome && m.scope.memoryBasis == budget.measurement.memoryBasis)
  let point ← PhaseSampler.interval s.first s.last
  let value ← PhaseTelemetry.pointValue point budget.metric
  return ⟨b, s.first.clockUsec, s.last.clockUsec, value⟩

private def predict (c : Config) (o : Observation) (i : Nat) : Option Nat :=
  if c.plan.cutMs ≤ c.plan.originMs ∧ 0 < c.slotUsec ∧
      o.lastUsec ≤ o.binding.cutUsec ∧
      o.binding.cutUsec ≤ o.firstUsec + o.binding.maxAgeUsec ∧
      o.binding.cutUsec + (c.plan.originMs - c.plan.cutMs) * 1000 +
        (i + 1) * c.slotUsec ≤ o.lastUsec + o.binding.persistUsec then
    some o.value
  else none

/-- Predict only complete slots within the horizon. A gap stays unknown. -/
public def held (c : Config) (samples : Array Sample) (budget : Budget) : Array (Option Nat) :=
  let observation := observe c.plan samples budget
  (Array.range c.slots).map fun i => observation.bind fun o => predict c o i

/-- A cell retains exactly the observed value, including zero, when the
reading is current at the cut and the entire slot fits the persistence
horizon. The cut-to-origin delay consumes part of that horizon. -/
public theorem cell_eq_some_iff (c : Config) (samples : Array Sample) (budget : Budget) (i v : Nat) :
    (held c samples budget)[i]? = some (some v) ↔
      i < c.slots ∧ ∃ o, observe c.plan samples budget = some o ∧
        c.plan.cutMs ≤ c.plan.originMs ∧ 0 < c.slotUsec ∧
        o.lastUsec ≤ o.binding.cutUsec ∧
        o.binding.cutUsec ≤ o.firstUsec + o.binding.maxAgeUsec ∧
        o.binding.cutUsec + (c.plan.originMs - c.plan.cutMs) * 1000 +
          (i + 1) * c.slotUsec ≤ o.lastUsec + o.binding.persistUsec ∧ o.value = v := by
  by_cases hi : i < c.slots
  · cases h : observe c.plan samples budget <;> simp [held, hi, h, predict, ite_eq_iff, and_assoc]
  · simp [held, hi]

/-- A supported slot implies the same prediction at every earlier slot. -/
public theorem held_prefix (c : Config) (samples : Array Sample) (budget : Budget) {i j v : Nat}
    (earlier : j ≤ i) (supported : (held c samples budget)[i]? = some (some v)) :
    (held c samples budget)[j]? = some (some v) := by
  rw [cell_eq_some_iff] at supported ⊢
  obtain ⟨hi, o, found, cut, width, past, age, horizon, value⟩ := supported
  exact ⟨Nat.lt_of_le_of_lt earlier hi, o, found, cut, width, past, age,
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ earlier)) _)
      horizon, value⟩

/-- A missing observation leaves every in-range slot unknown. -/
public theorem held_of_observe_none (c : Config) (samples : Array Sample) (budget : Budget)
    (missing : observe c.plan samples budget = none) {i : Nat} (hi : i < c.slots) :
    (held c samples budget)[i]? = some none := by
  simp [held, hi, missing]

/-- Derive every baseline from observations on the same elapsed grid.
Use project to validate the comparison and install the use restrictions. -/
public def grid (c : Config) (samples : Array Sample) : PhaseTelemetry.Grid :=
  let series := c.budgets.map fun b =>
    (⟨b.worker, b.metric, b.limit, held c samples b, some b.measurement⟩ : PhaseTelemetry.Series)
  ⟨c.plan.originMs, c.slotUsec, c.slots, series, some .elapsed⟩

/-- Compare aligned recordings with a measured baseline. The aligned
projector keeps only common dimensions and validates the grid, snapshot
and validity interval. Consumers must recheck applicability at use. -/
public def project (c : Config) (samples : Array Sample) (history : Array PhaseRecording.Recording)
    (acquiredAtMs : Nat) : Except String RecordingForecast.Report :=
  RecordingForecast.project
    ⟨c.history, grid c samples, #[], c.plan.cutMs, c.offers, some c.plan.snapshotId,
      some c.plan.validUntilMs⟩ history acquiredAtMs

end Hydra.Scheduler.HeldLoad
