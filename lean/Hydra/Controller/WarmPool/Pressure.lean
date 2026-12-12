module

public import Hydra.Controller.WarmPool
public import Hydra.Controller.Planning.Baseline

/-! A positive, one-turn reason to target one more replica. The operator
bounds the roster and pairs compatible workers with dedicated meters. A
present charge and a measured population average are separate observations.
Neither assigns CPU to that charge or proves it spans the interval. -/

namespace Hydra.Controller.WarmPool.Pressure

open Hydra.Usage Hydra.Scheduler Hydra.Controller.Planning

/-- One configured standby consumes a dedicated source's interval reports. -/
public structure Rule where
  /-- Claimant whose current charges are queried independently. -/
  source : UInt64
  /-- Sole worker this rule may warm. -/
  standby : UInt64
  /-- Expected identity, maximum age, persistence horizon and input location. -/
  meter : Baseline.Policy
  /-- Minimum elapsed time over which to measure CPU. -/
  minIntervalUsec : Nat
  /-- Inclusive threshold on the rounded-up average in milli-threads. -/
  cpuMilli : Nat
  deriving Lean.FromJson

/-- Reject unidentifiable populations, even if both inputs omit the same field. -/
public def identified (meter : HeldLoad.Meter) : Bool :=
  [meter.worker, meter.scope.provider, meter.scope.identity, meter.incarnation,
    meter.clockId].all fun field => !field.trimAscii.isEmpty

/-- Use the same interval counters and rounding as held-load forecasting. -/
public def rate (pair : Baseline.Pair) : Option Nat :=
  (PhaseSampler.interval pair.first pair.last).bind fun point =>
    PhaseTelemetry.pointValue point .cpuMilli

/-- Consume the latest usable CPU pair, including low or uncharged samples.
Retain the elapsed high-water mark per rule across unsuccessful reconciles.
The caller observes the source claimant and samples UTC after receiving the
pair. A restart requires a fresh stream boundary or a retained watermark. -/
@[expose] public def evaluate (rule : Rule) (worker : Worker) (source : Demand)
    (pair : Baseline.Pair) (cutMs seen : Nat) : Nat × Option Nat :=
  let skip := (seen, none)
  match Baseline.bindAt cutMs rule.meter pair with
  | none => skip
  | some b =>
    if worker.claimant = rule.standby ∧ rule.source ≠ rule.standby ∧
        identified pair.meter ∧ pair.first.incarnation = pair.meter.incarnation ∧
        0 < rule.minIntervalUsec ∧ pair.first.clockUsec + rule.minIntervalUsec ≤ pair.last.clockUsec ∧
        seen < pair.last.clockUsec ∧ b.cutUsec ≤ pair.first.clockUsec + b.maxAgeUsec ∧
        b.cutUsec ≤ pair.last.clockUsec + b.persistUsec then
      match rate pair with
      | none => skip
      | some value =>
        (pair.last.clockUsec,
         if source.charged ∧ 0 < rule.cpuMilli ∧ rule.cpuMilli ≤ value then some value else none)
    else skip

/-- Request extra warmth only. The original ledger and claimant still
determine authoritative demand and every launch check. -/
@[expose] public def effective (worker : Worker) (signal : Option Nat) : Worker :=
  {worker with baseline := worker.baseline || signal.isSome}
