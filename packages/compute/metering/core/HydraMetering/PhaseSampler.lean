module

public import HydraMetering.PhaseProfile
import Std.Time

/-! A provider supplies consecutive observations attributed to one exact
execution occurrence. This sampler interprets a finite observation prefix.
Source unavailability and sample loss have no execution effects. -/

namespace Hydra.Usage.PhaseSampler

open Hydra.Usage.PhaseProfile

/-- One timestamped meter observation in a declared scope and clock. -/
public structure Reading where
  /-- The source's identity for the observed physical incarnation. -/
  incarnation : String
  /-- Local monotonic time in the source's clock, in microseconds. -/
  clockUsec : Nat
  /-- Cumulative CPU charged to the source's scope, retaining exited work
where the meter's declared population includes it. -/
  cpuUsec : Option Nat
  /-- Runnable demand measured by the provider. -/
  runnableMilli : Option Nat
  /-- Sampled memory with the scope's declared basis. -/
  memoryBytes : Option Nat

/-- Pure measurement contract identifying what a sampler observes, excluding its I/O action. -/
public structure MeterSpec where
  /-- The exact authority and execution occurrence the provider observes. -/
  execution : Execution
  /-- Identity of the observed physical incarnation within that provider. -/
  incarnation : String
  /-- The scheduler's identifier for the worker being observed. -/
  worker : String
  /-- An attributed key for comparing comparable workloads. -/
  workKey : String
  /-- Which population and memory account are measured. -/
  scope : Scope
  /-- Clock used for successive readings. -/
  clock : Clock
  /-- Which work is being measured, fixed for the lifetime of the attachment. -/
  kind : Kind := .realization
  deriving DecidableEq, BEq

/-- A read-only provider attached to one physical execution incarnation. -/
public structure Source where
  /-- The exact authority and execution occurrence the provider observes. -/
  execution : Execution
  /-- Identity of the observed physical incarnation within that provider. -/
  incarnation : String
  /-- The scheduler's identifier for the worker being observed. -/
  worker : String
  /-- An attributed key for comparing comparable workloads. -/
  workKey : String
  /-- Which population and memory account are measured. -/
  scope : Scope
  /-- Clock used for successive readings. -/
  clock : Clock
  /-- A missing reading or an I/O error ends observation of this incarnation. -/
  read : IO (Option Reading)
  /-- Which work is being measured, fixed for the lifetime of the attachment. -/
  kind : Kind := .realization

/-- Extract the pure measurement contract from a live `Source`. -/
@[expose] public def Source.spec (source : Source) : MeterSpec :=
  ⟨source.execution, source.incarnation, source.worker, source.workKey,
    source.scope, source.clock, source.kind⟩

/-- Form an interval from observations of the same incarnation with advancing
time. A missing or decreasing CPU counter leaves CPU unavailable. -/
public def interval (before after : Reading) : Option Point := do
  guard (before.incarnation == after.incarnation && before.clockUsec < after.clockUsec)
  let cpuUsec := do
    let start ← before.cpuUsec
    let stop ← after.cpuUsec
    guard (start ≤ stop)
    return stop - start
  return ⟨after.clockUsec - before.clockUsec, cpuUsec, after.runnableMilli, after.memoryBytes⟩

/-- Why observation stopped. None of these outcomes establishes execution drain. -/
public inductive Stop where
  | sampleLimit
  | sourceUnavailable
  | clockStalled
  deriving DecidableEq, Repr

/-- A retained profile of the observed prefix, when any intervals were read. -/
public structure Capture where
  /-- The measured prefix in the portable profile format. -/
  profile : Option RetainedProfile
  /-- Why no more observations were made. -/
  stopped : Stop

private def Source.readBound (source : Source) : IO (Option Reading) := do
  let .ok reading ← source.read.toBaseIO | return none
  return reading.filter (·.incarnation == source.incarnation)

private def finish (source : Source) (points : Array Point) (stopped : Stop) : IO Capture := do
  if points.isEmpty then return ⟨none, stopped⟩
  let recordedAtMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  return ⟨some ⟨⟨source.incarnation, source.worker, source.workKey, recordedAtMs⟩,
    source.execution, points, some source.clock, some source.scope, source.kind⟩, stopped⟩

/-- Sample a finite prefix. Source loss preserves only complete intervals.
Errors from the caller's wait action propagate to the caller. -/
public def collect (source : Source) (limit : Nat) (wait : IO Unit) : IO Capture := do
  if limit == 0 then return ⟨none, .sampleLimit⟩
  if let .error _ := validateAttribution source.execution source.incarnation source.worker
      source.workKey (some source.scope) then return ⟨none, .sourceUnavailable⟩
  let some initial ← source.readBound | return ⟨none, .sourceUnavailable⟩
  let mut previous := initial
  let mut points := #[]
  for _ in [:limit] do
    wait
    let some current ← source.readBound | return ← finish source points .sourceUnavailable
    let some observed := interval previous current | return ← finish source points .clockStalled
    points := points.push observed
    previous := current
  finish source points .sampleLimit

end Hydra.Usage.PhaseSampler
