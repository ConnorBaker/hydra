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

/-- A read-only provider attached to one physical execution incarnation,
parameterized over its effect constructor `m`. -/
public structure SourceM (m : Type → Type) extends spec : MeterSpec where
  /-- A missing reading or provider failure ends observation of this incarnation. -/
  read : m (Option Reading)

/-- `IO`-specialized live telemetry source. -/
public abbrev Source := SourceM IO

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

-- Each accepted point consumes one interval. No separate counter or preallocation.
private def poll {m : Type → Type} [Monad m] (read : m (Option Reading)) (wait : m Unit)
    (limit : Nat) (previous : Reading) (points : Array Point) : m (Array Point × Stop) := do
  if points.size < limit then
    wait
    let some current ← read | return (points, .sourceUnavailable)
    unless previous.incarnation == current.incarnation do return (points, .sourceUnavailable)
    -- Inline here to reuse the incarnation test and push the point directly.
    let some point := inline (interval previous current) | return (points, .clockStalled)
    poll read wait limit current (points.push point)
  else return (points, .sampleLimit)
termination_by limit - points.size
decreasing_by rw [Array.size_push]; omega

/-- Capture a prefix with its initial clock. The provider signals loss by
returning `none`; the completion clock runs only for a nonempty prefix. -/
public def collectM {m : Type → Type} [Monad m] (nowMs : m Nat)
    (source : SourceM m) (limit : Nat) (wait : m Unit) :
    m (Option (Nat × RetainedProfile) × Stop) := do
  if limit == 0 then return (none, .sampleLimit)
  if let .error _ := validateAttribution source.execution source.incarnation source.worker
      source.workKey (some source.scope) then return (none, .sourceUnavailable)
  let some initial ← source.read | return (none, .sourceUnavailable)
  unless initial.incarnation == source.incarnation do return (none, .sourceUnavailable)
  let (points, stopped) ← poll source.read wait limit initial #[]
  if points.isEmpty then return (none, stopped)
  let recordedAtMs ← nowMs
  return (some (initial.clockUsec, ⟨⟨source.incarnation, source.worker, source.workKey, recordedAtMs⟩,
    source.execution, points, some source.clock, some source.scope, source.kind⟩), stopped)

private def Source.tryRead (source : Source) : IO (Option Reading) :=
  try source.read catch _ => pure none

/-- Keep the first clock with the profile for callers that align it to an event.
Meter errors count as source loss. Caller wait errors propagate. -/
public def acquire (source : Source) (limit : Nat) (wait : IO Unit) :
    IO (Option (Nat × RetainedProfile) × Stop) :=
  collectM (do return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat)
    { source with read := source.tryRead } limit wait

/-- Bare profiles retain the complete intervals, not their clock origin. -/
public def collect (source : Source) (limit : Nat) (wait : IO Unit) : IO Capture := do
  let (profile, stopped) ← acquire source limit wait
  return ⟨profile.map Prod.snd, stopped⟩

end Hydra.Usage.PhaseSampler
