module

public import Hydra.Controller.Planning.Baseline
public import Hydra.Usage.SystemdTelemetry
import Std.Time

/-! Observe a dedicated allocation on a Linux host. This mode never
attributes the population to individual jobs, grants or clients. -/

namespace Hydra.Controller.Planning.SystemdBaseline

open Hydra.Usage Lean

deriving instance ToJson for PhaseSampler.Reading, Scheduler.HeldLoad.Meter, Baseline.Pair

/-- Wire format shared with the recording forecast and warm pool readers. -/
public def encode (pair : Baseline.Pair) : Json := toJson pair

/-- Backdate the UTC calibration to the last meter reading. Reading UTC
before the local elapsed clock conservatively includes the time spent
between those reads when both clocks advance together. Clock alignment,
rate, stability and the accuracy of the counter timestamps are external. -/
public def endpointMs (utcUsec monoUsec lastUsec : Nat) : Option Nat :=
  if lastUsec ≤ monoUsec ∧ monoUsec - lastUsec ≤ utcUsec then
    some ((utcUsec - (monoUsec - lastUsec)) / 1000)
  else none

/-- Calibration delay consumes freshness even when management calls
between the last meter read and export are slow. The endpoint is rounded
down once, after subtracting that delay. -/
public theorem endpointMs_iff (utc mono last ms : Nat) :
    endpointMs utc mono last = some ms ↔
      last ≤ mono ∧ ms * 1000 + (mono - last) ≤ utc ∧
      utc < (ms + 1) * 1000 + (mono - last) := by
  unfold endpointMs
  split <;> simp <;> omega

private def validBoot (id : String) : Bool :=
  (id.splitOn "-").map String.length == [8, 4, 4, 4, 12] &&
    id.all (fun c => c == '-' || c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
    id.any (fun c => c != '-' && c != '0')

/-- Read a single interval from a pinned systemd unit. Both endpoint
reads recheck the manager's invocation and cgroup. A missing CPU counter
or a changed epoch supplies no evidence, even when memory is available.
The caller supplies the host's Linux boot UUID and a worker label. -/
public def collect (source : SystemdTelemetry.Attachment) (worker : String)
    (bootId : IO String) (wait : IO Unit) : IO Baseline.Pair := do
  let boot := (← bootId).trimAscii.toString
  unless !worker.trimAscii.isEmpty && validBoot boot do
    throw (IO.userError "expected worker name and valid Linux boot ID")
  let some first ← source.read | throw (IO.userError "no initial unit observation")
  wait
  let some last ← source.read | throw (IO.userError "no final unit observation")
  let .ofNat nanos := (← Std.Time.Timestamp.now).toNanosecondsSinceUnixEpoch.val
    | throw (IO.userError "invalid Unix observation time")
  let utc := nanos / 1000
  let some stamp := endpointMs utc ((← IO.monoNanosNow) / 1000) last.clockUsec
    | throw (IO.userError "invalid observation time")
  unless (← bootId).trimAscii.toString == boot do
    throw (IO.userError "Linux boot ID changed")
  unless ((PhaseSampler.interval first last).bind (·.cpuUsec)).isSome do
    throw (IO.userError "expected advancing time and nondecreasing measured CPU")
  return ⟨⟨worker, source.scope, source.invocation, boot⟩, first, last, stamp⟩

end Hydra.Controller.Planning.SystemdBaseline
