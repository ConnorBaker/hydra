import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Report

/-! Audit one still-streaming evaluation using the observer's retained
files and the guest's independent reads around each sampler call. -/

open Lean Hydra.Evaluator ManagedIets.Telemetry
open Hydra.Usage.SystemdTelemetry (attachPinned)

private structure Sample where
  unit : String
  invocation : String
  group : String
  epoch : String
  clockUsec : Nat
  cpuUsec : Nat
  deriving FromJson

private structure Expected where
  authority : String
  invocation : Nat
  attempt : Nat
  source : Array Nat
  nonce : String
  incarnation : String
  group : String
  epoch : String
  controlEpoch : String
  startedUsec : Nat
  firstUsec : Nat
  lastUsec : Nat
  beforeRestart : Nat
  afterRestart : Nat
  afterBurst : Nat
  deriving FromJson

private def require (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw (IO.userError reason)

-- The two attachment queries precede the two manager queries per reading.
-- An extra or missing query cannot silently shift the grouping.
private def traceOf (expected : Expected) (pin : String) (reads : Array Sample) :
    Option CpuTrace := do
  guard (reads.size == 52 && reads.all fun r =>
    r.unit == ManagedIets.commandUnit expected.nonce && r.invocation == expected.incarnation &&
    r.group == expected.group && r.epoch == expected.epoch)
  let opening ← reads[0]?
  let closing ← reads[1]?
  guard (opening.clockUsec ≤ closing.clockUsec ∧ opening.cpuUsec ≤ closing.cpuUsec)
  let mut prior := closing
  let mut bands := #[]
  for i in [:25] do
    let lo ← reads[2 * i + 2]?
    let hi ← reads[2 * i + 3]?
    guard (prior.clockUsec ≤ lo.clockUsec ∧ prior.cpuUsec ≤ lo.cpuUsec)
    bands := bands.push (⟨lo.clockUsec, hi.clockUsec, lo.cpuUsec, hi.cpuUsec⟩ : CpuBand)
    prior := hi
  let first ← bands[0]?
  let last ← bands[24]?
  guard (first.afterUsec < expected.beforeRestart ∧ expected.beforeRestart < expected.afterRestart ∧
    expected.afterRestart ≤ expected.afterBurst ∧ expected.afterBurst < last.beforeUsec)
  return ⟨pin, bands.toList⟩

private def audit (state systemctl : System.FilePath) : IO Unit := do
  let input ← IO.FS.readFile (state / "audit.json")
  let expected : Expected ← IO.ofExcept (Json.parse input >>= fromJson?)
  let id ← IO.ofExcept (JournalAuthority.parse expected.authority)
  require (expected.invocation < UInt64.size && expected.attempt < UInt64.size &&
    expected.source.all (· < 256) && !expected.source.isEmpty) "invalid journal attribution"
  let source : ByteArray := ⟨expected.source.map UInt8.ofNat⟩
  let execution : Usage.Execution :=
    ⟨id.val, ⟨expected.invocation.toUInt64, expected.attempt.toUInt64⟩, expected.nonce⟩
  let cfg ← IO.ofExcept (Json.parse (← IO.FS.readFile (state / "whole-cgroup-evaluator.json")))
  let attachment : Attachment ← IO.ofExcept do
    let managed ← cfg.getObjVal? "managedIets"
    let telemetry ← managed.getObjValAs? Config "telemetry"
    return ⟨telemetry, id⟩
  let config := attachment.config
  config.check
  require (config.intervals == 24 && config.profile == "gated" &&
    config.worker == "managed-worker" && config.workKey == "gated-work") "unexpected meter contract"
  -- Use the real manager, leaving the independent log untouched.
  let some meter ← attachPinned systemctl config.cgroupRoot (ManagedIets.commandUnit expected.nonce)
      expected.incarnation config.stat
    | throw (IO.userError "lost the command cgroup")
  require (meter.epoch == some expected.epoch && "/" ++ meter.cgroup.toString == expected.group)
    "live cgroup changed since the report"
  let target : PhaseTelemetry.Target := ⟨execution, meter.invocation, config.worker, config.workKey,
    meter.scope, expected.startedUsec⟩
  let seg : Segment := ⟨target, expected.firstUsec, expected.lastUsec, 0⟩
  let snap : Snapshot := ⟨← IO.FS.readFile (state / "audit-started.json"),
    ← IO.FS.readFile (state / "audit-recording.json")⟩
  let pin ← IO.FS.readFile (state / "audit-meter.json")
  let lines := (← IO.FS.readFile (state / "meter-reads")).trimAscii.toString.splitOn "\n"
  let reads ← lines.toArray.mapM fun line => IO.ofExcept (Json.parse line >>= fromJson? (α := Sample))
  let some trace := traceOf expected pin reads | throw (IO.userError "discontinuous meter evidence")
  let some total ← seg.reopenCpu (state / "whole-cgroup-authority") snap attachment meter source trace
    | throw (IO.userError "meter series failed replay")
  let some mid := reads[25]? | throw (IO.userError "missing interior observation")
  require (expected.controlEpoch != expected.epoch) "capture and command meters coincide"
  let crossed := reads.set! 25 { mid with epoch := expected.controlEpoch }
  require ((traceOf expected pin crossed).isNone && (traceOf expected pin (reads.eraseIdx! 25)).isNone)
    "accepted a crossed epoch or missing counter read"
  let incomplete := { trace with bands := trace.bands.eraseIdx 12 }
  let raw ← IO.ofExcept (Json.parse snap.recording)
  let rows ← IO.ofExcept (raw.getObjValAs? (Array Json) "readings")
  let missing := { snap with recording :=
    (raw.setObjVal! "readings" (toJson (rows.eraseIdx! 12))).compress }
  require ((seg.auditCpu snap attachment meter source incomplete).isNone &&
    (seg.auditCpu missing attachment meter source trace).isNone &&
    (seg.auditCpu snap attachment meter (source.push 0) trace).isNone)
    "accepted incomplete samples or changed command bytes"
  IO.println total

def main (args : List String) : IO Unit := do
  let [state, systemctl] := args | throw (IO.userError "expected STATE SYSTEMCTL")
  audit state systemctl
