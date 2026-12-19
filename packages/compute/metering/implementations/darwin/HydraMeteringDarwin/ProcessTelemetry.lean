module

public import HydraMetering.PhaseSampler

/-! A trusted local libproc helper snapshots one realization child of this supervisor.
The caller binds its launch to one execution and obtains the expected Mach
start token independently, while it still owns the child on this boot.
Neither a PID nor an executable UUID establishes that association. -/

namespace Hydra.Usage.Darwin

open Hydra.Usage.PhaseSampler (Reading Source)

open Hydra.Usage.PhaseProfile (Execution)

/-- Mach timebase factors obtained independently at attachment on the same boot.
One tick represents `numer / denom` nanoseconds. -/
public structure Timebase where
  /-- Numerator of the nanosecond conversion. -/
  numer : Nat
  /-- Denominator of the nanosecond conversion. -/
  denom : Nat

/-- Decode one successful RUSAGE_INFO_V0 observation. Use natural arithmetic
for the sum of two 64-bit Mach counters and timebase conversion. The elapsed
clock is Mach uptime sampled just after the kernel read. -/
public def reading (incarnation : String) (expectedStart : Nat) (base : Timebase) (line : String) :
    Option Reading := do
  let [start, now, user, system, footprint, numer, denom] ←
    (line.trimAscii.toString.splitOn " ").mapM String.toNat? | none
  guard (0 < start && start == expectedStart && start ≤ now && 0 < numer && 0 < denom &&
    numer == base.numer && denom == base.denom)
  let usec := fun ticks => ticks * numer / (denom * 1000)
  return ⟨incarnation, usec now, some (usec (user + system)), none, some footprint⟩

/-- Apply the post-read child check to a helper result. A failed helper or
observed exit invalidates even well-formed output from the expected PID. -/
public def checkedReading (incarnation : String) (expectedStart : Nat) (base : Timebase)
    (exitCode : UInt32) (childExit : Option UInt32) (line : String) : Option Reading :=
  if exitCode = 0 ∧ childExit = none then reading incarnation expectedStart base line else none

/-- Meter a supervised child through an absolute path to the trusted helper.
Drop observations on detected exit, read failure or changed birth token or timebase.
Exit can race a final sample. The supervisor must retire the source with
its child and never reconstruct it from a saved PID after restart.
No descendants, runnable demand or evidence of launch or drain are supplied. -/
public def source {cfg : IO.Process.StdioConfig} (helper : System.FilePath)
    (child : IO.Process.Child cfg) (expectedStart : Nat) (base : Timebase)
    (execution : Execution)
    (worker workKey : String) : Source :=
  let pid := toString child.pid
  let incarnation := s!"{execution.occurrence}:{pid}:{expectedStart}"
  {
    execution, incarnation, worker, workKey
    kind := .realization
    scope := ⟨"darwin-libproc-v0", incarnation, .process, some .physicalFootprint⟩
    clock := .elapsed
    read := do
      unless helper.isAbsolute && (← child.tryWait).isNone do return none
      let result ← IO.Process.output { cmd := helper.toString, args := #[pid] }
      return checkedReading incarnation expectedStart base result.exitCode (← child.tryWait) result.stdout
  }

end Hydra.Usage.Darwin
