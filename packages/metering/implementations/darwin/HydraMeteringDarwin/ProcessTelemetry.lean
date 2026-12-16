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

/-- The final gate requires a successful helper, no observed exit, an exact
birth token and valid clock factors. Conversion rounds the cumulative sum
down once, before the portable sampler compares successive counters.
The helper must report the exact positive factors pinned by the provider. -/
public theorem checkedReading_iff {incarnation line : String} {expectedStart : Nat} {base : Timebase}
    {exitCode : UInt32} {childExit : Option UInt32} {r : Reading} :
    checkedReading incarnation expectedStart base exitCode childExit line = some r ↔
      exitCode = 0 ∧ childExit = none ∧
      ∃ now user system footprint : Nat,
        (line.trimAscii.toString.splitOn " ").mapM String.toNat? =
          some [expectedStart, now, user, system, footprint, base.numer, base.denom] ∧
        0 < expectedStart ∧ expectedStart ≤ now ∧ 0 < base.numer ∧ 0 < base.denom ∧
        r = ⟨incarnation, now * base.numer / (base.denom * 1000),
          some ((user + system) * base.numer / (base.denom * 1000)), none, some footprint⟩ := by
  unfold checkedReading
  split
  · rename_i valid
    simp only [valid.1, valid.2, true_and]
    unfold reading
    cases parsed : (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
    | none => simp
    | some fields =>
      simp
      split
      · rename_i start now user system footprint numer denom
        simp [guard]
        split
        · rename_i h
          obtain ⟨⟨⟨⟨⟨⟨pos, rfl⟩, later⟩, num⟩, den⟩, rfl⟩, rfl⟩ := h
          simp [pos, later, num, den, eq_comm, and_assoc]
        · change none = some r ↔ _
          simp
          grind
      · rename_i invalid
        simp
        grind
  · rename_i invalid
    simp
    grind

/-- With a common timebase and nondecreasing combined tick counts, the
difference of the converted counters is the converted increase plus the
carry from the two fractional microseconds. -/
public theorem cpu_conversion (start stop numer denom : Nat) (ordered : start ≤ stop)
    (positive : 0 < denom) :
    let scale := denom * 1000
    stop * numer / scale - start * numer / scale =
      (stop - start) * numer / scale +
        if scale ≤ start * numer % scale + (stop - start) * numer % scale then 1 else 0 := by
  intro scale
  have split : stop * numer = start * numer + (stop - start) * numer := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ordered]
  rw [split, Nat.add_div (Nat.mul_pos positive (by decide : 0 < 1000)), Nat.add_assoc,
    Nat.add_sub_cancel_left]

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
