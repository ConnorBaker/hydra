module

public import HydraMeteringDarwin.ProcessTelemetry
public import HydraMetering.PhaseSampler
import all HydraMeteringDarwin.ProcessTelemetry
public import HydraFoundationProof.WP

namespace Hydra.Usage.Darwin

open Hydra.Usage.PhaseSampler (Reading Source)

open Hydra.Usage.PhaseProfile (Execution)

open Hydra.WP Std.WP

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
  unfold checkedReading reading
  split
  · rename_i valid
    simp only [valid.1, valid.2, true_and]
    cases parsed : (line.trimAscii.toString.splitOn " ").mapM String.toNat? with
    | none => simp
    | some fields =>
      simp
      split
      · simp [guard]
        split
        · rename_i h
          obtain ⟨⟨⟨⟨⟨⟨pos, rfl⟩, later⟩, num⟩, den⟩, rfl⟩, rfl⟩ := h
          simp [pos, later, num, den, eq_comm, and_assoc]
        · change none = some r ↔ _; simp; grind
      · simp; grind
  · simp; grind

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

/-- The adapter carries the caller's attribution and binds its process scope
to the occurrence, PID and expected start supplied at attachment. -/
public theorem source_metadata {cfg : IO.Process.StdioConfig} (helper : System.FilePath)
    (child : IO.Process.Child cfg) (expectedStart : Nat) (base : Timebase)
    (execution : Execution) (worker workKey : String) :
    let meter := source helper child expectedStart base execution worker workKey
    let tag := s!"{execution.occurrence}:{child.pid}:{expectedStart}"
    meter.execution = execution ∧ meter.worker = worker ∧ meter.workKey = workKey ∧
      meter.incarnation = tag ∧ meter.kind = .realization ∧ meter.clock = .elapsed ∧
      meter.scope = ⟨"darwin-libproc-v0", tag, .process, some .physicalFootprint⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
set_option experimental.vcgen true

/-- A successful read brackets the helper call for this child's PID with two
polls of the same handle. Both polls must report no exit. -/
public theorem source_read_iff {cfg : IO.Process.StdioConfig} {helper : System.FilePath}
    {child : IO.Process.Child cfg} {expectedStart : Nat} {base : Timebase}
    {execution : Execution} {worker workKey : String} {s t : World} {r : Reading} :
    let meter := source helper child expectedStart base execution worker workKey
    meter.read s = .ok (some r) t ↔
      helper.isAbsolute = true ∧ ∃ u v result,
        child.tryWait s = .ok none u ∧
        IO.Process.output { cmd := helper.toString, args := #[toString child.pid] } none u =
          .ok result v ∧
        child.tryWait v = .ok none t ∧ result.exitCode = 0 ∧
        reading meter.incarnation expectedStart base result.stdout = some r := by
  intro meter; refine Triple.iff_ok ?_; dsimp only [meter]; unfold source checkedReading; vcgen
  · rename_i s0 u s1 hpre hguard s2 hout after s3 hpost
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hguard
    rcases hguard with ⟨habs, rfl⟩
    constructor
    · rintro ⟨hif, rfl⟩; split at hif
      · rename_i hcond; exact ⟨habs, s1, s2, result, hpre, hout, hcond.2 ▸ hpost, hcond.1, hif⟩
      · cases hif
    · rintro ⟨_, _, _, _, hpre', hout', hpost', hcode, hread⟩
      rw [hpre'] at hpre; cases hpre; rw [hout'] at hout; cases hout; rw [hpost'] at hpost; cases hpost
      simpa [hcode] using hread
  · rintro ⟨_, _, _, _, hpre', hout', hpost', _⟩; simp_all
  · rintro ⟨_, _, _, _, hpre', hout', _⟩; simp_all
  · rename_i s0 u s1 hpre hguard
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hguard
    constructor
    · rintro ⟨hno, _⟩; cases hno
    · rintro ⟨habs, _, _, _, hpre', _⟩; rw [hpre'] at hpre; cases hpre; exact absurd rfl (fun h => hguard ⟨habs, h⟩)
  · rintro ⟨_, _, _, _, hpre', _⟩; simp_all

/-- An exit reported on the first poll ends the read at that poll's state. -/
public theorem source_read_exited {cfg : IO.Process.StdioConfig} (helper : System.FilePath)
    (child : IO.Process.Child cfg) (expectedStart : Nat) (base : Timebase)
    (execution : Execution) (worker workKey : String) {s t : World} {code : UInt32}
    (exited : child.tryWait s = .ok (some code) t) :
    (source helper child expectedStart base execution worker workKey).read s = .ok none t := by
  apply Triple.ok_of
  unfold source
  vcgen
  all_goals simp_all

end

/-- Compose metadata binding, bracketed live sampling, exact clock/counter
conversion, and immediate retirement on child exit for the macOS process
telemetry adapter. -/
public theorem process_telemetry_refinement {cfg : IO.Process.StdioConfig}
    (helper : System.FilePath) (child : IO.Process.Child cfg) (expectedStart : Nat)
    (base : Timebase) (execution : Execution) (worker workKey : String)
    {s t : World} {r : Reading} {code : UInt32} {line : String}
    {exitCode : UInt32} {childExit : Option UInt32} :
    let meter := source helper child expectedStart base execution worker workKey
    let tag := s!"{execution.occurrence}:{child.pid}:{expectedStart}"
    (meter.execution = execution ∧ meter.worker = worker ∧ meter.workKey = workKey ∧
      meter.incarnation = tag ∧ meter.kind = .realization ∧ meter.clock = .elapsed ∧
      meter.scope = ⟨"darwin-libproc-v0", tag, .process, some .physicalFootprint⟩) ∧
    (meter.read s = .ok (some r) t ↔
      helper.isAbsolute = true ∧ ∃ u v result,
        child.tryWait s = .ok none u ∧
        IO.Process.output { cmd := helper.toString, args := #[toString child.pid] } none u =
          .ok result v ∧
        child.tryWait v = .ok none t ∧ result.exitCode = 0 ∧
        reading meter.incarnation expectedStart base result.stdout = some r) ∧
    (checkedReading meter.incarnation expectedStart base exitCode childExit line = some r ↔
      exitCode = 0 ∧ childExit = none ∧
      ∃ now user system footprint : Nat,
        (line.trimAscii.toString.splitOn " ").mapM String.toNat? =
          some [expectedStart, now, user, system, footprint, base.numer, base.denom] ∧
        0 < expectedStart ∧ expectedStart ≤ now ∧ 0 < base.numer ∧ 0 < base.denom ∧
        r = ⟨meter.incarnation, now * base.numer / (base.denom * 1000),
          some ((user + system) * base.numer / (base.denom * 1000)), none, some footprint⟩) ∧
    (child.tryWait s = .ok (some code) t → meter.read s = .ok none t) :=
  ⟨source_metadata helper child expectedStart base execution worker workKey,
   source_read_iff,
   checkedReading_iff,
   source_read_exited helper child expectedStart base execution worker workKey⟩

end Hydra.Usage.Darwin
