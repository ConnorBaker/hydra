module

public import HydraNixExecution.RealizationTelemetry
public import HydraPlanningLaws.Forecast.PhaseCollection.Recording
import HydraSystemLaws.Placement.RecordingForecast.Selection
public import HydraNixExecutionLaws.RealizationTelemetry
public import HydraFoundationProof.WP

/-! Follow the managed build's pinned sampler to the measured CPU
increment for one execution occurrence. -/

namespace Hydra.Agent.RealizationTelemetry

open Hydra.Usage PhaseAccounting PhaseSampler

/-- The charge available from this exact occurrence is the CPU increment
of the pinned meter between its first and last retained reads. Each interior
cut divides it into two additive charges. This gives no owner allocation,
nor permission to add charges from separate recordings. -/
public theorem Pin.collect_cpu {pin : Pin} {ctl root : System.FilePath} {target : Target}
    {limit : Nat} {wait : IO Unit} {recording : PhaseRecording.Recording}
    {s t : Hydra.WP.World}
    (ok : pin.collect ctl root target limit wait s = .ok (some recording) t) :
    pin.complete target limit recording ∧
    ∃ attached u first tail last start used,
      SystemdTelemetry.attachPinned ctl root target.unit pin.invocation (some pin.stat) s =
        .ok (some attached) u ∧
      attached.scope = pin.scope ∧
      Recorded (sourceFor target attached) pin.launchUsec limit wait recording first tail last ∧
      (∀ r ∈ first :: tail, pin.launchUsec ≤ r.clockUsec ∧
        ∃ i j, attached.read i = .ok (some r) j) ∧
      (∃ i j, attached.read i = .ok (some last) j) ∧
      first.clockUsec + (recording.profile.points.toList.map PhaseProfile.Point.runningUsec).sum =
        last.clockUsec ∧
      (first :: tail).IsChain Advances ∧
      first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) ∧
      recording.profile.cpuFor pin.scope .elapsed
        ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩
        .realization target.worker target.workKey = some used ∧
      (∀ (sel : PhaseRecording.Selection) history cut,
        sel.select history cut = .ok recording →
        sel.profile.build = pin.invocation ∧ sel.reference = .launch ∧
        sel.execution = ⟨target.identity.boundary, target.attempt, target.identity.occurrence⟩ ∧
        recording.profile.cpuFor pin.scope .elapsed sel.execution sel.kind sel.worker sel.workKey =
          some used) ∧
      ∀ left right, recording.profile.points.toList = left ++ right → left ≠ [] → right ≠ [] →
        ∃ a b, cpuTotal left = some a ∧ cpuTotal right = some b ∧ used = a + b := by
  obtain ⟨complete, attached, u, _, _, opened, _, _, _, scope, _, sampled, _⟩ := pin.collect_exact ok
  obtain ⟨first, tail, last, run⟩ := recorded sampled
  have ⟨ref, _, kind, _, _, invocation, worker, key, execution, _, _, present⟩ := complete
  obtain ⟨chain, reads, final, start, used, low, high, steps, charge, total⟩ := run.cpu present
  refine ⟨complete, attached, u, first, tail, last, start, used, opened, scope, run, reads, final,
    chain.elapsed, steps, low, high, ?_, ?_, fun _ _ split => split_total total split⟩
  · rw [← scope]
    exact charge
  intro sel history cut chosen
  obtain ⟨_, citation, runId, name, work, task, event, _⟩ :=
    (PhaseRecording.Selection.check_ok_iff ..).mp (PhaseRecording.select_ok_iff.mp chosen).2
  rw [← citation, ← event, ← runId, ← task, ← name, ← work, kind, execution, worker, key, ← scope]
  exact ⟨invocation, ref, rfl, charge⟩

end Hydra.Agent.RealizationTelemetry
