module

public import HydraSystemLaws.Placement.Planning.RecordingFile.PairedCpu
public import HydraMeteringLaws.UsageEndpoints
import all HydraMeteringLaws.UsageEndpoints
import Mathlib.Algebra.BigOperators.Ring.List

/-! Compare a validated placement with independent, settled CPU observations
on one worker. The check is retrospective and supplies no grant authority. -/

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Scheduler.RecordingForecast
open Hydra.Usage Hydra.UsageWindow
open Hydra.Usage.PhaseRecording (Recording)

namespace SettledCpu

/-- The worker's competing population excludes shared services.
Each placement contributes its own independently identified occurrence. -/
public inductive Role where
  /-- Competing work excluding shared services and selected placements. -/
  | held
  /-- Work shared by multiple consumers, charged once on this worker. -/
  | shared
  /-- One placement in the validated reply. -/
  | proposed (pick : Snapshot.Selection)
  deriving DecidableEq

/-- Protected inputs for one worker. The provider calibrates the origin
and identifies one uninterrupted physical epoch for each role. -/
public structure Observation (I Key Owner Epoch : Type) where
  /-- The selected destination under audit. -/
  worker : String
  /-- Grid origin on the Unix clock, in milliseconds. -/
  originMs : Nat
  /-- Calibrated origin on the worker’s elapsed clock, in microseconds. -/
  originUsec : Nat
  /-- Physical counter identity throughout the grid. -/
  epoch : Role → Epoch
  /-- Execution, scope and counter contract for each role. The read action is unused. -/
  source : Role → PhaseSampler.Source
  /-- Independent attribution of each local selection to its execution and start. -/
  assignment : Snapshot.Selection → Run
  /-- All owners appearing in the settled statements. -/
  owners : Finset Owner
  /-- Independent settlement covering each complete grid slot. -/
  slot : Nat → CpuHistory.Settlement I Key Owner Epoch

variable {I Key Owner Epoch : Type} [DecidableEq I] [DecidableEq Key]
  [DecidableEq Owner] [DecidableEq Epoch]

namespace Observation

variable (obs : Observation I Key Owner Epoch)

/-- Include the entire local selection, even when some prices are zero. -/
public def picks (plan : Snapshot.Plan) :=
  plan.selected.toList.filter fun p => p.alternative.machine == obs.worker

/-- One distinct epoch per role, with shared work counted once. -/
public def roster (plan : Snapshot.Plan) :=
  Role.held :: Role.shared :: (obs.picks plan).map Role.proposed

/-- The acquired event must start at the protected elapsed origin. -/
public def matchesRun (cfg : Config) (pick : Snapshot.Selection) (r : RetainedCpu) : Prop :=
  let run := obs.assignment pick
  let src := obs.source (.proposed pick)
  run.request = pick.requestId ∧ run.alternative = pick.alternative.id ∧
  run.worker = obs.worker ∧ run.execution = src.execution ∧
  run.execution ≠ r.offer.selection.execution ∧ run.build = src.incarnation ∧
  run.scope = src.scope ∧ run.reference = r.offer.selection.reference ∧
  run.originMs = cfg.grid.originMs ∧ run.originUsec = obs.originUsec ∧
  run.eventUsec = obs.originUsec ∧ src.kind = r.offer.selection.kind ∧
  src.workKey = r.offer.selection.workKey ∧
  (obs.source .held).scope.domain = src.scope.domain ∧
  (obs.source .shared).scope.domain = src.scope.domain ∧
  r.recording.profile.scope.map (·.domain) = some src.scope.domain

private instance (cfg : Config) (pick : Snapshot.Selection) (r : RetainedCpu) :
    Decidable (obs.matchesRun cfg pick r) := by
  unfold matchesRun
  infer_instance

/-- CPU microseconds in this role at this slot. Interpret only after the
settlement has checked presence and monotonicity of both counters. -/
public def used (i : Nat) (role : Role) :=
  let span := (obs.slot i).window (obs.epoch role)
  span.hi - span.lo

/-- All statement sources and owners are bound to the protected roster.
Every role tiles the same elapsed grid with matching absolute joins. -/
public def Aligned (plan : Snapshot.Plan) (i width : Nat) : Prop :=
  let b := obs.slot i
  let epochs := (obs.roster plan).map obs.epoch
  epochs.Nodup ∧ epochs.toFinset = b.epochs ∧
  (∀ j ∈ b.ids, ∀ k ∈ (b.row j).statement.keys, (b.row j).statement.owner k ∈ obs.owners) ∧
  ∀ role ∈ obs.roster plan,
    let e := obs.epoch role
    let w := b.window e
    (obs.source role).worker = obs.worker ∧
    w.first.clockUsec = obs.originUsec + i * width ∧
    w.last.clockUsec = obs.originUsec + (i + 1) * width ∧
    (i ≠ 0 → w.first.cpuUsec = ((obs.slot (i - 1)).window e).last.cpuUsec) ∧
    ∀ j ∈ b.ids, (b.row j).statement.epoch = e →
      CpuHistory.SameMeter (b.row j).source (obs.source role)

private instance (plan : Snapshot.Plan) (i width : Nat) : Decidable (obs.Aligned plan i width) := by
  simp only [Aligned, CpuHistory.SameMeter]
  infer_instance

/-- Shared services draw from the same baseline budget as competing
work, independently of each selected placement's CPU charge. -/
public def Fits (plan : Snapshot.Plan) (i width j held : Nat) : Prop :=
  (obs.used i .held + obs.used i .shared) * 1000 ≤ held * width ∧
  ∀ p ∈ obs.picks plan,
    (p.alternative.charges[j]?).isSome ∧
    obs.used i (.proposed p) * 1000 ≤ (p.alternative.charges[j]?).getD 0 * width

private instance (plan : Snapshot.Plan) (i width j held : Nat) :
    Decidable (obs.Fits plan i width j held) := by
  unfold Fits
  infer_instance

/-- Replay every alternative, validate the supplied reply and compare
every local slot, including any idle suffix, with actual settled use. -/
public def check (cfg : Config) (rows : Array Recording) (now : Nat)
    (hard : Snapshot) (inc : Snapshot.Plan) (acquired : Nat)
    (input : Snapshot) (plan : Snapshot.Plan) : Bool :=
  auditCpu cfg rows now .complete hard inc acquired input &&
  (input.validate plan).isOk &&
  decide (obs.originMs = cfg.grid.originMs ∧ 0 < cfg.grid.slots ∧ 0 < cfg.grid.slotUsec ∧
    obs.picks plan ≠ []) &&
  decide (((obs.roster plan).map fun role => (obs.source role).execution).Nodup ∧
    ∀ role ∈ obs.roster plan, ∀ row ∈ rows.toList,
      (obs.source role).execution ≠ row.profile.execution) &&
  (obs.picks plan).all (fun p =>
    (retainedCpu? cfg rows now .complete hard inc acquired p.requestId p.alternative.id).any
      fun r => decide (obs.matchesRun cfg p r)) &&
  (Array.range cfg.grid.slots).all fun i =>
    let name := PhaseTelemetry.name obs.worker .cpuMilli i
    (input.resources.findIdx? (·.name == name)).any fun j =>
      (input.resources[j]?).any fun res =>
        decide (hard.resources.size ≤ j ∧ res.name = name ∧
          obs.Aligned plan i cfg.grid.slotUsec ∧ obs.Fits plan i cfg.grid.slotUsec j res.held) &&
        (obs.slot i).combine.isSome

private theorem bound {input : Snapshot} {plan : Snapshot.Plan} {i width j : Nat}
    {paid : Owner → Nat} (accepted : input.validate plan = .ok ())
    (valid : j < input.resources.size) (settled : (obs.slot i).combine = some paid)
    (aligned : obs.Aligned plan i width)
    (fits : obs.Fits plan i width j input.resources[j].held) :
    (∑ o ∈ obs.owners, paid o) * 1000 ≤ input.resources[j].limit * width := by
  let cost := fun p : Snapshot.Selection =>
    p.alternative.charges[j]?.getD (input.resources[j].limit + 1)
  let usage := fun p => obs.used i (.proposed p)
  have localBound : ((obs.picks plan).map usage).sum * 1000 ≤
      (plan.selected.toList.map cost).sum * width := by
    have sub : (obs.picks plan).Sublist plan.selected.toList := List.filter_sublist
    refine le_trans ?_ (Nat.mul_le_mul_right width
      ((sub.map cost).sum_le_sum fun _ _ => Nat.zero_le _))
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
    apply List.sum_le_sum
    intro p hp
    obtain ⟨present, le⟩ := fits.2 p hp
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp present
    simpa only [usage, cost, hn, Option.getD_some] using le
  have capacity : input.resources[j].held + (plan.selected.toList.map cost).sum ≤
      input.resources[j].limit := input.validate_capacity plan accepted ⟨j, valid⟩
  obtain ⟨unique, complete, listed, _⟩ := aligned
  rw [(obs.slot i).total settled obs.owners listed, ← complete, List.sum_toFinset _ unique]
  simp only [roster, List.map_cons, List.map_map, List.sum_cons]
  change (obs.used i .held + (obs.used i .shared + ((obs.picks plan).map usage).sum)) *
    1000 ≤ _
  rw [← Nat.add_assoc, Nat.add_mul]
  refine (Nat.add_le_add fits.1 localBound).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right width capacity

/-- Sum the replayed bills of every owner, at the same planner resource
as the local prices and baseline. No slot can be skipped. -/
public theorem checked {cfg : Config} {rows : Array Recording} {now acquired : Nat}
    {hard input : Snapshot} {inc plan : Snapshot.Plan}
    (ok : obs.check cfg rows now hard inc acquired input plan = true) :
    auditCpu cfg rows now .complete hard inc acquired input = true ∧
    input.validate plan = .ok () ∧ obs.originMs = cfg.grid.originMs ∧
    0 < cfg.grid.slots ∧ 0 < cfg.grid.slotUsec ∧ obs.picks plan ≠ [] ∧
    ((obs.roster plan).map fun role => (obs.source role).execution).Nodup ∧
    (∀ role ∈ obs.roster plan, ∀ row ∈ rows.toList,
      (obs.source role).execution ≠ row.profile.execution) ∧
    (∀ p ∈ obs.picks plan, ∃ r,
      retainedCpu? cfg rows now .complete hard inc acquired p.requestId p.alternative.id = some r ∧
      obs.matchesRun cfg p r) ∧
    ∀ i < cfg.grid.slots, ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
      input.resources[j].name = PhaseTelemetry.name obs.worker .cpuMilli i ∧
      obs.Aligned plan i cfg.grid.slotUsec ∧ obs.Fits plan i cfg.grid.slotUsec j input.resources[j].held ∧
      ∃ paid, (obs.slot i).combine = some paid ∧
        (∑ o ∈ obs.owners, paid o) * 1000 ≤ input.resources[j].limit * cfg.grid.slotUsec := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true, Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨audit, valid⟩, origin, slots, width, picked⟩, distinct, fresh⟩, assignments⟩, all⟩ := ok
  have accepted : input.validate plan = .ok () := by
    cases h : input.validate plan <;> simp [h, Except.isOk, Except.toBool] at valid ⊢
  refine ⟨audit, accepted, origin, slots, width, picked, distinct, fresh, ?_, fun i hi => ?_⟩
  · simpa only [List.all_eq_true, Option.any_eq_true, decide_eq_true_eq] using assignments
  simp only [Array.size_range, Array.getElem_range] at all
  obtain ⟨j, _, res, cell, ⟨after, name, aligned, fits⟩, paid, settled⟩ := all i hi
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp cell
  exact ⟨j, after, h, name, aligned, fits, paid, settled,
    obs.bound accepted h settled aligned fits⟩

end Observation
end SettledCpu
end Hydra.Controller.Planning.RecordingFile
