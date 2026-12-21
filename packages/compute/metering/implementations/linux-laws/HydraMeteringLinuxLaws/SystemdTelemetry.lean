module

public import HydraMeteringLinux.SystemdTelemetry
public import HydraFoundationProof.WP
import all HydraMeteringLinux.SystemdTelemetry

namespace Hydra.Usage.SystemdTelemetry

open Hydra.WP Std.WP

set_option experimental.vcgen true in
private theorem initial {ctl root unit invocation meter} {s t : World}
    (ok : attach ctl root unit (some invocation) s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attach at ok; split at ok
  · obtain ⟨attached, _, first, rest⟩ := OptionT.bind_some ok
    obtain ⟨_, _, hg, rest⟩ := OptionT.bind_some rest
    obtain ⟨same, rfl⟩ := OptionT.guard_some hg
    obtain ⟨hmet, rfl⟩ := EIO.pure_ok rest; cases Option.some.inj hmet
    simp only [Option.all_some, beq_iff_eq] at same
    exact ⟨rfl, same.symm, by rwa [same]⟩
  · apply Triple.of_ok ok; vcgen

/-- A returned attachment has two matching manager observations around
the actual counter opens. When configured, both directory checks also
returned its recorded epoch. No claim is made about intervening changes. -/
public theorem pinned {ctl root unit invocation stat meter} {s t : World}
    (ok : attachPinned ctl root unit invocation stat s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    (stat.isSome → meter.epoch.isSome) ∧
    ∃ a b counters c d,
      observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) a ∧
      directoryEpoch stat (root / meter.cgroup) a = .ok meter.epoch b ∧
      openCounters (root / meter.cgroup) b = .ok counters c ∧
      directoryEpoch stat (root / meter.cgroup) c = .ok meter.epoch d ∧
      observeUnit ctl unit d = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attachPinned at ok
  simp only [OptionT.bind_some_iff, OptionT.lift_some_iff, EIO.bind_ok_iff, EIO.pure_ok_iff] at ok
  obtain ⟨_, _, hg0, bound, a, seen, epoch, b, before, _, _, hpres, counters, c, opened,
    _, m1, ⟨again, m2, after, hcmp, rfl⟩, _, _, hg1, last, _, closed, _, _, hg2, rest⟩ := ok
  obtain ⟨named, rfl, opening⟩ := initial seen
  have g {p : Prop} [Decidable p] {u : Unit} {x y : World}
      (h : (guard p : OptionT IO Unit).run x = .ok (some u) y) : p ∧ x = y :=
    OptionT.guard_some (by simpa using h)
  obtain ⟨_, rfl⟩ := g hg0; obtain ⟨present, rfl⟩ := g hpres
  obtain ⟨unchanged, rfl⟩ := g hg1; obtain ⟨equal, rfl⟩ := g hg2
  obtain ⟨hmet, rfl⟩ := EIO.pure_ok rest; cases Option.some.inj hmet
  simp only [beq_iff_eq] at equal; rw [← hcmp, beq_iff_eq] at unchanged
  exact ⟨named, rfl, by grind, a, b, counters, c, m2, opening, before, opened, unchanged ▸ after, equal ▸ closed⟩

end Hydra.Usage.SystemdTelemetry
