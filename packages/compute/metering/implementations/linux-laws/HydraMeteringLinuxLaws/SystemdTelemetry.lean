module

public import HydraMeteringLinux.SystemdTelemetry
public import HydraMetering.PhaseSampler
public import HydraMeteringLinux.CgroupV2
public import HydraFoundationProof.WP
import all HydraMeteringLinux.SystemdTelemetry

namespace Hydra.Usage.SystemdTelemetry

open Hydra.Usage.PhaseSampler (Reading)

open Hydra.Usage.CgroupV2 (counter readCounter)

open Hydra.WP Std.WP

/-- At a fixed cgroup path, the scope distinguishes both epoch changes and
loss of the optional epoch check. -/
public theorem Attachment.epoch_eq {a b : Attachment} (path : a.cgroup = b.cgroup)
    (same : a.scope = b.scope) : a.epoch = b.epoch := by
  have h := congrArg PhaseProfile.Scope.identity same
  simp only [scope, path, String.append_right_inj] at h
  cases x : a.epoch <;> cases y : b.epoch <;>
    simp [x, y, String.append_right_inj] at h ⊢
  · exact h

section
set_option experimental.vcgen true

private theorem initial {ctl root unit invocation meter} {s t : World}
    (ok : attach ctl root unit (some invocation) s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attach at ok
  split at ok
  · obtain ⟨attached, u, first, rest⟩ := OptionT.bind_some ok
    obtain ⟨_, m1, hguard, rest⟩ := OptionT.bind_some rest
    obtain ⟨same, rfl⟩ := OptionT.guard_some hguard
    change (pure (some _) : IO _) u = .ok (some meter) t at rest
    rw [EIO.pure_eq] at rest
    obtain ⟨hmet, rfl⟩ := EST.Out.ok.inj rest
    obtain rfl := Option.some.inj hmet
    simp only [Option.all_some, beq_iff_eq] at same
    exact ⟨rfl, same.symm, by rw [same]; exact first⟩
  · apply Triple.of_ok ok
    vcgen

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
  obtain ⟨_, _, hguard0, ok⟩ := OptionT.bind_some ok
  obtain ⟨_, rfl⟩ := OptionT.guard_some hguard0
  obtain ⟨bound, a, seen, rest⟩ := OptionT.bind_some ok
  obtain ⟨named, rfl, opening⟩ := initial seen
  obtain ⟨epoch, b, before, rest⟩ := OptionT.bind_some rest
  have hbefore := OptionT.lift_some before
  obtain ⟨_, _, hpres, rest⟩ := OptionT.bind_some rest
  obtain ⟨present, rfl⟩ := OptionT.guard_some hpres
  obtain ⟨counters, c, opened, rest⟩ := OptionT.bind_some rest
  have hopened := OptionT.lift_some opened
  obtain ⟨same, m1, hsame, rest⟩ := OptionT.bind_some rest
  have hsame' := OptionT.lift_some hsame
  obtain ⟨again, m2, after, compare⟩ := EIO.bind_ok hsame'
  change (pure (again == epoch) : IO Bool) m2 = .ok same m1 at compare
  rw [EIO.pure_eq] at compare
  obtain ⟨hcmp, rfl⟩ := EST.Out.ok.inj compare
  obtain ⟨_, _, hguard1, rest⟩ := OptionT.bind_some rest
  obtain ⟨unchanged, rfl⟩ := OptionT.guard_some hguard1
  obtain ⟨last, u, closed, rest⟩ := OptionT.bind_some rest
  have hclosed := OptionT.lift_some closed
  obtain ⟨_, _, hguard2, rest⟩ := OptionT.bind_some rest
  obtain ⟨equal, rfl⟩ := OptionT.guard_some hguard2
  change (pure (some _) : IO _) u = .ok (some meter) t at rest
  rw [EIO.pure_eq] at rest
  obtain ⟨hmet, rfl⟩ := EST.Out.ok.inj rest
  obtain rfl := Option.some.inj hmet
  have hpresent : stat.isSome → Option.isSome epoch = true := by
    intro hs
    cases stat <;> cases epoch <;> simp_all
  simp only [beq_iff_eq] at equal
  rw [← hcmp, beq_iff_eq] at unchanged
  exact ⟨named, rfl, hpresent, a, b, counters, c, m2, opening, hbefore, hopened,
    by rw [← unchanged]; exact after, by rw [← equal]; exact hclosed⟩

/-- Even when the directory epoch agrees, a crossed or unavailable
closing manager observation returns no attachment at that same cut. -/
public theorem manager_changed {ctl root unit invocation} {stat : Option System.FilePath} {bound epoch counters last}
    {s a b c d t : World}
    (configured : stat.any (fun path : System.FilePath => !path.isAbsolute) = false)
    (opening : attach ctl root unit (some invocation) s = .ok (some bound) a)
    (before : directoryEpoch stat (root / bound.cgroup) a = .ok epoch b)
    (present : stat.isSome → epoch.isSome)
    (opened : openCounters (root / bound.cgroup) b = .ok counters c)
    (after : directoryEpoch stat (root / bound.cgroup) c = .ok epoch d)
    (closing : observeUnit ctl unit d = .ok last t)
    (crossed : last ≠ some ⟨bound.invocation, bound.cgroup⟩) :
    attachPinned ctl root unit invocation stat s = .ok none t := by
  have step {α β : Type} (x : OptionT IO α) (k : α → OptionT IO β) {a : α} {s m : World}
      (hx : x.run s = .ok (some a) m) : (x >>= k).run s = (k a).run m :=
    EIO.bind_of_ok _ hx
  unfold attachPinned
  rw [step _ _ (by
    simp only [guard, configured, Bool.not_false, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact EIO.pure_eq (some ()) s)]
  rw [step _ _ (by exact opening : (OptionT.mk (attach ctl root unit (some invocation))).run s = .ok (some bound) a)]
  rw [step _ _ (OptionT.lift_some_iff.mpr before)]
  have missing : (!(stat.isSome && epoch.isNone)) = true := by
    cases stat <;> cases epoch <;> simp_all
  rw [step _ _ (by
    simp only [guard, missing, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact EIO.pure_eq (some ()) b)]
  rw [step _ _ (OptionT.lift_some_iff.mpr opened)]
  have check : (do return (← directoryEpoch stat (root / bound.cgroup)) == epoch : IO Bool) c =
      .ok true d := by
    erw [EIO.bind_of_ok _ after]
    rw [beq_self_eq_true]
    exact EIO.pure_eq true d
  rw [step _ _ (OptionT.lift_some_iff.mpr check)]
  rw [step _ _ (by
    simp only [guard, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact EIO.pure_eq (some ()) d)]
  rw [step _ _ (OptionT.lift_some_iff.mpr closing)]
  simp only [guard, beq_iff_eq, crossed, ↓reduceIte]
  change ((pure none : IO (Option Unit)) >>= _) t = .ok none t
  rw [EIO.bind_of_ok _ (EIO.pure_eq none t)]
  exact EIO.pure_eq none t

end

end Hydra.Usage.SystemdTelemetry
