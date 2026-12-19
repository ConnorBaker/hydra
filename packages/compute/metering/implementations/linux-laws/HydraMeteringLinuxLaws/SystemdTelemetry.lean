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

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem eio_pure_ok {α : Type} (a : α) (s : Token) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ h => by subst h; exact ⟨rfl, rfl⟩)

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  refine ⟨fun ok => ?_, fun ⟨a, u, hx, hf⟩ => by rw [EIO.bind_of_ok _ hx, hf]⟩
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem optionT_bind_some {α β : Type} {x : OptionT IO α} {k : α → OptionT IO β}
    {v : β} {s t : Token}
    (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := eio_bind_ok.mp ok
  cases res with
  | none =>
    change (pure none : IO (Option β)) m = .ok (some v) t at hk
    rw [eio_pure_ok] at hk
    cases hk
  | some a => exact ⟨a, m, hx, hk⟩

private theorem optionT_lift_some {α : Type} {x : IO α} {a : α} {s t : Token}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, m, hx, hp⟩ := eio_bind_ok.mp ok
  change (pure (some val) : IO (Option α)) m = .ok (some a) t at hp
  rw [eio_pure_ok] at hp
  obtain ⟨hval, hm⟩ := EST.Out.ok.inj hp
  obtain rfl := Option.some.inj hval
  subst hm
  exact hx

private theorem optionT_guard_some {p : Prop} [Decidable p] {s t : Token}
    (ok : (guard p : OptionT IO Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    change (pure (some ()) : IO (Option Unit)) s = .ok (some ()) t at ok
    rw [eio_pure_ok] at ok
    obtain ⟨_, hst⟩ := EST.Out.ok.inj ok
    exact ⟨hp, hst⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    change (pure none : IO (Option Unit)) s = .ok (some ()) t at ok
    rw [eio_pure_ok] at ok
    cases ok

private theorem optionT_bind_of_some {α β : Type} (x : OptionT IO α) (k : α → OptionT IO β)
    {a : α} {s m : Token} (hx : x.run s = .ok (some a) m) :
    (x >>= k).run s = (k a).run m :=
  EIO.bind_of_ok _ hx

private theorem optionT_lift_of_ok {α : Type} {x : IO α} {a : α} {s t : Token}
    (h : x s = .ok a t) : (OptionT.lift x).run s = .ok (some a) t := by
  change (x >>= fun y => pure (some y)) s = .ok (some a) t
  rw [EIO.bind_of_ok _ h, eio_pure_ok]

private theorem initial {ctl root unit invocation meter} {s t : Token}
    (ok : attach ctl root unit (some invocation) s = .ok (some meter) t) :
    meter.unit = unit ∧ meter.invocation = invocation ∧
    observeUnit ctl unit s = .ok (some ⟨invocation, meter.cgroup⟩) t := by
  unfold attach at ok
  split at ok
  · obtain ⟨attached, u, first, rest⟩ := optionT_bind_some ok
    obtain ⟨_, m1, hguard, rest⟩ := optionT_bind_some rest
    obtain ⟨same, rfl⟩ := optionT_guard_some hguard
    change (pure (some _) : IO _) u = .ok (some meter) t at rest
    rw [eio_pure_ok] at rest
    obtain ⟨hmet, rfl⟩ := EST.Out.ok.inj rest
    obtain rfl := Option.some.inj hmet
    simp only [Option.all_some, beq_iff_eq] at same
    exact ⟨rfl, same.symm, by rw [same]; exact first⟩
  · apply Triple.of_ok ok
    vcgen

/-- A returned attachment has two matching manager observations around
the actual counter opens. When configured, both directory checks also
returned its recorded epoch. No claim is made about intervening changes. -/
public theorem pinned {ctl root unit invocation stat meter} {s t : Token}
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
  obtain ⟨_, _, hguard0, ok⟩ := optionT_bind_some ok
  obtain ⟨_, rfl⟩ := optionT_guard_some hguard0
  obtain ⟨bound, a, seen, rest⟩ := optionT_bind_some ok
  obtain ⟨named, rfl, opening⟩ := initial seen
  obtain ⟨epoch, b, before, rest⟩ := optionT_bind_some rest
  have hbefore := optionT_lift_some before
  obtain ⟨_, _, hpres, rest⟩ := optionT_bind_some rest
  obtain ⟨present, rfl⟩ := optionT_guard_some hpres
  obtain ⟨counters, c, opened, rest⟩ := optionT_bind_some rest
  have hopened := optionT_lift_some opened
  obtain ⟨same, m1, hsame, rest⟩ := optionT_bind_some rest
  have hsame' := optionT_lift_some hsame
  obtain ⟨again, m2, after, compare⟩ := eio_bind_ok.mp hsame'
  change (pure (again == epoch) : IO Bool) m2 = .ok same m1 at compare
  rw [eio_pure_ok] at compare
  obtain ⟨hcmp, rfl⟩ := EST.Out.ok.inj compare
  obtain ⟨_, _, hguard1, rest⟩ := optionT_bind_some rest
  obtain ⟨unchanged, rfl⟩ := optionT_guard_some hguard1
  obtain ⟨last, u, closed, rest⟩ := optionT_bind_some rest
  have hclosed := optionT_lift_some closed
  obtain ⟨_, _, hguard2, rest⟩ := optionT_bind_some rest
  obtain ⟨equal, rfl⟩ := optionT_guard_some hguard2
  change (pure (some _) : IO _) u = .ok (some meter) t at rest
  rw [eio_pure_ok] at rest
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
    {s a b c d t : Token}
    (configured : stat.any (fun path : System.FilePath => !path.isAbsolute) = false)
    (opening : attach ctl root unit (some invocation) s = .ok (some bound) a)
    (before : directoryEpoch stat (root / bound.cgroup) a = .ok epoch b)
    (present : stat.isSome → epoch.isSome)
    (opened : openCounters (root / bound.cgroup) b = .ok counters c)
    (after : directoryEpoch stat (root / bound.cgroup) c = .ok epoch d)
    (closing : observeUnit ctl unit d = .ok last t)
    (crossed : last ≠ some ⟨bound.invocation, bound.cgroup⟩) :
    attachPinned ctl root unit invocation stat s = .ok none t := by
  unfold attachPinned
  rw [optionT_bind_of_some _ _ (by
    simp only [guard, configured, Bool.not_false, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact eio_pure_ok (some ()) s)]
  rw [optionT_bind_of_some _ _ (by exact opening : (OptionT.mk (attach ctl root unit (some invocation))).run s = .ok (some bound) a)]
  rw [optionT_bind_of_some _ _ (optionT_lift_of_ok before)]
  have missing : (!(stat.isSome && epoch.isNone)) = true := by
    cases stat <;> cases epoch <;> simp_all
  rw [optionT_bind_of_some _ _ (by
    simp only [guard, missing, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact eio_pure_ok (some ()) b)]
  rw [optionT_bind_of_some _ _ (optionT_lift_of_ok opened)]
  have check : (do return (← directoryEpoch stat (root / bound.cgroup)) == epoch : IO Bool) c =
      .ok true d := by
    erw [EIO.bind_of_ok _ after]
    rw [beq_self_eq_true]
    exact eio_pure_ok true d
  rw [optionT_bind_of_some _ _ (optionT_lift_of_ok check)]
  rw [optionT_bind_of_some _ _ (by
    simp only [guard, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact eio_pure_ok (some ()) d)]
  rw [optionT_bind_of_some _ _ (optionT_lift_of_ok closing)]
  simp only [guard, beq_iff_eq, crossed, ↓reduceIte]
  change ((pure none : IO (Option Unit)) >>= _) t = .ok none t
  rw [EIO.bind_of_ok _ (eio_pure_ok none t)]
  exact eio_pure_ok none t

end

end Hydra.Usage.SystemdTelemetry
