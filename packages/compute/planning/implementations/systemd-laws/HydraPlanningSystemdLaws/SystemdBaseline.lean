module

public import HydraPlanningSystemd.SystemdBaseline
public import HydraPlanning.Planning.Baseline.Json
public import HydraMeteringLinux.SystemdTelemetry
import all HydraMetering.PhaseSampler
import HydraFoundationProof.WP
public import Std.Time
import all HydraPlanningSystemd.SystemdBaseline
public import HydraMeteringLinuxLaws.SystemdTelemetry

namespace Hydra.Controller.Planning.SystemdBaseline

open Hydra.Usage Lean

/-- Calibration delay consumes freshness even when management calls
between the last meter read and export are slow. The endpoint is rounded
down once, after subtracting that delay. -/
public theorem endpointMs_iff (utc mono last ms : Nat) :
    endpointMs utc mono last = some ms ↔
      last ≤ mono ∧ ms * 1000 + (mono - last) ≤ utc ∧
      utc < (ms + 1) * 1000 + (mono - last) := by
  unfold endpointMs
  split <;> simp <;> omega

/-- Exact readings required by the collector after checking the service
and boot identities. A measured zero satisfies either observation. -/
public theorem accepts_iff (allowMemoryOnly : Bool) (first last : PhaseSampler.Reading) :
    accepts allowMemoryOnly first last = true ↔
      first.incarnation = last.incarnation ∧ first.clockUsec < last.clockUsec ∧
        ((∃ a b, first.cpuUsec = some a ∧ last.cpuUsec = some b ∧ a ≤ b) ∨
          (allowMemoryOnly = true ∧ (first.cpuUsec = none ∨ last.cpuUsec = none) ∧
            last.memoryBytes.isSome = true)) := by
  cases h : first.cpuUsec <;> cases k : last.cpuUsec <;>
    simp [accepts, PhaseSampler.interval, h, k, guard, failure]
  all_goals split <;> simp_all <;> grind

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true
open scoped Hydra.WP

private theorem io_bind_ok {ε α β : Type} {x : EIO ε α} {k : α → EIO ε β}
    {s t : Hydra.WP.World} {b : β} :
    (x >>= k) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  constructor
  · intro h
    cases hx : x s with
    | ok a u =>
      rw [Hydra.WP.EIO.bind_of_ok _ hx] at h
      exact ⟨a, u, rfl, h⟩
    | error e u =>
      rw [Hydra.WP.EIO.bind_of_error _ hx] at h
      cases h
  · rintro ⟨a, u, hx, hk⟩
    exact (Hydra.WP.EIO.bind_of_ok _ hx).trans hk

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Hydra.WP.World}
    (h : (Pure.pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Hydra.WP.Triple.of_ok h
  vcgen
  all_goals grind

private theorem eio_throw_ne_ok {ε α : Type} {e : ε} {a : α} {s t : Hydra.WP.World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  apply Hydra.WP.Triple.of_ok h
  vcgen

end

private theorem endpoints {s t : Token} {source : SystemdTelemetry.Attachment}
    {worker : String} {bootId : IO String} {wait : IO Unit} {allow : Bool} {pair : Baseline.Pair}
    (ok : collect source worker bootId wait allow s = .ok pair t) :
    pair.meter.scope = source.scope ∧ pair.meter.incarnation = source.invocation ∧
    pair.meter.worker = worker ∧ accepts allow pair.first pair.last = true ∧
    ∃ a b c d, source.read a = .ok (some pair.first) b ∧ wait b = .ok () c ∧
      source.read c = .ok (some pair.last) d := by
  unfold collect at ok
  obtain ⟨_, _, _, body⟩ := io_bind_ok.mp ok
  split at body
  case isFalse =>
    obtain ⟨_, _, failed, _⟩ := io_bind_ok.mp body
    exact False.elim (eio_throw_ne_ok failed)
  obtain ⟨_, _, first, body⟩ := io_bind_ok.mp body
  split at body <;> try exact False.elim (eio_throw_ne_ok body)
  obtain ⟨_, _, slept, body⟩ := io_bind_ok.mp body
  obtain ⟨_, _, last, body⟩ := io_bind_ok.mp body
  split at body <;> try exact False.elim (eio_throw_ne_ok body)
  rename_i reading
  obtain ⟨utcNow, _, _, body⟩ := io_bind_ok.mp body
  generalize utcNow.toNanosecondsSinceUnixEpoch.val = ns at body
  cases ns <;> dsimp only at body <;> try exact False.elim (eio_throw_ne_ok body)
  rename_i nanos
  obtain ⟨mono, _, _, body⟩ := io_bind_ok.mp body
  generalize endpointMs (nanos / 1000) (mono / 1000) reading.clockUsec = stamp at body
  cases stamp <;> dsimp only at body <;> try exact False.elim (eio_throw_ne_ok body)
  obtain ⟨_, _, _, body⟩ := io_bind_ok.mp body
  split at body
  case isFalse =>
    obtain ⟨_, _, failed, _⟩ := io_bind_ok.mp body
    exact False.elim (eio_throw_ne_ok failed)
  split at body
  case isFalse =>
    split at body <;> obtain ⟨_, _, failed, _⟩ := io_bind_ok.mp body <;>
      exact False.elim (eio_throw_ne_ok failed)
  obtain ⟨hb, rfl⟩ := eio_pure_ok body
  cases hb
  exact ⟨rfl, rfl, rfl, by assumption, _, _, _, _, first, slept, last⟩

/-- A successful pinned pair comes from both reads of this exact attachment,
with the supplied wait in between. Its scope includes the observed epoch and
its worker, boot and meter agree with the independently supplied policy. -/
public theorem Pin.collected {s t : Token} {pin : Pin} {systemctl mount : System.FilePath}
    {unit worker : String} {wait : IO Unit} {allow : Bool} {pair : Baseline.Pair}
    (ok : pin.collect systemctl mount unit worker wait allow s = .ok pair t) :
    pair.meter = pin.expected ∧ pair.meter.worker = worker ∧
    pair.first.incarnation = pin.expected.incarnation ∧
    pair.last.incarnation = pin.expected.incarnation ∧
    accepts allow pair.first pair.last = true ∧
    ∃ source u, SystemdTelemetry.attachPinned systemctl mount unit pin.expected.incarnation
      (some pin.stat) s = .ok (some source) u ∧ source.epoch.isSome = true ∧
      pair.meter.scope = source.scope ∧ pair.meter.incarnation = source.invocation ∧
      (∀ other : SystemdTelemetry.Attachment, source.cgroup = other.cgroup →
        other.scope = pin.expected.scope → source.epoch = other.epoch) ∧
      SystemdBaseline.collect source worker (IO.FS.readFile "/proc/sys/kernel/random/boot_id")
        wait allow u = .ok pair t ∧
      ∃ a b c d, source.read a = .ok (some pair.first) b ∧ wait b = .ok () c ∧
        source.read c = .ok (some pair.last) d := by
  unfold Pin.collect at ok
  obtain ⟨_, _, opened, body⟩ := io_bind_ok.mp ok
  split at body <;> try exact False.elim (eio_throw_ne_ok body)
  split at body
  case isFalse =>
    obtain ⟨_, _, failed, _⟩ := io_bind_ok.mp body
    exact False.elim (eio_throw_ne_ok failed)
  rename_i matched
  obtain ⟨_, _, sampled, body⟩ := io_bind_ok.mp body
  split at body
  case isFalse =>
    obtain ⟨_, _, failed, _⟩ := io_bind_ok.mp body
    exact False.elim (eio_throw_ne_ok failed)
  rename_i same
  obtain ⟨hb, rfl⟩ := eio_pure_ok body
  cases hb
  obtain ⟨scope, invocation, owner, valid, reads⟩ := endpoints sampled
  have continuous := ((accepts_iff ..).mp valid).1
  exact ⟨same.1, owner, same.2, continuous.symm.trans same.2, valid,
    _, _, opened, (by simp at matched; exact matched.1),
    scope, invocation, fun _ path other => SystemdTelemetry.Attachment.epoch_eq path
      (scope.symm.trans ((congrArg (·.scope) same.1).trans other.symm)), sampled, reads⟩

end Hydra.Controller.Planning.SystemdBaseline
