module

public import HydraPlanningLaws.Forecast.PhaseCollection
import all HydraPlanningLaws.Forecast.PhaseCollection
import all HydraMetering.PhaseRecording
import all HydraMetering.PhaseAccounting
import HydraFoundationProof.WP
public import HydraMeteringLaws.PhaseAccounting

/-! Recover the measured interval of a launch-relative recording. -/

namespace Hydra.Usage.PhaseAccounting

open PhaseSampler PhaseProfile PhaseRecording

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
  all_goals assumption

end

/-- The recording wrapper tracks the first offset after reading the meter.
Its bookkeeping may change the world token but cannot invent a reading. -/
public def Recorded (source : Source) (event limit : Nat) (wait : IO Unit)
    (recording : Recording) (first : Reading) (tail : List Reading) (last : Reading) : Prop :=
  ∃ read s t,
    Collected { source with read } limit wait s t recording.profile recording.stopped first tail last ∧
    ∀ u r v, read u = .ok (some r) v →
      event ≤ r.clockUsec ∧ ∃ w, source.read u = .ok (some r) w

/-- A successful recording contains exactly the accepted sampler intervals.
Every accepted reading came from the original source at or after the event. -/
public theorem recorded {source : Source} {ref : Reference} {event limit : Nat}
    {wait : IO Unit} {recording : Recording} {s t : Token}
    (ok : collectFrom source ref event limit wait s = .ok (some recording) t) :
    ∃ first tail last, Recorded source event limit wait recording first tail last := by
  unfold collectFrom at ok
  split at ok
  case isFalse => cases (eio_pure_ok ok).1
  obtain ⟨_, _, _, ok⟩ := io_bind_ok.mp ok
  obtain ⟨⟨_ | p, stop⟩, _, sampled, ok⟩ := io_bind_ok.mp ok
  · cases (eio_pure_ok ok).1
  obtain ⟨_ | delay, _, _, ok⟩ := io_bind_ok.mp ok
  · cases (eio_pure_ok ok).1
  obtain ⟨ho, rfl⟩ := eio_pure_ok ok
  cases ho
  obtain ⟨first, tail, last, run⟩ := collected sampled
  refine ⟨first, tail, last, _, _, _, run, ?_⟩
  intro u r v got
  obtain ⟨_ | x, w, actual, rest⟩ := io_bind_ok.mp got
  · cases (eio_pure_ok rest).1
  dsimp only at rest
  split at rest
  · cases (eio_pure_ok rest).1
  rename_i later
  have same : x = r := by
    obtain ⟨_, _, _, done⟩ := io_bind_ok.mp rest
    split at done
    · obtain ⟨_, _, _, final⟩ := io_bind_ok.mp done
      exact Option.some.inj (eio_pure_ok final).1
    · exact Option.some.inj (eio_pure_ok done).1
  exact ⟨same ▸ Nat.le_of_not_gt later, w, same ▸ actual⟩

/-- Splitting the points anywhere between two observed intervals gives
two known charges whose sum is the same measured increase. -/
public theorem split_total {points : List Point} {used : Nat}
    (total : cpuTotal points = some used) {left right : List Point}
    (split : points = left ++ right) (l : left ≠ []) (r : right ≠ []) :
    ∃ a b, cpuTotal left = some a ∧ cpuTotal right = some b ∧ used = a + b := by
  rw [split, cpuTotal_append l r] at total
  cases x : cpuTotal left <;> cases y : cpuTotal right <;> simp_all

private theorem known {ps : Array Point} (nonempty : ps.toList ≠ [])
    (present : ps.all (·.cpuUsec.isSome) = true) :
    ∃ used, cpuTotal ps.toList = some used := by
  obtain ⟨ns, eq⟩ := List.exists_mapM_eq_some_iff.mpr
    (show ∀ p ∈ ps.toList, ∃ n, p.cpuUsec = some n from by
      intro p mem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      simpa [Option.isSome_iff_exists] using
        Array.all_eq_true.mp present i (by simpa using hi))
  refine ⟨ns.sum, ?_⟩
  cases h : ps.toList with
  | nil => contradiction
  | cons point rest =>
    rw [h] at eq
    simp [cpuTotal, charges, eq]

private theorem Chain.last_mem {first tail points last}
    (chain : Chain first tail points last) : last ∈ first :: tail := by
  induction chain with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The retained charge for this source is the difference between two
actual counter reads. No readings outside this bounded window are charged. -/
public theorem Recorded.cpu {source : Source} {event limit : Nat} {wait : IO Unit}
    {recording : Recording} {first tail last}
    (run : Recorded source event limit wait recording first tail last)
    (present : recording.profile.points.all (·.cpuUsec.isSome) = true) :
    Chain first tail recording.profile.points.toList last ∧
    (∀ r ∈ first :: tail, event ≤ r.clockUsec ∧ ∃ u v, source.read u = .ok (some r) v) ∧
    (∃ u v, source.read u = .ok (some last) v) ∧
    ∃ start used, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) ∧
      (first :: tail).IsChain Advances ∧
      recording.profile.cpuFor source.scope source.clock source.execution source.kind
        source.worker source.workKey = some used ∧
      cpuTotal recording.profile.points.toList = some used := by
  obtain ⟨read, s, t, collected, raw⟩ := run
  have ⟨_, nonempty, chain, _, _, _, _, initial, polls, _⟩ := collected
  have reads : ∀ r ∈ first :: tail, event ≤ r.clockUsec ∧ ∃ u v, source.read u = .ok (some r) v := by
    intro r member
    obtain ⟨a, b, got⟩ : ∃ a b, read a = .ok (some r) b := by
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨_, _, initial⟩
      obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp later
      obtain ⟨u, v, result, _⟩ := polls.endpoint found
      exact ⟨u, v, result⟩
    obtain ⟨bound, c, hit⟩ := raw a r b got
    exact ⟨bound, a, c, hit⟩
  obtain ⟨used, total⟩ := known nonempty present
  obtain ⟨_, advances, start, low, high⟩ := (chain.cpu_exact used).mp total
  exact ⟨chain, reads, (reads last chain.last_mem).2, start, used, low, high, advances,
    (collected.charge used).mpr ⟨advances, start, low, high⟩, total⟩

end Hydra.Usage.PhaseAccounting
