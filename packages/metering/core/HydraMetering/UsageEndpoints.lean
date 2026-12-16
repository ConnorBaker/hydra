module

public import HydraMetering.UsageCommit
import all HydraMetering.Attribution

/-! The segment interval is independent of the delivery schedule.
Corrections can change its observed profile, never the interval itself. -/

namespace Hydra.UsageWindow.CpuHistory

open Hydra.Usage Hydra.Usage.PhaseSampler

/-- The sampler produced the retained points on the specified interval.
Only the two endpoint counters must match the independent trajectory. -/
public def Endpoints (p : PhaseProfile.RetainedProfile) (start stop : Nat)
    (counter : Nat → Option Nat) : Prop :=
  ∃ first tail last, PhaseAccounting.Chain first tail p.points.toList last ∧
    first.clockUsec = start ∧ last.clockUsec = stop ∧
    counter start = first.cpuUsec ∧ counter stop = last.cpuUsec

variable {Key Owner : Type} (h : CpuHistory Key Owner)

/-- A successful charge on these readings is precisely the independently
observed CPU increase over the original interval. -/
public theorem meter_delta {cut : CpuCut Key} {k : Key} {n start stop : Nat}
    {counter : Nat → Option Nat}
    (metered : h.meter cut k = some n)
    (bound : ∀ p, h.profile cut.revision k = some p → Endpoints p start stop counter) :
    EvaluationCost.cpuDelta counter start stop = some n := by
  obtain ⟨p, read, _, _, cpu⟩ := (h.meter_eq_some_iff ..).mp metered
  obtain ⟨first, tail, last, chain, rfl, rfl, a, b⟩ := bound p read
  obtain ⟨_, _, _, _, _, _, _, nonempty, good, delta⟩ :=
    (p.cpuFor_eq_some_iff _ _ _ _ _ _ chain n).mp cpu
  rw [← chain.cpu_delta nonempty good counter a b]
  exact (chain.cpu_exact n).mpr ⟨nonempty, good, delta⟩

/-- Establish the live-reading premise of conservation without assuming
the billed amount. Each physical segment must explain its counter increase. -/
public theorem agrees_of_endpoints [DecidableEq Key] {cut : CpuCut Key}
    {Atom : Type} {scope : Key → Finset Atom} {cost : Atom → Nat}
    (start stop : Key → Nat) (counter : Key → Nat → Option Nat)
    (bound : ∀ k ∈ h.live cut, ∀ p, h.profile cut.revision k = some p →
      Endpoints p (start k) (stop k) (counter k))
    (physical : ∀ k ∈ h.live cut, EvaluationCost.cpuDelta (counter k) (start k) (stop k) =
      some (∑ a ∈ scope k, cost a)) :
    Agrees (h.live cut) scope (h.meter cut) cost := by
  intro k live n metered
  exact Option.some.inj ((physical k live).symm.trans (h.meter_delta metered (bound k live)))

end Hydra.UsageWindow.CpuHistory
