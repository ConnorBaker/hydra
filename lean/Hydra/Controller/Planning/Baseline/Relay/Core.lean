module

public import Hydra.Controller.WarmPool.Pressure

/-! A relay preserves the meter's original timestamps. Its retained file
is also the replay boundary for subsequent reads, even after expiry. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Hydra.Controller.WarmPool

/-- A usable CPU interval for the configured population. Zero is a reading. -/
@[expose] public def compatible (policy : Policy) (pair : Pair) : Bool :=
  pair.meter == policy.expected && Pressure.identified pair.meter &&
    pair.first.incarnation == pair.meter.incarnation && (Pressure.rate pair).isSome

/-- Compare the two observed cumulative counters in elapsed-clock order.
Reports may overlap. A shared timestamp must identify the same count. -/
public def consistentCpu (a b : Hydra.Usage.PhaseSampler.Reading) : Bool :=
  match a.cpuUsec, b.cpuUsec with
  | some x, some y =>
    decide (a.clockUsec ≤ b.clockUsec → x ≤ y) &&
    decide (b.clockUsec ≤ a.clockUsec → y ≤ x)
  | _, _ => false

/-- Check both endpoints against the publication cut. The previous report
need not be fresh. A newer wall-clock stamp cannot revive an elapsed reading. -/
@[expose] public def accepts (policy : Policy) (previous : Option Pair)
    (pair : Pair) (cutMs : Nat) : Bool :=
  match bindAt cutMs policy pair with
  | none => false
  | some binding =>
    compatible policy pair &&
      binding.cutUsec ≤ pair.first.clockUsec + binding.maxAgeUsec &&
      binding.cutUsec ≤ pair.last.clockUsec + binding.persistUsec &&
      previous.all fun old =>
        ([old.first, old.last].all fun a =>
          [pair.first, pair.last].all fun b => consistentCpu a b) &&
        (old.meter == pair.meter && old.last.clockUsec < pair.last.clockUsec &&
          old.lastAtMs ≤ pair.lastAtMs)

/-- Every endpoint of the newly admitted pair agrees with each endpoint
of the retained pair. No assumption about the order of the starts is needed. -/
public theorem accepted_counters {policy : Policy} {old pair : Pair} {cutMs : Nat}
    (accepted : accepts policy (some old) pair cutMs = true)
    {a b : Hydra.Usage.PhaseSampler.Reading} (prior : a ∈ [old.first, old.last])
    (current : b ∈ [pair.first, pair.last]) :
    ∃ x y, a.cpuUsec = some x ∧ b.cpuUsec = some y ∧
      (a.clockUsec ≤ b.clockUsec → x ≤ y) ∧ (b.clockUsec ≤ a.clockUsec → y ≤ x) := by
  unfold accepts at accepted
  split at accepted
  · contradiction
  simp only [Option.all, Bool.and_eq_true, List.all_eq_true] at accepted
  have agree := accepted.2.1 a prior b current
  unfold consistentCpu at agree
  split at agree
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at agree
    exact ⟨_, _, by assumption, by assumption, agree⟩
  · contradiction

end Hydra.Controller.Planning.Baseline.Relay
