module

public import HydraElasticity.WarmPool.Pressure
public import HydraElasticity.WarmPool.Pressure.Observe
public import HydraElasticityLaws.Protocol.WarmPool
public import HydraElasticitySession.Protocol.WarmPool
public import HydraFoundationProof.WP
import all HydraElasticityLaws.Protocol.WarmPool
import all HydraElasticity.WarmPool
import all HydraElasticity.WarmPool.Pressure.Observe

/-! Positive pressure changes the target for a single controller turn and can
support early activation of a standby. The UTC mapping, population identity and
source demand observation are adapter obligations. -/

namespace Hydra.Controller.WarmPool.Pressure

open Hydra.Controller.Planning Hydra.WP Std.WP

/-- Caller-visible evidence for requesting one additional warm replica.
Age includes both the measured duration and delay to the cut. -/
public def Accepted (rule : Rule) (worker : Worker) (source : Demand)
    (pair : Baseline.Pair) (cutMs seen value : Nat) : Prop :=
  worker.claimant = rule.standby ∧ rule.source ≠ rule.standby ∧
  identified pair.meter ∧ pair.first.incarnation = pair.meter.incarnation ∧
  0 < rule.minIntervalUsec ∧ pair.first.clockUsec + rule.minIntervalUsec ≤ pair.last.clockUsec ∧
  seen < pair.last.clockUsec ∧ pair.meter = rule.meter.expected ∧ pair.lastAtMs ≤ cutMs ∧
  pair.last.clockUsec - pair.first.clockUsec + (cutMs - pair.lastAtMs) * 1000 ≤ rule.meter.maxAgeUsec ∧
  (cutMs - pair.lastAtMs) * 1000 ≤ rule.meter.persistUsec ∧
  rate pair = some value ∧ source.charged ∧ 0 < rule.cpuMilli ∧ rule.cpuMilli ≤ value

/-- Exact request criterion, including the independent source charge and
both UTC windows. Any replay at or below the watermark is ineligible. -/
public theorem accepted_iff (rule : Rule) (worker : Worker) (source : Demand)
    (pair : Baseline.Pair) (cutMs seen value : Nat) :
    (evaluate rule worker source pair cutMs seen).2 = some value ↔
      Accepted rule worker source pair cutMs seen value := by
  constructor
  · intro ok
    unfold evaluate at ok
    dsimp only at ok
    split at ok
    · contradiction
    rename_i b bound
    split at ok
    · rename_i guards
      obtain ⟨a, c, d, e, f, g, h, i, j⟩ := guards
      obtain ⟨meter, past, age, delay⟩ :=
        (Baseline.bindAt_window_iff cutMs 0 rule.meter pair (by omega)).mp ⟨b, bound, i, j⟩
      rw [Nat.add_zero] at delay
      split at ok
      · contradiction
      rename_i measured reading
      split at ok
      · cases ok; exact ⟨a,c,d,e,f,g,h,meter,past,age,delay,reading,‹_›⟩
      · contradiction
    · contradiction
  · rintro ⟨a,c,d,e,f,g,h,meter,past,age,delay,reading,positive⟩
    obtain ⟨b, bound, i, j⟩ :=
      (Baseline.bindAt_window_iff cutMs 0 rule.meter pair (by omega)).mpr
        ⟨meter, past, age, by rw [Nat.add_zero]; exact delay⟩
    rw [Nat.add_zero] at j
    simp [evaluate, bound, a, c, d, e, f, g, h, i, j, reading, positive.1, positive.2.1, positive.2.2]

/-- Either no usable sample was consumed or the elapsed watermark
advanced to this sample's end. -/
public theorem consumed (rule : Rule) (worker : Worker) (source : Demand)
    (pair : Baseline.Pair) (cutMs seen : Nat) :
    let result := evaluate rule worker source pair cutMs seen
    result = (seen, none) ∨
      seen < result.1 ∧ result.1 = pair.last.clockUsec := by
  unfold evaluate
  dsimp only
  split
  · exact .inl rfl
  split
  · rename_i guards
    split
    · exact .inl rfl
    · exact .inr ⟨guards.2.2.2.2.2.2.1, rfl⟩
  · exact .inl rfl

/-- Forgetting the watermark can repeat any accepted fresh signal.
Retaining it excludes this pair at every later cut, even with new demand. -/
public theorem replay {rule : Rule} {worker : Worker} {source : Demand}
    {pair : Baseline.Pair} {cutMs seen value : Nat}
    (ok : (evaluate rule worker source pair cutMs seen).2 = some value) :
    (evaluate rule worker source pair cutMs 0).2 = some value ∧
    ∀ next cut, (evaluate rule worker next pair cut
      (evaluate rule worker source pair cutMs seen).1).2 = none := by
  rcases consumed rule worker source pair cutMs seen with skip | ⟨_, endTime⟩
  · rw [skip] at ok; contradiction
  constructor
  · rw [accepted_iff] at ok ⊢
    obtain ⟨a,b,c,d,e,f,g,rest⟩ := ok
    exact ⟨a,b,c,d,e,f,Nat.zero_lt_of_lt g,rest⟩
  · intro next cut
    rw [endTime]
    cases h : (evaluate rule worker next pair cut pair.last.clockUsec).2 with
    | none => rfl
    | some v =>
      obtain ⟨_,_,_,_,_,_,lt,_⟩ := (accepted_iff ..).mp h
      exact (Nat.lt_irrefl _ lt).elim

section
set_option experimental.vcgen true

variable {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {worker : Worker} {since idle : Option Idle}
  {action : Action} {s t : World}

/-- A positive hint cannot contract. Every normal return discards old
idle evidence, even on a warm worker that requires no writes. -/
public theorem warm {v : Nat}
    (ok : reconcile ledger provider graceMs clock (effective worker (some v)) since s =
      .ok (idle, action) t) :
    idle = none ∧ (action = .running ∨ action = .warming ∨ action = .activated) := by
  apply Triple.of_ok ok
  unfold reconcile activate
  vcgen
  all_goals try (simp_all [effective]; done)
  split at * <;> simp_all

/-- Keep the exact original controller invariant across changing hints.
A successful pressure turn starts a new history for the same worker. -/
public theorem carries {signal : Option Nat} {past : List World}
    (prior : Carries ledger provider graceMs clock worker past since)
    (ok : reconcile ledger provider graceMs clock (effective worker signal) since s =
      .ok (idle, action) t) :
    Carries ledger provider graceMs clock worker (if signal.isSome then [] else s :: past) idle := by
  cases signal with
  | none => rw [show effective worker none = worker by simp [effective]] at ok; exact .step prior ok
  | some v => rw [(warm ok).1]; exact .reset

end

end Hydra.Controller.WarmPool.Pressure

namespace Hydra.Controller.WarmPool

open Pressure Hydra.Protocol.WarmPool Hydra.WP Std.WP

variable {worker : Worker} {ledger : Ledger} {provider : Provider} {graceMs : Nat}
  {clock : IO Nat} {since idle : Option Idle} {s u t : World}
  {input : IO (Option Planning.Baseline.Pair)} {rule : Rule} {started : Option Nat} {seen mark value : Nat}

section
set_option experimental.vcgen true

/-- The reader supplied a post-start meter pair, observed the configured source
and took its UTC cut, in that order. -/
public def Sampled (ledger : Ledger) (input : IO (Option Planning.Baseline.Pair))
    (rule : Rule) (start : Nat) (pair : Planning.Baseline.Pair)
    (source : Demand) (cut : Nat) (s t : World) : Prop :=
  ∃ a b, input s = .ok (some pair) a ∧ start < pair.lastAtMs ∧
    ledger.observe rule.source a = .ok source b ∧ utcMs b = .ok (some cut) t

end

end Hydra.Controller.WarmPool
