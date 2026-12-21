module

public import HydraMetering.PhaseAccounting
public import HydraMetering.PhaseSampler
public import HydraMetering.EvaluationCost
public import Mathlib.Data.List.Chain
public import HydraFoundationProof.WP
import all HydraMetering.PhaseSampler
import all HydraMetering.PhaseAccounting
import HydraMeteringLaws.EvaluationCost

namespace Hydra.Usage.PhaseAccounting

open PhaseSampler PhaseProfile Hydra.WP Std.WP

section
set_option experimental.vcgen true

end

variable {first next last : Reading} {tail : List Reading} {points : List Point}

/-- Concatenating prefixes shares the complete boundary reading. -/
public theorem Chain.append {more : List Reading} {suffix : List Point}
    (left : Chain first tail points next) (right : Chain next more suffix last) :
    Chain first (tail ++ more) (points ++ suffix) last := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

public theorem checked {p : Point} (step : interval first next = some p) :
    first.incarnation = next.incarnation ∧ first.clockUsec < next.clockUsec ∧
    first.clockUsec + p.runningUsec = next.clockUsec ∧
    ∀ n, p.cpuUsec = some n ↔
      ∃ start, first.cpuUsec = some start ∧ next.cpuUsec = some (start + n) := by
  simp [interval, guard] at step
  split at step
  · next h =>
    obtain ⟨same, later⟩ := h
    simp only [Option.bind_some, Option.some.injEq] at step
    subst p
    refine ⟨same, later, Nat.add_sub_of_le later.le, fun n => ?_⟩
    cases first.cpuUsec <;> cases next.cpuUsec <;> simp
    split <;> simp <;> omega
  · contradiction

/-- Elapsed time in the declared clock telescopes even across CPU gaps. -/
public theorem Chain.elapsed (chain : Chain first tail points last) :
    first.clockUsec + (points.map Point.runningUsec).sum = last.clockUsec := by
  induction chain with
  | nil => simp
  | cons step _ ih =>
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc, (checked step).2.2.1, ih]

/-- Every accepted step advances time in the original incarnation.
This does not detect a provider reusing an identity. -/
public theorem Chain.comparable (chain : Chain first tail points last) :
    (first :: tail).IsChain (fun a b => a.incarnation = b.incarnation ∧ a.clockUsec < b.clockUsec) := by
  induction chain with
  | nil => exact List.isChain_singleton _
  | cons step _ ih => exact List.isChain_cons_cons.mpr ⟨⟨(checked step).1, (checked step).2.1⟩, ih⟩

private theorem charges_cons {p : Point} {n : Nat} :
    charges (p :: points) = some n ↔
      ∃ x y, p.cpuUsec = some x ∧ charges points = some y ∧ x + y = n := by
  unfold charges
  rw [List.mapM_cons]
  cases p.cpuUsec <;> cases points.mapM Point.cpuUsec <;> simp

private theorem Chain.counter_order (chain : Chain first tail points last)
    (monotone : (first :: tail).IsChain Advances) {start : Nat}
    (known : first.cpuUsec = some start) : ∃ n, last.cpuUsec = some (start + n) := by
  induction chain generalizing start with
  | nil => exact ⟨0, known⟩
  | cons _ _ ih =>
    obtain ⟨⟨initial, x, ha, hb⟩, rest⟩ := List.isChain_cons_cons.mp monotone
    have eq := Option.some.inj (ha.symm.trans known)
    subst initial
    obtain ⟨y, hy⟩ := ih rest hb
    exact ⟨x + y, by rwa [← Nat.add_assoc]⟩

private theorem Chain.charges_exact (chain : Chain first tail points last)
    {start n : Nat} (available : first.cpuUsec = some start) :
    charges points = some n ↔
      (first :: tail).IsChain Advances ∧ last.cpuUsec = some (start + n) := by
  induction chain generalizing start n with
  | nil => simp [charges, available, eq_comm]
  | @cons a b c rest p ps step suffix ih =>
    rw [charges_cons, List.isChain_cons_cons]
    constructor
    · rintro ⟨x, y, reported, summed, rfl⟩
      obtain ⟨initial, ha, hb⟩ := ((checked step).2.2.2 x).mp reported
      have eq := Option.some.inj (ha.symm.trans available)
      subst initial
      obtain ⟨valid, final⟩ := (ih hb).mp summed
      exact ⟨⟨⟨start, x, available, hb⟩, valid⟩, by rwa [← Nat.add_assoc]⟩
    · rintro ⟨⟨⟨initial, x, ha, hb⟩, valid⟩, final⟩
      have eq := Option.some.inj (ha.symm.trans available)
      subst initial
      obtain ⟨y, hy⟩ := suffix.counter_order valid hb
      have eq := Option.some.inj (hy.symm.trans final)
      rw [Nat.add_assoc] at eq
      exact ⟨x, y, ((checked step).2.2.2 x).mpr ⟨start, available, hb⟩,
        (ih hb).mpr ⟨valid, hy⟩, Nat.add_left_cancel eq⟩

/-- Exactly the nonempty series with an unbroken sequence of known,
nondecreasing counters admit a total. The total is their endpoint increase. -/
public theorem Chain.cpu_exact (chain : Chain first tail points last) (n : Nat) :
    cpuTotal points = some n ↔ points ≠ [] ∧ (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) := by
  cases chain with
  | nil => simp [cpuTotal]
  | cons step suffix =>
    have chain := Chain.cons step suffix
    constructor
    · intro total
      obtain ⟨x, _, reported, _⟩ := charges_cons.mp total
      obtain ⟨start, known, _⟩ := ((checked step).2.2.2 x).mp reported
      obtain ⟨valid, final⟩ := (chain.charges_exact known).mp total
      exact ⟨List.cons_ne_nil _ _, valid, start, known, final⟩
    · rintro ⟨_, valid, start, known, final⟩
      exact (chain.charges_exact known).mpr ⟨valid, final⟩

end Hydra.Usage.PhaseAccounting

/-! Read one CPU increment for a provider operation from a retained profile.
The policy requires an exact metadata match. Attribution and population
coverage still depend on evidence from the provider. -/

namespace Hydra.Usage.PhaseProfile

open PhaseAccounting PhaseSampler

/-- A single retained segment supplies a CPU charge only under the requested
scope, clock, occurrence, worker and operation. A delivery key must also
distinguish separate segments of the same occurrence. -/
public def RetainedProfile.cpuFor (profile : RetainedProfile) (scope : Scope) (clock : Clock)
    (execution : Execution) (kind : Kind) (worker workKey : String) : Option Nat :=
  match profile.validate with
  | .error _ => none
  | .ok _ =>
    if profile.scope = some scope ∧ profile.clock = some clock ∧
        profile.execution = execution ∧ profile.kind = kind ∧
        profile.citation.worker = worker ∧ profile.citation.key = workKey then
      cpuTotal profile.points.toList
    else none

/-- For points produced by consecutive sampler readings, the accepted CPU
charge equals the endpoint increase in a nonempty, unbroken counter chain.
Checking metadata cannot establish physical attribution or a shared epoch. -/
public theorem RetainedProfile.cpuFor_eq_some_iff (profile : RetainedProfile)
    (scope : Scope) (clock : Clock) (execution : Execution) (kind : Kind) (worker workKey : String)
    {first last : Reading} {tail : List Reading}
    (chain : Chain first tail profile.points.toList last) (used : Nat) :
    profile.cpuFor scope clock execution kind worker workKey = some used ↔
      profile.validate = .ok () ∧ profile.scope = some scope ∧ profile.clock = some clock ∧
      profile.execution = execution ∧ profile.kind = kind ∧
      profile.citation.worker = worker ∧ profile.citation.key = workKey ∧
      profile.points.toList ≠ [] ∧ (first :: tail).IsChain Advances ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) := by
  cases valid : profile.validate with
  | error => simp [cpuFor, valid]
  | ok =>
    simp only [cpuFor, valid]
    split <;> simp_all [chain.cpu_exact]

end Hydra.Usage.PhaseProfile
