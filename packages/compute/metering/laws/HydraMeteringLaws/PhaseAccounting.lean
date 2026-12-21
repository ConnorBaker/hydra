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

/-- After attribution validation, a positive sampling budget admits an initial read.
If it fails, returns nothing or reports another incarnation, collection returns
no profile at that read's final state, for any choice of wait action. -/
public theorem collect_first_unavailable (source : Source) (limit : Nat) (wait : IO Unit)
    {s t : World} (positive : 0 < limit)
    (valid : validateAttribution source.execution source.incarnation source.worker
      source.workKey (some source.scope) = .ok ())
    (lost : source.read s = .ok none t ∨ (∃ e, source.read s = .error e t) ∨
      ∃ r, source.read s = .ok (some r) t ∧ r.incarnation ≠ source.incarnation) :
    collect source limit wait s = .ok ⟨none, .sourceUnavailable⟩ t := by
  have bound : source.readBound s = .ok none t := by
    apply Triple.ok_of
    unfold Source.readBound
    vcgen
    all_goals rcases lost with absent | ⟨e, failed⟩ | ⟨r, changed, ne⟩ <;> grind
  simp only [collect, beq_iff_eq, Nat.ne_of_gt positive, ↓reduceIte, valid]
  rw [EIO.bind_of_ok _ bound]
  exact Triple.ok_of (Triple.pure _ fun _ h => by subst h; exact ⟨rfl, rfl⟩)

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

/-- A full reading series can be interpreted exactly when the clock
strictly advances within one incarnation. CPU availability is independent. -/
public theorem exists_chain_iff (a : Reading) (rest : List Reading) :
    (∃ ps z, Chain a rest ps z) ↔
      (a :: rest).IsChain (fun x y => x.incarnation = y.incarnation ∧ x.clockUsec < y.clockUsec) := by
  constructor
  · rintro ⟨_, _, chain⟩; exact chain.comparable
  · induction rest generalizing a with
    | nil => exact fun _ => ⟨[], a, .nil _⟩
    | cons b rest ih =>
      intro ordered
      obtain ⟨⟨same, later⟩, valid⟩ := List.isChain_cons_cons.mp ordered
      obtain ⟨ps, z, suffix⟩ := ih b valid
      have produced : ∃ point, interval a b = some point := by simp [interval, same, later, guard]
      obtain ⟨point, step⟩ := produced
      exact ⟨point :: ps, z, .cons step suffix⟩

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

/-- For a complete nonempty chain, the list total agrees with the CPU
delta of a meter trajectory matching its endpoints. The sampled points
cannot establish the meter's behavior between observations. -/
public theorem Chain.cpu_delta (chain : Chain first tail points last)
    (nonempty : points ≠ []) (monotone : (first :: tail).IsChain Advances)
    (meter : Nat → Option Nat) (start : meter first.clockUsec = first.cpuUsec)
    (stop : meter last.clockUsec = last.cpuUsec) :
    cpuTotal points = EvaluationCost.cpuDelta meter first.clockUsec last.clockUsec := by
  have initial : ∃ n, first.cpuUsec = some n := by
    cases chain with
    | nil => contradiction
    | cons _ _ =>
      obtain ⟨⟨n, _, ha, _⟩, _⟩ := List.isChain_cons_cons.mp monotone
      exact ⟨n, ha⟩
  obtain ⟨n, ha⟩ := initial
  obtain ⟨used, hb⟩ := chain.counter_order monotone ha
  rw [(chain.cpu_exact used).mpr ⟨nonempty, monotone, n, ha, hb⟩]
  symm
  have elapsed := chain.elapsed
  exact (EvaluationCost.cpuDelta_eq_some_iff ..).mpr
    ⟨by omega, n, n + used, start.trans ha, stop.trans hb, by omega, by omega⟩

/-- Concatenating two measured segments sums their charges. A missing
charge in either nonempty segment propagates to the whole. -/
public theorem cpuTotal_append {left right : List Point} (hl : left ≠ []) (hr : right ≠ []) :
    cpuTotal (left ++ right) = (do
      let a ← cpuTotal left
      let b ← cpuTotal right
      return a + b) := by
  have nonempty {ps : List Point} (h : ps ≠ []) : cpuTotal ps = charges ps := by
    cases ps with
    | nil => contradiction
    | cons => rfl
  rw [nonempty (by simp [hl] : left ++ right ≠ []), nonempty hl, nonempty hr]
  unfold charges
  rw [List.mapM_append]
  cases left.mapM Point.cpuUsec <;> cases right.mapM Point.cpuUsec <;> simp

/-- An unavailable reading or a counter reset between adjacent samples
prevents a complete CPU sum, even when elapsed time is known. -/
public theorem Chain.cpu_gap (chain : Chain first tail points last)
    (gap : ¬ (first :: tail).IsChain Advances) : cpuTotal points = none := by
  cases measured : cpuTotal points with
  | none => rfl
  | some n => exact (gap ((chain.cpu_exact n).mp measured).2.1).elim

/-- Two readings of three CPU microseconds yield a measured zero. With
identical outer readings of three and five, a middle value of three
justifies two in total. A gap or a reset to two precludes that total. -/
public theorem gap_not_zero :
    let read := fun t cpu => Reading.mk "sample" t cpu none none
    let point := fun cpu => Point.mk 1 cpu none none
    let sample := fun middle x y =>
      Chain (read 0 (some 3)) [read 1 middle, read 2 (some 5)] [point x, point y] (read 2 (some 5))
    sample (some 3) (some 0) (some 2) ∧
    sample none none none ∧
    sample (some 2) none (some 3) ∧
    cpuTotal [point (some 0)] = some 0 ∧
    cpuTotal [point (some 0), point (some 2)] = some 2 ∧
    cpuTotal [point none, point none] = none ∧
    cpuTotal [point none, point (some 3)] = none :=
  ⟨.cons rfl (.cons rfl (.nil _)), .cons rfl (.cons rfl (.nil _)),
    .cons rfl (.cons rfl (.nil _)), rfl, rfl, rfl, rfl⟩

/-- Matching timestamps alone cannot justify an append. A segment ending
at five and one starting at four would charge four between three and six.
No intervening readings can validate that sum with these endpoints. -/
public theorem unequal_boundary :
    let read := fun t cpu => Reading.mk "sample" t (some cpu) none none
    let p := Point.mk 1 (some 2) none none
    Chain (read 0 3) [read 1 5] [p] (read 1 5) ∧
    Chain (read 1 4) [read 2 6] [p] (read 2 6) ∧
    cpuTotal [p, p] = some 4 ∧
    ¬ ∃ middle, Chain (read 0 3) middle [p, p] (read 2 6) := by
  intro read p
  refine ⟨.cons rfl (.nil _), .cons rfl (.nil _), rfl, ?_⟩
  rintro ⟨_, chain⟩
  obtain ⟨_, _, initial, h, k⟩ := (chain.cpu_exact 4).mp rfl
  change some 3 = some initial at h
  change some 6 = some (initial + 4) at k
  have start := Option.some.inj h
  have stop := Option.some.inj k
  omega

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

/-- A recording for the original physical occurrence cannot pay for
its retry, even under the same work key, attempt name and clock. -/
public theorem RetainedProfile.retry_mismatch (profile : RetainedProfile)
    (scope : Scope) (clock : Clock) (retry : Execution) (kind : Kind) (worker workKey : String)
    (fresh : retry.occurrence ≠ profile.execution.occurrence) :
    profile.cpuFor scope clock retry kind worker workKey = none := by
  have different : profile.execution ≠ retry := fun h => fresh (congrArg Execution.occurrence h.symm)
  cases valid : profile.validate <;> simp [cpuFor, valid, different]

end Hydra.Usage.PhaseProfile
