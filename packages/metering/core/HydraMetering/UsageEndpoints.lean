module

public import HydraMetering.UsageCommit
import all HydraMetering.Attribution
import all HydraMetering.UsageCommit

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

/-- Independently retained sampler endpoints on one clock and CPU meter. -/
public structure Span where
  /-- Opening observation, including the absolute counter. -/
  first : Reading
  /-- Closing observation, including the absolute counter. -/
  last : Reading

namespace Span

/-- Lower CPU ordinal. Only used for billing after checking presence. -/
public def lo (s : Span) := s.first.cpuUsec.getD 0

/-- Exclusive upper CPU ordinal. Only used for billing after checking presence. -/
public def hi (s : Span) := s.last.cpuUsec.getD 0

/-- Each ordinal denotes one microsecond charged by this particular counter. -/
public def units (s : Span) := Finset.Ico s.lo s.hi

/-- The meter must be present even for a measured zero. -/
public def Valid (s : Span) (src : Source) : Prop :=
  s.first.incarnation = src.incarnation ∧ s.last.incarnation = src.incarnation ∧
  s.first.clockUsec < s.last.clockUsec ∧
  s.first.cpuUsec.isSome ∧ s.last.cpuUsec.isSome ∧ s.lo ≤ s.hi

/-- Disjoint time intervals ordered in the same direction as their counters. -/
public def Before (s t : Span) : Prop :=
  s.last.clockUsec ≤ t.first.clockUsec ∧ s.hi ≤ t.lo

end Span

/-- Compare the entire observation contract, excluding the IO action. -/
public def SameMeter (a b : Source) : Prop :=
  a.execution = b.execution ∧ a.incarnation = b.incarnation ∧ a.worker = b.worker ∧
  a.workKey = b.workKey ∧ a.scope = b.scope ∧ a.clock = b.clock ∧ a.kind = b.kind

/-- Compare each surviving reading with the committed revision. Check the
outer interval by widths and ordering without enumerating CPU microseconds. -/
public def Covers (cut : CpuCut Key) (src : Source) (bounds : Span) (spans : Key → Span) : Prop :=
  bounds.Valid src ∧
  (∀ k ∈ h.live cut,
    h.meter cut k = some ((spans k).hi - (spans k).lo) ∧
    bounds.lo ≤ (spans k).lo ∧ (spans k).hi ≤ bounds.hi ∧
    (spans k).Valid src ∧ SameMeter (h.source k) src ∧
    bounds.first.clockUsec ≤ (spans k).first.clockUsec ∧
    (spans k).last.clockUsec ≤ bounds.last.clockUsec ∧
    (h.profile cut.revision k).map (fun p => p.points.foldl (fun n q => n + q.runningUsec) 0) =
      some ((spans k).last.clockUsec - (spans k).first.clockUsec)) ∧
  (∀ i ∈ h.live cut, ∀ j ∈ h.live cut, i ≠ j →
    (spans i).Before (spans j) ∨ (spans j).Before (spans i)) ∧
  (∑ k ∈ h.live cut, ((spans k).hi - (spans k).lo)) = bounds.hi - bounds.lo

variable [DecidableEq Key]

private instance (cut : CpuCut Key) (src : Source) (bounds : Span) (spans : Key → Span) :
    Decidable (h.Covers cut src bounds spans) := by
  unfold Covers Span.Valid SameMeter Span.Before
  infer_instance

omit [DecidableEq Key] in
/-- The ordered segments account for every CPU ordinal exactly once. -/
public theorem Covers.partition {cut : CpuCut Key} {src : Source} {bounds : Span}
    {spans : Key → Span} (ok : h.Covers cut src bounds spans) :
    Partitions (h.live cut) (fun k => (spans k).units) bounds.units := by
  obtain ⟨_, checked, ordered, total⟩ := ok
  have sep : (↑(h.live cut) : Set Key).PairwiseDisjoint (fun k => (spans k).units) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro a x y
    have before := ordered i hi j hj ne
    simp only [Span.units, Finset.mem_Ico, Span.Before] at x y before
    omega
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr ?_) ?_, sep⟩
  · intro k hk a ha
    obtain ⟨_, lower, upper, _⟩ := checked k hk
    exact Finset.mem_Ico.mpr ⟨lower.trans (Finset.mem_Ico.mp ha).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 upper⟩
  · rw [Finset.card_biUnion sep]
    simpa only [Span.units, Nat.card_Ico] using total.ge

variable [DecidableEq Owner]

/-- Audit the final live set of a successful replay against one meter interval. -/
public def audit (start : CpuCut Key) (steps : List (CpuCut Key)) (src : Source)
    (bounds : Span) (spans : Key → Span) : Option (CpuCut Key × (Owner → Nat)) := do
  let state ← h.run start steps
  guard (h.Covers state.1 src bounds spans)
  return state

variable {start : CpuCut Key} {steps : List (CpuCut Key)} {src : Source}
  {bounds : Span} {spans : Key → Span} {state : CpuCut Key × (Owner → Nat)}

/-- Auditing adds the coverage guard without changing any returned bill. -/
public theorem audit_iff :
    h.audit start steps src bounds spans = some state ↔
      h.run start steps = some state ∧ h.Covers state.1 src bounds spans := by
  simp [audit, Option.bind_eq_some_iff]

/-- Summing the audited bills of a complete roster gives the independent
outer counter change. No entitlement rule is needed for this aggregate. -/
public theorem audit_total (ok : h.audit start steps src bounds spans = some state)
    (roster : Finset Owner) (listed : ∀ k ∈ h.live state.1, h.owner state.1.revision k ∈ roster) :
    (∑ o ∈ roster, state.2 o) = bounds.hi - bounds.lo := by
  obtain ⟨run, _, checked, _, total⟩ := h.audit_iff.mp ok
  rw [(h.exact_of_run run).2.2, ← total]
  change (∑ o ∈ roster, ∑ k ∈ h.live state.1, h.charge state.1 o k) = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => by simp [charge, (checked k hk).1, listed k hk]

/-- An independent owner assignment to individual CPU microseconds fixes
every audited bill if it agrees on each charged segment. -/
public theorem audit_owner (ok : h.audit start steps src bounds spans = some state)
    (owner : Nat → Owner)
    (assigned : ∀ k ∈ h.live state.1, ∀ a ∈ (spans k).units,
      owner a = h.owner state.1.revision k) (o : Owner) :
    state.2 o = (bounds.units.filter fun a => owner a = o).card := by
  obtain ⟨run, cover⟩ := h.audit_iff.mp ok
  rw [(h.exact_of_run run).2.2, Finset.card_filter, ← (partitions_iff ..).mp (cover.partition h)]
  change (∑ k ∈ h.live state.1, h.charge state.1 o k) = _
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr (s₁ := (spans k).units) rfl (fun a ha =>
    if_congr (by rw [assigned k hk a ha] : owner a = o ↔ h.owner state.1.revision k = o)
      (rfl : (1 : Nat) = 1) (rfl : (0 : Nat) = 0))]
  simp [charge, (cover.2.1 k hk).1, Span.units, Nat.card_Ico]

/-- Independent authorization for a final live window. The issuer selects
the meter, epoch and complete set of billable segments at this revision.
Only the values of the three functions on those keys matter. -/
public structure Statement (Key Owner Epoch : Type) where
  /-- Expected committed revision. -/
  revision : Nat
  /-- Inclusive charge timestamp threshold. -/
  cutoff : Nat
  /-- Complete set of live charge identities. -/
  keys : Finset Key
  /-- Expected execution and meter contract. Its read action is unused. -/
  source : Source
  /-- Identity of the uninterrupted counter across the window. -/
  epoch : Epoch
  /-- Opening and closing observations for the full window. -/
  bounds : Span
  /-- Timestamp used for window membership. -/
  stamp : Key → Nat
  /-- Sole authorized owner for this segment. -/
  owner : Key → Owner
  /-- Opening and closing observations for each segment. -/
  spans : Key → Span

/-- Compare absolute readings, ignoring unrelated memory and demand fields.
The coverage check separately verifies both incarnations. -/
public def Span.Matches (a b : Span) : Prop :=
  a.first.clockUsec = b.first.clockUsec ∧ a.last.clockUsec = b.last.clockUsec ∧
  a.first.cpuUsec = b.first.cpuUsec ∧ a.last.cpuUsec = b.last.cpuUsec ∧
  a.first.incarnation = b.first.incarnation ∧ a.last.incarnation = b.last.incarnation

variable {Epoch : Type} [DecidableEq Epoch] (bill : Statement Key Owner Epoch)

/-- Missing epoch evidence fails even if all labels and differences match.
Look up the outer epoch with none and each live record with some key.
Evidence must originate with the corresponding retained observations. -/
public def Authorized (cut : CpuCut Key) (src : Source) (bounds : Span) (spans : Key → Span)
    (epoch : Nat → Option Key → Option Epoch) : Prop :=
  cut.revision = bill.revision ∧ cut.batch.cutoff = bill.cutoff ∧ h.live cut = bill.keys ∧
  SameMeter src bill.source ∧ bounds.Matches bill.bounds ∧
  epoch cut.revision none = some bill.epoch ∧
  ∀ k ∈ bill.keys, epoch cut.revision (some k) = some bill.epoch ∧
    h.stamp k = bill.stamp k ∧ h.owner cut.revision k = bill.owner k ∧
    (spans k).Matches (bill.spans k)

private instance (cut : CpuCut Key) (src : Source) (bounds : Span) (spans : Key → Span)
    (epoch : Nat → Option Key → Option Epoch) :
    Decidable (h.Authorized bill cut src bounds spans epoch) := by
  unfold Authorized SameMeter Span.Matches
  infer_instance

/-- Replay and compare the final window to the protected statement. -/
public def auditStatement (start : CpuCut Key) (steps : List (CpuCut Key)) (src : Source)
    (bounds : Span) (spans : Key → Span) (epoch : Nat → Option Key → Option Epoch) :
    Option (CpuCut Key × (Owner → Nat)) := do
  let state ← h.audit start steps src bounds spans
  guard (h.Authorized bill state.1 src bounds spans epoch)
  return state

variable {epoch : Nat → Option Key → Option Epoch}

/-- No bill changes during the independent authorization check. -/
public theorem auditStatement_iff :
    h.auditStatement bill start steps src bounds spans epoch = some state ↔
      h.audit start steps src bounds spans = some state ∧
      h.Authorized bill state.1 src bounds spans epoch := by
  simp [auditStatement, Option.bind_eq_some_iff]

/-- Each returned bill is determined by the independent statement alone. -/
public theorem statement_owner
    (ok : h.auditStatement bill start steps src bounds spans epoch = some state) (o : Owner) :
    state.2 o = ∑ k ∈ bill.keys with bill.owner k = o, ((bill.spans k).hi - (bill.spans k).lo) := by
  obtain ⟨auditOk, _, _, keys, _, _, _, assigned⟩ := (h.auditStatement_iff bill).mp ok
  obtain ⟨run, _, checked, _⟩ := h.audit_iff.mp auditOk
  rw [(h.exact_of_run run).2.2, Finset.sum_filter]
  change (∑ k ∈ h.live state.1, h.charge state.1 o k) = _
  refine Finset.sum_congr keys fun k hk => ?_
  obtain ⟨_, _, owner, _, _, lo, hi, _⟩ := assigned k hk
  simp only [charge, (checked k (keys.symm ▸ hk)).1, Option.getD_some, owner, Span.hi, Span.lo, lo, hi]

end Hydra.UsageWindow.CpuHistory
