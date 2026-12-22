module

public import HydraMeteringLaws.UsageWindow
public import HydraMeteringLaws.PhaseAccounting
import all HydraMeteringLaws.UsageWindow
import all HydraMetering.PhaseAccounting
import all HydraMetering.PhaseSampler
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Attribution, committed CPU cut reconciliation, and endpoint/settlement auditing. -/

namespace Hydra.UsageWindow

section Attribution

variable {Key Atom : Type*} [DecidableEq Atom] {records : Finset Key}
  {scope : Key → Finset Atom} {physical : Finset Atom}

/-- Every available meter reading agrees with the elementary costs.
A missing reading places no constraint on its population. -/
public def Agrees (records : Finset Key) (scope : Key → Finset Atom)
    (meter : Key → Option ℕ) (cost : Atom → ℕ) : Prop :=
  ∀ k ∈ records, ∀ n, meter k = some n → (∑ a ∈ scope k, cost a) = n

end Attribution

open Hydra.Usage Hydra.Usage.PhaseProfile Hydra.Usage.PhaseSampler

/-- One revision can correct prior readings and assignments. Keys, their
measurement contracts and their charge timestamps stay fixed. -/
public structure CpuHistory (Key Owner : Type) where
  /-- Inclusive window membership uses this timestamp. -/
  stamp : Key → Nat
  /-- Independent expected occurrence and meter. No IO is invoked here. -/
  source : Key → Source
  /-- Look up the retained segment by revision and charge key. -/
  profile : Nat → Key → Option RetainedProfile
  /-- Single accountable owner after any split at a measured handoff. -/
  owner : Nat → Key → Owner

/-- A delivery or the summary of a committed prefix. -/
@[ext]
public structure CpuCut (Key : Type) where
  /-- Latest provider revision observed. -/
  revision : Nat
  /-- Reported identities and inclusive cutoff. -/
  batch : Batch Nat Key

public instance [DecidableEq Key] : SemilatticeSup (CpuCut Key) where
  sup a b := ⟨max a.revision b.revision, a.batch ⊔ b.batch⟩
  le a b := a.revision ≤ b.revision ∧ a.batch ≤ b.batch
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := CpuCut.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
  le_sup_left _ _ := ⟨le_max_left _ _, le_sup_left⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_sup_right⟩
  sup_le _ _ _ h1 h2 := ⟨max_le h1.1 h2.1, sup_le h1.2 h2.2⟩

/-- Replaying an older delivery cannot replace a correction or lower the cutoff. -/
public def CpuCut.merge [DecidableEq Key] (a b : CpuCut Key) : CpuCut Key :=
  ⟨max a.revision b.revision, a.batch.merge b.batch⟩

namespace CpuHistory

section Commit

variable {Key Owner : Type} [DecidableEq Key] [DecidableEq Owner] (h : CpuHistory Key Owner)

/-- A missing or incompatible profile leaves the charge unavailable. -/
public def meter (c : CpuCut Key) (k : Key) : Option Nat := do
  let p ← h.profile c.revision k
  let s := h.source k
  guard (p.citation.build = s.incarnation)
  guard (p.points.all (fun q => 0 < q.runningUsec))
  p.cpuFor s.scope s.clock s.execution s.kind s.worker s.workKey

/-- Distinct reported keys surviving the greatest inclusive cutoff. -/
public def live (c : CpuCut Key) : Finset Key :=
  c.batch.keys.filter fun k => c.batch.cutoff ≤ h.stamp k

/-- A cache projection, used only after checking every live reading. -/
public def charge (c : CpuCut Key) (o : Owner) (k : Key) : Nat :=
  if h.owner c.revision k = o then (h.meter c k).getD 0 else 0

/-- Rebuild an interrupted prefix. Missing data on a live key blocks the read. -/
public def recover (c : CpuCut Key) : Option (CpuCut Key × (Owner → Nat)) :=
  if ∀ k ∈ h.live c, (h.meter c k).isSome then
    some (c, (rebuild h.stamp (h.charge c) c.batch).totals)
  else none

/-- Refresh the complete owner vector as one operation. Compare every
continuing reading and assignment at the two revisions. Supply only a
state returned by recover or a successful run. -/
public def commit (state : CpuCut Key × (Owner → Nat)) (delivery : CpuCut Key) :
    Option (CpuCut Key × (Owner → Nat)) :=
  let a := state.1
  let b := a.merge delivery
  let revised := (h.live a ∩ h.live b).filter fun k =>
    h.meter a k ≠ h.meter b k ∨ h.owner a.revision k ≠ h.owner b.revision k
  if ∀ k ∈ h.live b, (h.meter b k).isSome then
    some (b, fun o => refresh (h.charge a o) (h.charge b o)
      (h.live a) (h.live b) revised (state.2 o))
  else none

/-- Check the initial cut and every subsequent cut in order. -/
public def run (start : CpuCut Key) (steps : List (CpuCut Key)) :
    Option (CpuCut Key × (Owner → Nat)) :=
  h.recover start >>= fun state => steps.foldlM h.commit state

private theorem commit_exact (a d : CpuCut Key) :
    h.commit (a, (rebuild h.stamp (h.charge a) a.batch).totals) d =
      h.recover (a.merge d) := by
  unfold commit recover
  dsimp only
  split
  · congr 2; funext o; apply (refresh_iff ..).mpr
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨both, unchanged⟩ := Finset.mem_sdiff.mp hk
    have eq := not_or.mp fun changed => unchanged (Finset.mem_filter.mpr ⟨both, changed⟩)
    simp only [charge, not_not.mp eq.1, not_not.mp eq.2]
  · rfl

/-- After any successful prefix the whole remaining computation, including
a possible refusal, agrees with restarting from its merged summary. -/
public theorem restart {start : CpuCut Key} {steps : List (CpuCut Key)} {state}
    (ok : h.run start steps = some state) (suffix : List (CpuCut Key)) :
    h.run start (steps ++ suffix) = h.run (steps.foldl CpuCut.merge start) suffix := by
  induction steps generalizing start with
  | nil => rfl
  | cons d ds ih =>
    simp only [run, List.cons_append, List.foldl_cons] at ok ⊢
    cases r : h.recover start with
    | none => simp [r] at ok
    | some s =>
      have eq : s = (start, (rebuild h.stamp (h.charge start) start.batch).totals) := by
        unfold recover at r; split at r <;> simp_all
      subst s
      simp only [r, bind, Option.bind, List.foldlM_cons, commit_exact] at ok ⊢
      exact ih (start := start.merge d) ok

/-- Every accepted prefix has all of its current readings. Each owner
has exactly the charge reconstructed from the merged delivery history. -/
public theorem exact_of_run {start : CpuCut Key} {steps : List (CpuCut Key)} {state}
    (ok : h.run start steps = some state) :
    state.1 = steps.foldl CpuCut.merge start ∧
    (∀ k ∈ h.live state.1, (h.meter state.1 k).isSome) ∧
    state.2 = (rebuild h.stamp (h.charge state.1) state.1.batch).totals := by
  have done := h.restart ok []
  rw [List.append_nil, ok] at done
  generalize steps.foldl CpuCut.merge start = c at done ⊢
  unfold run recover at done
  split at done
  · cases Option.some.inj done; exact ⟨rfl, ‹_›, rfl⟩
  · cases done

private theorem absorbed (a d : CpuCut Key) (steps : List (CpuCut Key)) (seen : d ∈ steps) :
    (steps.foldl CpuCut.merge a).merge d = steps.foldl CpuCut.merge a :=
  foldl_sup_idem a d steps seen

/-- A lost acknowledgement can cause any earlier delivery to recur after
correction or expiry. Its old revision does not roll back the provider view. -/
public theorem replay {start : CpuCut Key} {steps : List (CpuCut Key)} {state}
    (ok : h.run start steps = some state) {d : CpuCut Key} (seen : d ∈ steps)
    (suffix : List (CpuCut Key)) :
    h.run start (steps ++ d :: suffix) = h.run start (steps ++ suffix) := by
  rw [h.restart ok, h.restart ok, run, run]
  generalize eq : steps.foldl CpuCut.merge start = c
  have unchanged : c.merge d = c := eq ▸ absorbed start d steps seen
  unfold recover
  split
  · simp only [bind, Option.bind, List.foldlM_cons, commit_exact, unchanged]
    unfold recover; split <;> simp_all
  · rfl

end Commit

/-- The sampler produced the retained points on the specified interval.
Only the two endpoint counters must match the independent trajectory. -/
public def Endpoints (p : RetainedProfile) (start stop : Nat)
    (counter : Nat → Option Nat) : Prop :=
  ∃ first tail last, PhaseAccounting.Chain first tail p.points.toList last ∧
    first.clockUsec = start ∧ last.clockUsec = stop ∧
    counter start = first.cpuUsec ∧ counter stop = last.cpuUsec

variable {Key Owner : Type} (h : CpuHistory Key Owner)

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
  unfold Covers Span.Valid SameMeter Span.Before; infer_instance

private theorem interval_partition {I : Type} (s : Finset I) (a b : I → Nat) (l u : Nat)
    (inside : ∀ i ∈ s, l ≤ a i ∧ b i ≤ u)
    (ordered : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (total : (∑ i ∈ s, (b i - a i)) = u - l) :
    Partitions s (fun i => Finset.Ico (a i) (b i)) (Finset.Ico l u) := by
  have sep : (↑s : Set I).PairwiseDisjoint (fun i => Finset.Ico (a i) (b i)) := fun i hi j hj ne =>
    Finset.disjoint_left.mpr fun n x y => by
      have := ordered i hi j hj ne; simp only [Finset.mem_Ico] at x y; omega
  refine ⟨Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.mpr fun i hi n hn => ?_) ?_, sep⟩
  · obtain ⟨lower, upper⟩ := inside i hi
    exact Finset.mem_Ico.mpr ⟨lower.trans (Finset.mem_Ico.mp hn).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 upper⟩
  · rw [Finset.card_biUnion sep]; simpa only [Nat.card_Ico] using total.ge

omit [DecidableEq Key] in
/-- The ordered segments account for every CPU ordinal exactly once. -/
public theorem Covers.partition {cut : CpuCut Key} {src : Source} {bounds : Span}
    {spans : Key → Span} (ok : h.Covers cut src bounds spans) :
    Partitions (h.live cut) (fun k => (spans k).units) bounds.units := by
  obtain ⟨_, checked, ordered, total⟩ := ok
  exact interval_partition _ (fun k => (spans k).lo) (fun k => (spans k).hi) _ _
    (fun k hk => ⟨(checked k hk).2.1, (checked k hk).2.2.1⟩)
    (fun i hi j hj ne => (ordered i hi j hj ne).imp And.right And.right) total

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
private theorem audit_total (ok : h.audit start steps src bounds spans = some state)
    (roster : Finset Owner) (listed : ∀ k ∈ h.live state.1, h.owner state.1.revision k ∈ roster) :
    (∑ o ∈ roster, state.2 o) = bounds.hi - bounds.lo := by
  obtain ⟨run, _, checked, _, total⟩ := h.audit_iff.mp ok
  rw [(h.exact_of_run run).2.2, ← total]
  change (∑ o ∈ roster, ∑ k ∈ h.live state.1, h.charge state.1 o k) = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => by simp [charge, (checked k hk).1, listed k hk]

/-- An independent owner assignment to individual CPU microseconds fixes
every audited bill if it agrees on each charged segment. -/
private theorem audit_owner (ok : h.audit start steps src bounds spans = some state)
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
  unfold Authorized SameMeter Span.Matches; infer_instance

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

/-- Inputs for one statement replay, including its independent authorization. -/
public structure Replay (Key Owner Epoch : Type) where
  /-- Revision-indexed retained measurements. -/
  history : CpuHistory Key Owner
  /-- Protected billing statement. -/
  statement : Statement Key Owner Epoch
  /-- Restart cursor. -/
  start : CpuCut Key
  /-- Subsequent committed deliveries. -/
  steps : List (CpuCut Key)
  /-- Observed execution and meter. -/
  source : Source
  /-- Observed outer span. -/
  bounds : Span
  /-- Readings for each charge. -/
  spans : Key → Span
  /-- Independently retained physical epoch evidence. -/
  epoch : Nat → Option Key → Option Epoch

/-- Run the existing authorization and counter checks. -/
public def Replay.run (r : Replay Key Owner Epoch) :=
  r.history.auditStatement r.statement r.start r.steps r.source r.bounds r.spans r.epoch

/-- Half-open elapsed microseconds, including idle time. -/
public def Span.times (s : Span) := Finset.Ico s.first.clockUsec s.last.clockUsec

/-- The entire epoch must be explained in both coordinates. -/
public def Span.CoveredBy {I : Type} (outer : Span) (s : Finset I) (part : I → Span) : Prop :=
  (∀ i ∈ s, outer.lo ≤ (part i).lo ∧ (part i).hi ≤ outer.hi ∧
    outer.first.clockUsec ≤ (part i).first.clockUsec ∧
    (part i).last.clockUsec ≤ outer.last.clockUsec) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (part i).Before (part j) ∨ (part j).Before (part i)) ∧
  (∑ i ∈ s, ((part i).hi - (part i).lo)) = outer.hi - outer.lo ∧
  (∑ i ∈ s, ((part i).last.clockUsec - (part i).first.clockUsec)) =
    outer.last.clockUsec - outer.first.clockUsec

/-- No omissions or repetitions, including intervals with zero CPU. -/
public theorem Span.CoveredBy.partitions {I : Type} {outer : Span} {s : Finset I}
    {part : I → Span} (ok : outer.CoveredBy s part) :
    Partitions s (fun i => (part i).units) outer.units ∧
    Partitions s (fun i => (part i).times) outer.times := by
  obtain ⟨inside, ordered, cpu, time⟩ := ok
  exact ⟨interval_partition _ (fun i => (part i).lo) (fun i => (part i).hi) _ _
      (fun i hi => ⟨(inside i hi).1, (inside i hi).2.1⟩)
      (fun i hi j hj ne => (ordered i hi j hj ne).imp And.right And.right) cpu,
    interval_partition _ (fun i => (part i).first.clockUsec) (fun i => (part i).last.clockUsec) _ _
      (fun i hi => (inside i hi).2.2)
      (fun i hi j hj ne => (ordered i hi j hj ne).imp And.left And.left) time⟩

/-- A protected set of statements and a separate roster of physical counter
epochs. Distinct epochs require affirmative pairwise disjointness evidence. -/
public structure Settlement (I Key Owner Epoch : Type) where
  /-- All expected statement identities. -/
  ids : Finset I
  /-- Inputs retained under each identity. -/
  row : I → Replay Key Owner Epoch
  /-- All expected meter epochs. -/
  epochs : Finset Epoch
  /-- Independent opening and closing readings per epoch. -/
  window : Epoch → Span
  /-- Evidence that the two measured populations share no physical CPU units. -/
  separate : Epoch → Epoch → Option Bool

namespace Settlement

variable {I : Type} [DecidableEq I] (b : Settlement I Key Owner Epoch)

/-- Check individual statements, complete elapsed coverage within each
statement and both partitions across statements in each meter epoch. -/
public def Accepts : Prop :=
  b.ids.image (fun i => (b.row i).statement.epoch) = b.epochs ∧
  (∀ i ∈ b.ids, (b.row i).run.isSome ∧ (b.row i).source.clock = .elapsed ∧
    (b.window (b.row i).statement.epoch).Valid (b.row i).source ∧
    (∑ k ∈ (b.row i).statement.keys, (((b.row i).spans k).last.clockUsec -
      ((b.row i).spans k).first.clockUsec)) =
      (b.row i).bounds.last.clockUsec - (b.row i).bounds.first.clockUsec) ∧
  ∀ e ∈ b.epochs, (∀ d ∈ b.epochs, e ≠ d → b.separate e d = some true) ∧
    (b.window e).CoveredBy (b.ids.filter fun i => (b.row i).statement.epoch = e)
      (fun i => (b.row i).bounds)

private instance : Decidable b.Accepts := by
  unfold Accepts Span.Valid Span.CoveredBy Span.Before; infer_instance

/-- Combine the actual replayed bills only after every input passes. -/
public def combine : Option (Owner → Nat) :=
  if b.Accepts then
    some fun o => ∑ i ∈ b.ids, (((b.row i).run.map fun state => state.2 o).getD 0)
  else none

variable {paid : Owner → Nat}

/-- Success requires every statement and both independent roster checks. -/
public theorem accepted (ok : b.combine = some paid) : b.Accepts := by
  unfold combine at ok; split at ok <;> [assumption; contradiction]

/-- The elapsed and CPU partitions hold down to individual live charges. -/
public theorem segments (ok : b.combine = some paid) (i : I) (hi : i ∈ b.ids) :
    (b.row i).bounds.CoveredBy (b.row i).statement.keys (b.row i).spans := by
  obtain ⟨ran, _, _, time⟩ := (b.accepted ok).2.1 i hi
  obtain ⟨state, eq⟩ := Option.isSome_iff_exists.mp ran
  obtain ⟨audit, _, _, keys, _⟩ := ((b.row i).history.auditStatement_iff (b.row i).statement).mp eq
  obtain ⟨_, _, checked, ordered, total⟩ := (b.row i).history.audit_iff.mp audit
  rw [keys] at checked ordered total
  exact ⟨fun k hk => let h := checked k hk; ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
    ordered, total, time⟩

/-- The complete owner roster pays exactly the sum of the independently
declared epoch increases. No allocation by ordinal is needed for this total. -/
public theorem total (ok : b.combine = some paid) (owners : Finset Owner)
    (listed : ∀ i ∈ b.ids, ∀ k ∈ (b.row i).statement.keys, (b.row i).statement.owner k ∈ owners) :
    (∑ o ∈ owners, paid o) = ∑ e ∈ b.epochs, ((b.window e).hi - (b.window e).lo) := by
  obtain ⟨roster, valid, coverage⟩ := b.accepted ok
  have member : ∀ i ∈ b.ids, (b.row i).statement.epoch ∈ b.epochs := fun i hi => roster ▸ Finset.mem_image_of_mem _ hi
  unfold combine at ok; split at ok
  case isFalse => contradiction
  cases Option.some.inj ok; dsimp only
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to member]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← (coverage e he).2.2.2.1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have here := (Finset.mem_filter.mp hi).1
  obtain ⟨state, eq⟩ := Option.isSome_iff_exists.mp (valid i here).1
  obtain ⟨audit, _, _, keys, _, _, _, auth⟩ := ((b.row i).history.auditStatement_iff (b.row i).statement).mp eq
  simp only [eq, Option.map_some, Option.getD_some]
  exact (b.row i).history.audit_total audit owners fun k hk => by
    rw [keys] at hk; rw [(auth k hk).2.2.1]; exact listed i here k hk

/-- A fixed entitlement per physical CPU ordinal determines the combined
bill, independent of cuts, statement boundaries and replay order. -/
public theorem owner (ok : b.combine = some paid) (entitled : Epoch → Nat → Owner)
    (assigned : ∀ i ∈ b.ids, ∀ k ∈ (b.row i).statement.keys, ∀ a ∈ ((b.row i).spans k).units,
      entitled (b.row i).statement.epoch a = (b.row i).statement.owner k) (o : Owner) :
    paid o = ∑ e ∈ b.epochs, ((b.window e).units.filter fun a => entitled e a = o).card := by
  obtain ⟨roster, valid, coverage⟩ := b.accepted ok
  have listed : ∀ i ∈ b.ids, (b.row i).statement.epoch ∈ b.epochs := fun i hi => roster ▸ Finset.mem_image_of_mem _ hi
  unfold combine at ok; split at ok
  case isFalse => contradiction
  cases Option.some.inj ok; dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to listed]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.card_filter, ← (partitions_iff ..).mp (coverage e he).2.partitions.1]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨member, rfl⟩ := Finset.mem_filter.mp hi
  obtain ⟨state, eq⟩ := Option.isSome_iff_exists.mp (valid i member).1
  obtain ⟨audit, _, _, keys, _, _, _, auth⟩ := ((b.row i).history.auditStatement_iff (b.row i).statement).mp eq
  rw [eq, ← Finset.card_filter]
  exact (b.row i).history.audit_owner audit (entitled (b.row i).statement.epoch) (fun k hk a ha => by
    rw [keys] at hk; exact (assigned i member k hk a ha).trans (auth k hk).2.2.1.symm) o

end Settlement
end CpuHistory
end Hydra.UsageWindow

namespace Hydra.Usage.PhaseProfile

open UsageWindow PhaseAccounting PhaseSampler

end Hydra.Usage.PhaseProfile
