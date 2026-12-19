module

public import HydraMeteringLaws.Attribution
import all HydraMeteringLaws.Attribution
import all HydraMeteringLaws.UsageHistory
import all HydraMeteringLaws.UsageRefresh
import all HydraMeteringLaws.ProviderUsage

/-! Reconcile corrected CPU readings over a committed delivery prefix.
A revision names one immutable view of the provider and owner assignments.
The storage protocol committing that view and the delivery prefix is external. -/

namespace Hydra.UsageWindow

open Hydra.Usage.PhaseProfile

/-- One revision can correct prior readings and assignments. Keys, their
measurement contracts and their charge timestamps stay fixed. -/
public structure CpuHistory (Key Owner : Type) where
  /-- Inclusive window membership uses this timestamp. -/
  stamp : Key → Nat
  /-- Independent expected occurrence and meter. No IO is invoked here. -/
  source : Key → Hydra.Usage.PhaseSampler.Source
  /-- Look up the retained segment by revision and charge key. -/
  profile : Nat → Key → Option RetainedProfile
  /-- Single accountable owner after any split at a measured handoff. -/
  owner : Nat → Key → Owner

/-- A delivery or the summary of a committed prefix. -/
public structure CpuCut (Key : Type) where
  /-- Latest provider revision observed. -/
  revision : Nat
  /-- Reported identities and inclusive cutoff. -/
  batch : Batch Nat Key

variable {Key Owner : Type} [DecidableEq Key] [DecidableEq Owner]

/-- Replaying an older delivery cannot replace a correction or lower the cutoff. -/
public def CpuCut.merge (a b : CpuCut Key) : CpuCut Key :=
  ⟨max a.revision b.revision, a.batch.merge b.batch⟩

namespace CpuHistory

variable (h : CpuHistory Key Owner)

/-- A missing or incompatible profile leaves the charge unavailable. -/
public def meter (c : CpuCut Key) (k : Key) : Option Nat := do
  let p ← h.profile c.revision k
  let s := h.source k
  guard (p.citation.build = s.incarnation)
  guard (p.points.all (fun q => 0 < q.runningUsec))
  p.cpuFor s.scope s.clock s.execution s.kind s.worker s.workKey

omit [DecidableEq Key] [DecidableEq Owner] in
/-- Recover the exact profile, requested incarnation and operation behind
a reading. A trusted sampler chain still has to justify those points. -/
public theorem meter_eq_some_iff (c : CpuCut Key) (k : Key) (n : Nat) :
    h.meter c k = some n ↔
      ∃ p, h.profile c.revision k = some p ∧
      p.citation.build = (h.source k).incarnation ∧
      (∀ q ∈ p.points, 0 < q.runningUsec) ∧
      p.cpuFor (h.source k).scope (h.source k).clock (h.source k).execution
        (h.source k).kind (h.source k).worker (h.source k).workKey = some n := by
  simp [meter, Option.bind_eq_some_iff, Array.all_eq_true, Array.forall_mem_iff_forall_getElem]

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
  · congr 2
    funext o
    apply (refresh_iff ..).mpr
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨both, unchanged⟩ := Finset.mem_sdiff.mp hk
    have eq := not_or.mp (fun changed => unchanged (Finset.mem_filter.mpr ⟨both, changed⟩))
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
        unfold recover at r
        split at r <;> simp_all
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
  · rename_i read
    have same : state = (c, (rebuild h.stamp (h.charge c) c.batch).totals) := Option.some.inj done
    subst state
    exact ⟨rfl, read, rfl⟩
  · cases done

private theorem absorbed (a d : CpuCut Key) (steps : List (CpuCut Key)) (seen : d ∈ steps) :
    (steps.foldl CpuCut.merge a).merge d = steps.foldl CpuCut.merge a := by
  have commute (x y z : CpuCut Key) : (x.merge y).merge z = (x.merge z).merge y := by
    simp only [CpuCut.merge, Batch.merge, max_right_comm x.revision y.revision z.revision,
      max_right_comm x.batch.cutoff y.batch.cutoff z.batch.cutoff,
      Finset.union_right_comm x.batch.keys y.batch.keys z.batch.keys]
  have swap (l : List (CpuCut Key)) (x : CpuCut Key) :
      (l.foldl CpuCut.merge x).merge d = l.foldl CpuCut.merge (x.merge d) := by
    induction l generalizing x with
    | nil => rfl
    | cons y ys ih => rw [List.foldl_cons, ih, commute, List.foldl_cons]
  induction steps generalizing a with
  | nil => cases seen
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp seen with rfl | later
    · rw [swap]
      simp [CpuCut.merge, Batch.merge]
    · exact ih _ later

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
    unfold recover
    split <;> simp_all
  · rfl

/-- A successful prefix supplies complete live readings. Under a physical
partition and faithful readings, every owner gets the sum of their live
increments. Positive records must be split at ownership boundaries. Zero
records may span owners. The listed roster also recovers the whole window. -/
public theorem conserve {start : CpuCut Key} {steps : List (CpuCut Key)} {state}
    (ok : h.run start steps = some state)
    {Atom : Type} [DecidableEq Atom] {physical : Finset Atom} {scope : Key → Finset Atom}
    (time : Atom → Nat) (owner : Atom → Owner) (cost : Atom → Nat) (roster : Finset Owner)
    (partition : Partitions state.1.batch.keys scope physical)
    (aligned : ∀ k ∈ state.1.batch.keys, ∀ a ∈ scope k,
      state.1.batch.cutoff ≤ h.stamp k ↔ state.1.batch.cutoff ≤ time a)
    (faithful : Agrees (h.live state.1) scope (h.meter state.1) cost)
    (assigned : ∀ k ∈ h.live state.1, ∀ n, h.meter state.1 k = some n → 0 < n →
      ∀ a ∈ scope k, owner a = h.owner state.1.revision k)
    (listed : ∀ k ∈ h.live state.1, h.owner state.1.revision k ∈ roster) :
    let active := physical.filter fun a => state.1.batch.cutoff ≤ time a
    (∀ o, state.2 o = ∑ a ∈ active with owner a = o, cost a) ∧
    (∑ o ∈ roster, state.2 o) = ∑ a ∈ active, cost a := by
  intro active
  obtain ⟨_, read, exactBill⟩ := h.exact_of_run ok
  have pieces : Partitions (h.live state.1) scope active :=
    partition.restrict _ _ aligned
  rw [exactBill]
  change (∀ o, (∑ k ∈ h.live state.1, h.charge state.1 o k) = _) ∧
    (∑ o ∈ roster, ∑ k ∈ h.live state.1, h.charge state.1 o k) = _
  constructor
  · intro o
    rw [Finset.sum_filter, ← (partitions_iff ..).mp pieces]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨n, measured⟩ := Option.isSome_iff_exists.mp (read k hk)
    have amount := faithful k hk n measured
    simp only [charge, measured, Option.getD_some]
    by_cases zero : n = 0
    · rw [zero] at amount ⊢
      rw [ite_self]
      symm
      exact Nat.eq_zero_of_le_zero ((Finset.sum_le_sum (s := scope k)
        (fun a _ => show (if owner a = o then cost a else 0) ≤ cost a by split <;> simp)).trans
          amount.le)
    · have same := assigned k hk n measured (Nat.pos_of_ne_zero zero)
      by_cases mine : h.owner state.1.revision k = o
      · rw [ite_eq_left mine, Finset.sum_ite_of_true (fun a ha => (same a ha).trans mine), amount]
      · rw [ite_eq_right mine, Finset.sum_ite_of_false (fun a ha => by rw [same a ha]; exact mine), Finset.sum_const_zero]
  · rw [Finset.sum_comm, ← (partitions_iff ..).mp pieces]
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨n, measured⟩ := Option.isSome_iff_exists.mp (read k hk)
    simp [charge, measured, listed k hk, faithful k hk n measured, eq_comm]

end CpuHistory

end Hydra.UsageWindow
