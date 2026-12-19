module

public import HydraMeteringLaws.UsageWindow
public import Mathlib.Data.List.Chain
import all HydraMeteringLaws.UsageWindow

/-!
# Revising measured use and ownership

Which totals can be maintained when a continuing attempt changes its
measured contribution or the owners splitting it? Work from coherent cuts
of a single history. Each key identifies one attempt or disjoint increment,
even when distinct attempts share a timestamp. The caller supplies exact
window membership, a common additive unit and the boundary charging policy.
-/

namespace Hydra.UsageWindow

variable {Key Owner Weight Cost : Type*} [AddCommMonoid Cost] [DecidableEq Key]

/-- Remove departures and the old values of revised continuing keys, then add
entrants and new values for revised keys. Redundant revisions are harmless. -/
public def refresh [Sub Cost] (prior next : Key → Cost) (old new revised : Finset Key)
    (cached : Cost) : Cost :=
  let kept := (old ∩ new) \ revised
  cached - (∑ k ∈ old \ kept, prior k) + ∑ k ∈ new \ kept, next k

/-- With no revisions the original membership-only update is recovered. -/
public theorem refresh_empty [Sub Cost] (prior next : Key → Cost) (old new : Finset Key)
    (cached : Cost) :
    refresh prior next old new ∅ cached = advance prior next old new cached := by
  simp [refresh, advance]

variable [PartialOrder Cost] [Sub Cost] [OrderedSub Cost] [AddLeftReflectLE Cost]

/-- From an exact old sum, refresh recovers the new sum exactly when the
unrevised continuing keys have unchanged aggregate cost. Removing old
contributions first works even for truncated subtraction on natural costs. -/
public theorem refresh_iff (prior next : Key → Cost) (old new revised : Finset Key) :
    refresh prior next old new revised (∑ k ∈ old, prior k) = (∑ k ∈ new, next k) ↔
      (∑ k ∈ (old ∩ new) \ revised, prior k) = ∑ k ∈ (old ∩ new) \ revised, next k := by
  let kept := (old ∩ new) \ revised
  have left : kept ⊆ old := Finset.sdiff_subset.trans Finset.inter_subset_left
  have right : kept ⊆ new := Finset.sdiff_subset.trans Finset.inter_subset_right
  simp only [refresh]
  rw [← Finset.sum_sdiff (f := prior) left, ← Finset.sum_sdiff (f := next) right,
    add_comm (∑ k ∈ old \ kept, prior k), add_tsub_cancel_right,
    add_comm (∑ k ∈ new \ kept, next k) (∑ k ∈ kept, next k), add_right_cancel_iff]

/-- One finite observation. Only values on the supplied keys contribute.
Revision notices concern the transition into this observation. -/
public structure Snapshot (Key Owner Weight Cost : Type*) where
  /-- Distinct charge identities in the window. -/
  keys : Finset Key
  /-- Measured cost at this cut. -/
  used : Key → Cost
  /-- Allocation at this cut. -/
  weight : Owner → Key → Weight
  /-- Keys to reconsider even if they remain in the window. -/
  revised : Finset Key

variable [Semiring Weight] [Module Weight Cost]

/-- One owner's assigned part of one charge. -/
public def Snapshot.charge (s : Snapshot Key Owner Weight Cost) (o : Owner) (k : Key) : Cost :=
  s.weight o k • s.used k

/-- Reconstruct every owner's bill directly from this observation. -/
public def Snapshot.totals (s : Snapshot Key Owner Weight Cost) (o : Owner) : Cost :=
  ∑ k ∈ s.keys, s.charge o k

/-- Each change to a continuing key's attributed cost is announced.
This sufficient condition permits changes to both cost and ownership.
It is stronger than aggregate stability when individual changes cancel. -/
public def Snapshot.Covers (a b : Snapshot Key Owner Weight Cost) : Prop :=
  ∀ k ∈ (a.keys ∩ b.keys) \ b.revised, ∀ o, a.charge o k = b.charge o k

/-- Update the owner caches along a sequence of observations. The initial
cache may itself have been reconstructed after a restart. -/
public def replayUpdates (start : Snapshot Key Owner Weight Cost)
    (steps : List (Snapshot Key Owner Weight Cost)) (cached : Owner → Cost) : Owner → Cost :=
  match steps with
  | [] => cached
  | next :: tail => replayUpdates next tail fun o =>
      refresh (start.charge o) (next.charge o) start.keys next.keys next.revised (cached o)

variable {start : Snapshot Key Owner Weight Cost} {steps : List (Snapshot Key Owner Weight Cost)}
    {cached : Owner → Cost}

/-- Arbitrary finite sequences with complete change notices agree with
reconstruction for every owner, whether or not the shares are normalized. -/
public theorem replayUpdates_exact (initial : cached = start.totals)
    (covered : (start :: steps).IsChain Snapshot.Covers) :
    replayUpdates start steps cached = (steps.getLastD start).totals := by
  induction steps generalizing start cached with
  | nil => exact initial
  | cons next tail ih =>
    obtain ⟨notice, rest⟩ := List.isChain_cons_cons.mp covered
    rw [List.getLastD_cons, replayUpdates, initial]
    apply ih _ rest
    funext o
    exact (refresh_iff (start.charge o) (next.charge o) _ _ _).mpr
      (Finset.sum_congr rfl fun k hk => notice k hk o)

/-- Rebuilding at any covered prefix boundary and resuming the suffix
preserves the incremental answer, even before checking the suffix notices. -/
public theorem replayUpdates_restart (initial : cached = start.totals)
    (covered : (start :: steps).IsChain Snapshot.Covers)
    (suffix : List (Snapshot Key Owner Weight Cost)) :
    replayUpdates start (steps ++ suffix) cached =
      replayUpdates (steps.getLastD start) suffix (steps.getLastD start).totals := by
  rw [← replayUpdates_exact initial covered]
  clear initial covered
  induction steps generalizing start cached with
  | nil => rfl
  | cons next tail ih =>
    simp only [List.cons_append, List.getLastD_cons, replayUpdates]
    apply ih

/-- The listed owners together account for the measured total if their
shares sum to one on each final key. No condition on earlier shares or
charges to unlisted owners follows from this identity. -/
public theorem replayUpdates_conserve (initial : cached = start.totals)
    (covered : (start :: steps).IsChain Snapshot.Covers) (owners : Finset Owner)
    (shares : ∀ k ∈ (steps.getLastD start).keys,
      ∑ o ∈ owners, (steps.getLastD start).weight o k = 1) :
    ∑ o ∈ owners, replayUpdates start steps cached o =
      ∑ k ∈ (steps.getLastD start).keys, (steps.getLastD start).used k := by
  rw [replayUpdates_exact initial covered]
  exact conserve owners _ _ _ shares

/-- The same two attempts are revised from 10 and 20 to 17 and 13 units,
with the owners exchanged. The grand total remains correct without any
notice, yet both individual bills are wrong. Refreshing both recovers them. -/
public theorem owner_change :
    let keys : Finset Bool := {false, true}
    let a : Snapshot Bool Bool ℕ ℕ :=
      ⟨keys, fun k => if k then 20 else 10, fun o k => if o == k then 1 else 0, ∅⟩
    let b : Snapshot Bool Bool ℕ ℕ :=
      ⟨keys, fun k => if k then 13 else 17, fun o k => if o == k then 0 else 1, ∅⟩
    let stale := replayUpdates a [b] a.totals
    let corrected := replayUpdates a [{ b with revised := keys }] a.totals
    stale false = 10 ∧ stale true = 20 ∧
      stale false + stale true = (∑ k ∈ keys, b.used k) ∧
      b.totals false = 13 ∧ b.totals true = 17 ∧
      corrected false = 13 ∧ corrected true = 17 := by
  decide

end Hydra.UsageWindow
