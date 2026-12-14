module

/-! Compare two groupings only after the additive planner proposes a
change. The caller omits identical groups, pairs each changed receiving
store once and keeps one scalar reading per distinct derivation there. -/

namespace Hydra.Scheduler.Locality.Grouped

/-- One receiving store's missing bytes for a group of derivations. -/
public structure Reading where
  /-- Individual missing byte counts keyed by derivation path. -/
  scores : List (String × Nat)
  /-- Bytes reported jointly, or the single score or zero for smaller groups. -/
  total : Nat
  deriving Repr

/-- The groups at one receiving store before and after the proposed move. -/
public structure Change where
  /-- A claimant that identifies this store throughout the comparison. -/
  store : UInt64
  /-- Group selected by the initial plan. -/
  before : Reading
  /-- Group selected by the proposed plan. -/
  after : Reading
  deriving Repr

/-- Distinct roots with an aggregate between each cost and their sum. -/
@[expose] public def bounded (r : Reading) : Bool :=
  decide (r.scores.map Prod.fst).Nodup &&
  r.scores.all (·.2 ≤ r.total) && r.total ≤ (r.scores.map Prod.snd).sum

/-- Adding roots can increase a union by at most their individual costs.
Shared roots must have the same scalar reading on both sides. -/
@[expose] public def covered (r s : Reading) : Bool :=
  r.scores.all (fun a => s.scores.all fun b => a.1 != b.1 || a.2 == b.2) &&
  r.total ≤ s.total + ((r.scores.filter (fun a => !s.scores.contains a)).map Prod.snd).sum

/-- Necessary bounds for consistent observations of one receiving store.
Passing them does not establish that the registrations stayed fixed. -/
@[expose] public def compatible (c : Change) : Bool :=
  bounded c.before && bounded c.after && covered c.before c.after && covered c.after c.before

/-- Approve the candidate only on a strict decrease in the sum of joint
readings, with consistent bounds and a single comparison per claimant. -/
@[expose] public def improves (changes : List Change) : Bool :=
  decide (changes.map Change.store).Nodup && changes.all compatible &&
  (changes.map (·.after.total)).sum < (changes.map (·.before.total)).sum

/-- A passing comparison has no duplicate claimant and strictly lowers
the sum of the joint readings for the changed groups. -/
public theorem improves_spec {changes : List Change} (ok : improves changes = true) :
    (changes.map Change.store).Nodup ∧ (∀ c ∈ changes, compatible c = true) ∧
      (changes.map (·.after.total)).sum < (changes.map (·.before.total)).sum := by
  simpa [improves, List.all_eq_true, and_assoc] using ok

end Hydra.Scheduler.Locality.Grouped
