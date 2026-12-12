module

public import Hydra.Scheduler.Locality.Grouped
public import Hydra.Scheduler.Snapshot
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

/-! Compare the missing registrations of two complete placements under
one interpretation of destinations, reference closures and sizes. -/

namespace Hydra.Scheduler.Locality.Grouped

/-- One stable interpretation of the worker observations. -/
public structure Inventory where
  /-- Missing reference closure by receiving store and derivation. -/
  missing : UInt64 → String → Finset String
  /-- Uncompressed NAR size by path. -/
  size : String → Nat

/-- Tag each missing path with its receiving store before taking the union. -/
@[expose] public def Inventory.paths (i : Inventory) (roots : Finset (UInt64 × String)) :=
  roots.biUnion fun x => (i.missing x.1 x.2).image (Prod.mk x.1)

/-- Sum over distinct missing registrations in the whole placement. -/
@[expose] public def Inventory.cost (i : Inventory) (dest : Snapshot.Selection → UInt64 × String)
    (plan : Snapshot.Plan) : Nat :=
  ∑ x ∈ i.paths (plan.selected.toList.map dest).toFinset, i.size x.2

/-- The derivations of a group tagged with their receiving store. -/
@[expose] public def group (id : UInt64) (r : Reading) :=
  (r.scores.map fun a => (id, a.1)).toFinset

/-- Restore full plan membership by adding the omitted common groups. -/
@[expose] public def roots (side : Change → Reading) (common : Finset (UInt64 × String)) :
    List Change → Finset (UInt64 × String)
  | [] => common
  | c :: cs => group c.store (side c) ∪ roots side common cs

/-- A worker's total counts a complete duplicate-free list of paths missing
from the closures of precisely these derivations at this store. -/
@[expose] public def Inventory.reports (i : Inventory) (store : UInt64) (r : Reading) : Prop :=
  ∃ paths : List String, paths.Nodup ∧ r.total = (paths.map i.size).sum ∧
    ∀ path, path ∈ paths ↔ ∃ a ∈ r.scores, path ∈ i.missing store a.1

/-- The omitted common roots and the supplied groups cover exactly the
plan's derivations at their destinations. Every reading has the specified
meaning. The caller must justify this interpretation of the observations. -/
@[expose] public def Inventory.accounts (i : Inventory) (dest : Snapshot.Selection → UInt64 × String)
    (side : Change → Reading) (common : Finset (UInt64 × String))
    (cs : List Change) (plan : Snapshot.Plan) : Prop :=
  (plan.selected.toList.map dest).toFinset = roots side common cs ∧
    ∀ c ∈ cs, i.reports c.store (side c)

private theorem mem_paths {i : Inventory} {rs : Finset (UInt64 × String)} {x : UInt64 × String} :
    x ∈ i.paths rs ↔ ∃ p, (x.1, p) ∈ rs ∧ x.2 ∈ i.missing x.1 p := by
  obtain ⟨id,path⟩ := x
  simp [Inventory.paths, Finset.mem_biUnion, Finset.mem_image]

private theorem one {i : Inventory} {store : UInt64} {r : Reading}
    (h : i.reports store r) :
    (∑ x ∈ i.paths (group store r), i.size x.2) = r.total := by
  obtain ⟨paths, nd, eq, mem⟩ := h
  have same : i.paths (group store r) = paths.toFinset.image (Prod.mk store) := by
    ext ⟨k,p⟩
    by_cases e : k = store
    · subst k
      simp [mem_paths, group, List.mem_map, mem]
    · simp [mem_paths, group, List.mem_map, Ne.symm e]
  rw [same, Finset.sum_image, List.sum_toFinset _ nd, eq]
  · intro a _ b _ h
    exact (Prod.mk.inj h).2

private theorem absent {side : Change → Reading} {store : UInt64}
    {common : Finset (UInt64 × String)} {cs : List Change}
    (apart : ∀ x ∈ common, x.1 ≠ store) (miss : store ∉ cs.map Change.store) :
    ∀ x ∈ roots side common cs, x.1 ≠ store := by
  induction cs with
  | nil => exact apart
  | cons c cs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact Ne.symm miss.1
    · exact ih miss.2 x hx

private theorem decompose (i : Inventory) (side : Change → Reading)
    (common : Finset (UInt64 × String)) (cs : List Change)
    (unique : (cs.map Change.store).Nodup)
    (apart : ∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store)
    (reports : ∀ c ∈ cs, i.reports c.store (side c)) :
    (∑ x ∈ i.paths (roots side common cs), i.size x.2) =
      (cs.map fun c => (side c).total).sum + ∑ x ∈ i.paths common, i.size x.2 := by
  induction cs with
  | nil => simp [roots]
  | cons c cs ih =>
    simp only [List.map_cons, List.nodup_cons, List.forall_mem_cons] at unique apart reports
    have dis : Disjoint (i.paths (group c.store (side c))) (i.paths (roots side common cs)) := by
      refine Finset.disjoint_left.mpr ?_
      intro x h1 h2
      obtain ⟨_, h1, _⟩ := mem_paths.mp h1
      obtain ⟨_, h2, _⟩ := mem_paths.mp h2
      obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact absent apart.1 unique.1 _ h2 (Prod.mk.inj eq).1.symm
    have split : i.paths (group c.store (side c) ∪ roots side common cs) =
        i.paths (group c.store (side c)) ∪ i.paths (roots side common cs) :=
      Finset.union_biUnion
    rw [roots, split, Finset.sum_union dis,
      one reports.1, ih unique.2 apart.2 reports.2, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Passing the check strictly reduces missing bytes counted once per store
and path, including the common groups omitted from the comparison. -/
public theorem improves_cost {i : Inventory} {dest : Snapshot.Selection → UInt64 × String}
    {incumbent candidate : Snapshot.Plan} {common : Finset (UInt64 × String)} {cs : List Change}
    (ok : improves cs = true)
    (apart : ∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store)
    (old : i.accounts dest Change.before common cs incumbent)
    (new : i.accounts dest Change.after common cs candidate) :
    i.cost dest candidate < i.cost dest incumbent := by
  obtain ⟨unique, _, less⟩ := improves_spec ok
  unfold Inventory.cost
  rw [old.1, new.1, decompose i _ common cs unique apart old.2,
    decompose i _ common cs unique apart new.2]
  exact Nat.add_lt_add_right less _

end Hydra.Scheduler.Locality.Grouped
