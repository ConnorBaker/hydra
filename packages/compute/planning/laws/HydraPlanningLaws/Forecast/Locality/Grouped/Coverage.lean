module

public import HydraPlanningLaws.Forecast.Locality.Grouped.Cost

/-! Recover a single set of omitted roots for both plans. A root can
cancel only with the rest of its receiving store's group. -/

namespace Hydra.Scheduler.Locality.Grouped

private theorem mem_roots {side : Change → Reading} {common : Finset (UInt64 × String)}
    {cs : List Change} {store : UInt64} {path : String} :
    (store, path) ∈ roots side common cs ↔
      (store, path) ∈ common ∨
      ∃ c ∈ cs, c.store = store ∧ path ∈ (side c).scores.map Prod.fst := by
  induction cs with
  | nil => simp [roots]
  | cons c cs ih =>
    simp [roots, ih, group, List.mem_map, and_comm, or_left_comm]

private theorem restore {cs : List Change} {side : Change → Reading}
    {plan : List (UInt64 × String)} {common : Finset (UInt64 × String)}
    (same : ∀ store path, (store, path) ∈ common ↔
      (store, path) ∈ plan ∧ store ∉ cs.map Change.store)
    (exactKeys : ∀ c ∈ cs, ∀ p, p ∈ (side c).scores.map Prod.fst ↔ (c.store, p) ∈ plan) :
    plan.toFinset = roots side common cs := by
  ext ⟨store, path⟩
  rw [List.mem_toFinset, mem_roots, same]
  constructor
  · intro h
    by_cases seen : store ∈ cs.map Change.store
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp seen
      exact .inr ⟨c, hc, rfl, (exactKeys c hc path).mpr h⟩
    · exact .inl ⟨h, seen⟩
  · rintro (⟨h, _⟩ | ⟨c, hc, rfl, h⟩)
    · exact h
    · exact (exactKeys c hc path).mp h

/-- If every omitted receiving store has unchanged roots and each supplied
group lists exactly its store's derivations, the two plans share one set
of omitted roots at stores disjoint from all the supplied groups. -/
public theorem coverage {incumbent proposed : Snapshot.Plan}
    {dest : Snapshot.Selection → UInt64 × String} {cs : List Change}
    (groups :
      (∀ store : UInt64, (∀ path : String, (store, path) ∈ incumbent.selected.toList.map dest ↔
        (store, path) ∈ proposed.selected.toList.map dest) ∨ ∃ c ∈ cs, c.store = store) ∧
      (∀ c ∈ cs,
        (∀ path : String, path ∈ c.before.scores.map Prod.fst ↔
          (c.store, path) ∈ incumbent.selected.toList.map dest) ∧
        (∀ path : String, path ∈ c.after.scores.map Prod.fst ↔
          (c.store, path) ∈ proposed.selected.toList.map dest))) :
    ∃ common : Finset (UInt64 × String),
      (∀ c ∈ cs, ∀ x ∈ common, x.1 ≠ c.store) ∧
      (incumbent.selected.toList.map dest).toFinset = roots Change.before common cs ∧
      (proposed.selected.toList.map dest).toFinset = roots Change.after common cs := by
  refine ⟨(incumbent.selected.toList.map dest).toFinset.filter
      (fun x => x.1 ∉ cs.map Change.store), ?_,
    restore ?_ (fun c hc => (groups.2 c hc).1),
    restore ?_ (fun c hc => (groups.2 c hc).2)⟩
  · intro c hc x hx eq
    exact (Finset.mem_filter.mp hx).2 (List.mem_map.mpr ⟨c, hc, eq.symm⟩)
  · simp
  · intro store path
    rw [Finset.mem_filter, List.mem_toFinset]
    rcases groups.1 store with same | different
    · rw [same path]
    · have seen := List.mem_map.mpr different
      simp [seen]

end Hydra.Scheduler.Locality.Grouped
