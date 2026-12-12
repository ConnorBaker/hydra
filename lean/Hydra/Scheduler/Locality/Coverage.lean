module

public import Hydra.Scheduler.Locality
import all Hydra.Scheduler.Locality
import all Hydra.Scheduler.PhaseAdvice

/-! Recover the estimate domain from a comparison that reached the planner. -/

namespace Hydra.Scheduler.Locality

open PhaseAdvice

private theorem mapped {α β : Type} {xs : Array α} {ys : Array β}
    {f : α → Option β} {x : α} (ok : xs.mapM f = some ys) (member : x ∈ xs) :
    ∃ y, f x = some y := by
  rw [Array.mapM_eq_mapM_toList] at ok
  obtain ⟨result, got, _⟩ := Option.map_eq_some_iff.mp ok
  exact List.exists_mapM_eq_some_iff.mp ⟨_, got⟩ x (by simpa using member)

variable {estimate : Estimate} {snapshot : Snapshot} {incumbent : Snapshot.Plan}
  {grid : Forecast} {comparison : Comparison} {projection : Snapshot}

/-- A comparison snapshot requires estimates on every alternative of
every request looked up for the incumbent, including unused alternatives. -/
public theorem coverage
    (built : forecast estimate incumbent = some grid)
    (prepared : prepare snapshot incumbent grid = .ok comparison)
    (projected : comparison.projection = some projection)
    {chosen : Snapshot.Selection} (selected : chosen ∈ incumbent.selected) :
    ∃ request, snapshot.requests.find? (·.id == chosen.requestId) = some request ∧
      ∀ offer ∈ request.alternatives,
        ∃ bytes, estimate ⟨request.id, request.kind, offer⟩ = some bytes := by
  unfold prepare at prepared
  split at prepared
  · cases prepared
  cases prepared
  simp only [project, bind, Option.bind_eq_some_iff] at projected
  obtain ⟨_, _, _, _, requests, mappedRequests, _⟩ := projected
  obtain ⟨_, row⟩ := mapped mappedRequests selected
  simp only [Option.bind_eq_some_iff] at row
  obtain ⟨request, found, expanded⟩ := row
  refine ⟨request, found, ?_⟩
  intro offer offered
  simp only [addForecast, bind, Option.bind_eq_some_iff] at expanded
  obtain ⟨_, values, _⟩ := expanded
  obtain ⟨_, charge⟩ := mapped values offered
  unfold forecast at built
  split at built <;> cases built
  simp only [bind, Option.bind_eq_some_iff] at charge
  obtain ⟨_, ⟨bytes, hit, _⟩, _⟩ := charge
  exact ⟨bytes, hit⟩

/-- A reported total is a sum in plan order, with no missing entry. -/
public theorem total_sum {amount : Nat} (ok : total estimate incumbent = some amount) :
    ∃ costs, incumbent.selected.toList.mapM estimate = some costs ∧ amount = costs.sum := by
  suffices ∀ (rows : List Snapshot.Selection) (acc : Nat),
      rows.foldlM (fun count selected => do return count + (← estimate selected)) acc =
        some amount →
      ∃ costs, rows.mapM estimate = some costs ∧ amount = acc + costs.sum by
    unfold total at ok
    rw [← Array.foldlM_toList] at ok
    simpa only [Nat.zero_add] using this incumbent.selected.toList 0 ok
  intro rows
  induction rows with
  | nil =>
    intro acc eq
    cases eq
    exact ⟨[], rfl, by simp⟩
  | cons head tail ih =>
    intro acc eq
    cases found : estimate head with
    | none => simp [List.foldlM_cons, found] at eq
    | some cost =>
      simp [List.foldlM_cons, found] at eq
      obtain ⟨costs, exactCosts, sum⟩ := ih (acc + cost) eq
      exact ⟨cost :: costs, by simp [List.mapM_cons, found, exactCosts],
        by simp [sum, Nat.add_assoc]⟩

end Hydra.Scheduler.Locality
