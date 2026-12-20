module

public import HydraAuthority.WorkerRecovery
public import HydraSemantics.FencedCell
public import Mathlib.Data.Set.Lattice.Indexed
import all HydraAuthority.WorkerRecovery

/-!
Recovery of one attempt may consult several execution boundaries, including
previous routes. Each boundary can issue its observation at a different cut.
A quiet observation is reusable if the scoped fence excludes new outstanding
work after that cut. The union of the inspected scopes must cover the attempt
at the settlement effect.
-/

namespace Hydra.WorkerRecovery.RoutedQuiescence

variable {Occurrence Route : Type*}

/-- After a fence takes effect, a work occurrence in this scope cannot become
outstanding unless it was already outstanding. Consuming an accounted permit
may leave that occurrence outstanding as live work. -/
public def NoNewOutstanding (history : ℕ → Inventory Occurrence)
    (scope : Set Occurrence) (observedAt : ℕ) : Prop :=
  ∀ cut, observedAt ≤ cut →
    scope ∩ (history (cut + 1)).outstanding ⊆ (history cut).outstanding

/-- Once an exactly inspected fence scope is quiet, it stays quiet across
future cuts of the same attempt. -/
public theorem quiet_persists (history : ℕ → Inventory Occurrence)
    (scope : Set Occurrence) {observedAt effect : ℕ}
    (fenced : NoNewOutstanding history scope observedAt)
    (quiet : scope ∩ (history observedAt).outstanding = ∅) (later : observedAt ≤ effect) :
    scope ∩ (history effect).outstanding = ∅ := by
  induction effect, later using Nat.le_induction with
  | base => exact quiet
  | succ cut atOrAfter previously =>
    apply Set.subset_empty_iff.mp
    intro occurrence current
    rw [← previously]
    exact ⟨current.1, fenced cut atOrAfter current⟩

/-- Quiet receipts from different routes can compose without simultaneous
reads. Each receipt needs a stable fence, and all possible outstanding work
at the settlement effect needs to be covered by the receipt scopes. -/
public theorem quiet_of_closed_routes (history : ℕ → Inventory Occurrence)
    (scope : Route → Set Occurrence) (observedAt : Route → ℕ) (effect : ℕ)
    (byEffect : ∀ route, observedAt route ≤ effect)
    (fenced : ∀ route, NoNewOutstanding history (scope route) (observedAt route))
    (quiet : ∀ route, scope route ∩ (history (observedAt route)).outstanding = ∅)
    (covers : (history effect).outstanding ⊆ ⋃ route, scope route) :
    (history effect).outstanding = ∅ := by
  apply Set.subset_empty_iff.mp
  intro occurrence outstanding
  obtain ⟨route, inScope⟩ := Set.mem_iUnion.mp (covers outstanding)
  rw [← quiet_persists history (scope route) (fenced route) (quiet route) (byEffect route)]
  exact ⟨inScope, outstanding⟩

/-- Even exact observations of every route can miss a delayed permission.
The first route is quiet when inspected. By the time the second route is quiet,
a permission has become exercisable at the first route. -/
public theorem staggered_quiet_without_fences :
    let history (cut : ℕ) : Inventory Bool :=
      if cut = 0 then ⟨{true}, ∅⟩ else ⟨∅, {false}⟩
    let scope (route : Bool) : Set Bool := {route}
    let observedAt (route : Bool) : ℕ := if route then 1 else 0
    (∀ route, observedAt route ≤ 1) ∧
    (∀ route, scope route ∩ (history (observedAt route)).outstanding = ∅) ∧
    ((history 1).outstanding ⊆ ⋃ route, scope route) ∧
    false ∈ (history 1).outstanding := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro route
    cases route <;> decide
  · intro route
    cases route <;> simp [Inventory.outstanding]
  · intro occurrence _
    exact Set.mem_iUnion.mpr ⟨occurrence, Set.mem_singleton _⟩
  · simp [Inventory.outstanding]

end Hydra.WorkerRecovery.RoutedQuiescence

namespace Hydra.WorkerRecovery

open Hydra.Semantics.FencedCell (Cell)

/-- Once a newer epoch has been installed, the older snapshot cannot change
the hold even after more authority or publication steps at the boundary. -/
public theorem stale_confirmation_after_install {Attempt Occurrence : Type*}
    {before after : Cell (HeldExecution Attempt)}
    {installed : Nat} (required : Set Occurrence) (launchClosed : Prop)
    (observation : Observation Attempt Occurrence) (older : observation.epoch < installed)
    (steps : Relation.ReflTransGen Cell.Step (before.install installed) after) :
    confirm after required launchClosed observation = after := by
  classical
  by_cases eligible : observation.Eligible after.observation.attempt required launchClosed
  · simp only [confirm, ite_eq_left eligible]
    exact Cell.stale_after_install older steps _
  · simp [confirm, eligible]

end Hydra.WorkerRecovery
