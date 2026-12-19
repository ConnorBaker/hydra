module

public import HydraStoreApi.Evaluation
public import Mathlib.Order.Directed

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluation

/-- One permitted answer explains every positive from finitely many views
when each view has an explanation and any two explanations extend to one.
The views may overlap and need no ordering or terminal evidence. -/
public theorem common_of_directed {View Name Fact Diagnostic : Type}
    {observed : View → Name → Fact → Prop} {views : List View}
    {allowed : Set (Name → Outcome Fact Diagnostic)} (possible : allowed.Nonempty)
    (combine : DirectedOn (fun a b => ∀ name fact, a name = .present fact →
      b name = .present fact) allowed)
    (valid : ∀ view ∈ views, ∃ ref ∈ allowed,
      ∀ name fact, observed view name fact → ref name = .present fact) :
    ∃ ref ∈ allowed, ∀ view ∈ views, ∀ name fact,
      observed view name fact → ref name = .present fact := by
  induction views with
  | nil =>
    obtain ⟨ref, permitted⟩ := possible
    exact ⟨ref, permitted, by simp⟩
  | cons first rest ih =>
    obtain ⟨left, a, emits⟩ := valid first (by simp)
    obtain ⟨right, b, prior⟩ := ih fun v hv => valid v (List.mem_cons_of_mem _ hv)
    obtain ⟨ref, permitted, l, r⟩ := combine left a right b
    refine ⟨ref, permitted, ?_⟩
    intro view member name fact found
    rcases List.mem_cons.mp member with rfl | tail
    · exact l _ _ (emits _ _ found)
    · exact r _ _ (prior view tail _ _ found)

end Hydra.Controller.ShardAuthority.Refinement
