module

public import HydraSemantics.BackendContract
public import HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.ConcurrentGrants

namespace Hydra.BackendSubstitution

open Cslib

open ConcurrentGrants ConcurrentGrants.LastSlot

/-- The backend can announce any sequence of held allocations at one cut
after two unanswered calls. Each caller sees announcements of its own
allocation. A joint auditor can witness the impossible pair of charges. -/
public theorem separate_charge_checks :
    let client : LTS Unit (Option (Bool ⊕ Empty)) := ⟨fun _ _ _ => True⟩
    let backend : LTS Unit (Option Bool) := ⟨fun _ _ _ => True⟩
    let legal := {charges : List Bool |
      Admits step initial unanswered (fun s => ∀ b ∈ charges, b ∈ s.reservation.held)}
    let own := fun b (e : Bool ⊕ Empty) => e.getLeft?.filter (· == b)
    (∀ b, observations backend () ⊆ contract client () (own b) legal) ∧
      ¬ observations backend () ⊆ contract client () Sum.getLeft? legal := by
  intro client backend legal own
  obtain ⟨_, alone, both⟩ := separate_observations_not_joint
  constructor
  · intro b _ _ events _ _
    obtain ⟨order, valid, agreed, held⟩ := alone b
    refine ⟨order, valid, agreed, ?_⟩
    intro a member
    obtain ⟨e, _, selected⟩ := List.mem_filterMap.mp member
    have same : a = b := by
      cases e with
      | inl x =>
        simp [own] at selected
        exact selected.2
      | inr x => exact x.elim
    exact same.symm ▸ held
  · intro safe
    have seen : [false, true] ∈ observations backend () :=
      ⟨(), .stepL (.single (s' := ()) trivial) (.stepL (.single trivial) (.refl _ _))⟩
    have reads : [Sum.inl false, Sum.inl true] ∈ observations client () :=
      ⟨(), .stepL (.single (s' := ()) trivial) (.stepL (.single trivial) (.refl _ _))⟩
    obtain ⟨order, valid, agreed, held⟩ := safe seen _ reads (List.prefix_refl _)
    exact both ⟨order, valid, agreed, fun b => held b (by cases b <;> simp)⟩

end Hydra.BackendSubstitution
