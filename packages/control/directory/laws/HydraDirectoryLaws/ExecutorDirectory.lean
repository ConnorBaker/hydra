module

public import HydraDirectoryApi.ExecutorDirectory
public import Mathlib.Logic.Relation

/-! History advancement laws for executor directory snapshots. -/

namespace Hydra.Controller.ExecutorDirectory

/-- Every serialized history of accepted changes satisfies the observation
law for each role separately. Changes to other roles can be interleaved. -/
public theorem Snapshot.advances {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t) (role : Role) :
    (s.observation role).Advances (t.observation role) := by
  induction history with
  | refl => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | tail _ step ih =>
    obtain ⟨changed, _, _, accepted⟩ := step
    obtain ⟨origin, _, other⟩ := Snapshot.lookup_apply accepted
    refine ih.trans ⟨origin.symm, ?_⟩
    by_cases h : changed = role
    · subst changed
      obtain ⟨old, new⟩ := Snapshot.revision_apply accepted
      right
      simp only [Snapshot.observation, old, new, Nat.lt_succ_self]
    · exact .inl ⟨(other role h).2, (other role h).1⟩
