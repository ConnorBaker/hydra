module

public import HydraDirectoryApi.ExecutorDirectory
public import HydraSemantics.FencedCell
public import Mathlib.Logic.Relation

/-! History advancement laws for executor directory snapshots. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Semantics

/-- Accepted changes for a fixed role never decrease its revision, embedding into `FencedHom`. -/
@[expose] public def Snapshot.revisionHom (Route : Type) (role : Role) :
    FencedCell.FencedHom (Snapshot Route) where
  epoch s := s.revision role
  step x y := ∃ changed revision change, x.apply changed revision change = some y
  mono := by
    rintro x y ⟨changed, _, _, accepted⟩
    by_cases h : changed = role
    · subst changed
      obtain ⟨old, new⟩ := Snapshot.revision_apply accepted
      rw [old, new]
      exact Nat.le_succ _
    · rw [((Snapshot.lookup_apply accepted).2.2 role h).2]
      exact Nat.le_refl _

/-- Every finite history preserves or advances the revision of each role. -/
public theorem Snapshot.revision_le_of_steps {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t) (role : Role) :
    s.revision role ≤ t.revision role :=
  (Snapshot.revisionHom Route role).epoch_le_of_steps history

/-- Any revision strictly older than an observed state stays stale through all later updates. -/
public theorem Snapshot.apply_stale_after_steps {Route : Type} {s t : Snapshot Route}
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t)
    {role : Role} {stale : Nat} (older : stale < s.revision role) (change : Change Route) :
    t.apply role stale change = none := by
  have lt := (Snapshot.revisionHom Route role).lt_of_handoff older history
  exact t.apply_stale role stale change (Nat.ne_of_gt lt)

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

end Hydra.Controller.ExecutorDirectory
