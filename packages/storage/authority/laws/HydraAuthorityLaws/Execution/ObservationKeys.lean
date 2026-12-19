module

public import HydraAuthorityLaws.Execution.ScopedCompletionObservations

/-! Which parts of the input must accompany a finite public trace? -/

namespace Hydra.BackendSubstitution

variable {Input Key Event : Type*}

/-- Retain only the input key alongside the whole trace. Different traces
may have different witnesses, but all events in a trace share one witness. -/
public def RefinesBy (key : Input → Key) (actual spec : Input → Set (List Event)) : Prop :=
  ∀ u trace, trace ∈ actual u → ∃ v, key u = key v ∧ trace ∈ spec v

/-- Checking just the key suffices for every family of implementation languages
exactly when every matching specification trace is legal at the original input. -/
public theorem refinesBy_sound_iff (key : Input → Key) (spec legal : Input → Set (List Event)) :
    (∀ actual, RefinesBy key actual spec → ∀ u, actual u ⊆ legal u) ↔
      ∀ u v, key u = key v → spec v ⊆ legal u := by
  constructor
  · intro sound u v same t member
    exact sound (fun i => {t | ∃ j, key i = key j ∧ t ∈ spec j})
      (fun _ _ h => h) u ⟨v, same, member⟩
  · intro compatible actual refines u t observed
    obtain ⟨v, same, witness⟩ := refines u t observed
    exact compatible u v same witness

/-- When the specification gives exactly the legal prefixes, the key must
determine their language. -/
public theorem refinesBy_sound_iff_factorsThrough (key : Input → Key)
    (legal : Input → Set (List Event)) :
    (∀ actual, RefinesBy key actual legal → ∀ u, actual u ⊆ legal u) ↔
      Function.FactorsThrough legal key := by
  rw [refinesBy_sound_iff]
  exact ⟨fun compatible _ _ same => Set.Subset.antisymm
      (compatible _ _ same.symm) (compatible _ _ same),
    fun factors _ _ same => (factors same).symm.subset⟩

open Cslib

/-- A fixed client can use a matching specification state for each input.
Synchronization precedes projection to public events. -/
public theorem refinesBy_connect {Client Backend Spec Interface Local : Type*}
    (key : Input → Key) (client : LTS Client (Option (Interface ⊕ Local))) (start : Client)
    (backend : LTS Backend (Option Interface)) (actual : Input → Backend)
    (spec : LTS Spec (Option Interface)) (initial : Input → Spec)
    (observe : Interface ⊕ Local → Option Event)
    (matchesInput : ∀ u, ∃ v, key u = key v ∧
      observations backend (actual u) ⊆ observations spec (initial v)) :
    RefinesBy key
      (fun u => List.filterMap observe '' observations (connect client backend) (start, actual u))
      (fun v => List.filterMap observe '' observations (connect client spec) (start, initial v)) := by
  intro u _ seen
  obtain ⟨v, same, refines⟩ := matchesInput u
  exact ⟨v, same, projected_observations_connect_mono client start backend (actual u)
    spec (initial v) observe refines seen⟩

/-- A client asks once for generation 0 or 1 of request 7 and exposes only
the answer. Swapping the generations passes a check by request alone. -/
public theorem generation_swap :
    let query : Bool → Completion.Key := fun g => ⟨7, if g then 1 else 0⟩
    let answer : Completion.History := fun k =>
      if k.generation = 0 then .pending else .terminal .succeeded
    let reads := observations (querySnapshot Set.univ answer) ()
    let replies := fun g => {t : List Completion.Observation |
      t = [] ∨ ∃ a, t = [a] ∧ [(query g, a)] ∈ reads}
    let swapped := fun g => replies (!g)
    RefinesBy (fun g => (query g).request) swapped replies ∧
      [.terminal .succeeded] ∈ swapped false ∧ [.terminal .succeeded] ∉ replies false := by
  intro query answer reads replies swapped
  refine ⟨fun g _ h => ⟨!g, rfl, h⟩,
    Or.inr ⟨_, rfl, (querySnapshot_singleton _ _).mpr ⟨Set.mem_univ _, rfl⟩⟩, ?_⟩
  rintro (h | ⟨a, h, read⟩)
  · cases h
  · cases h
    have impossible := ((querySnapshot_singleton _ _).mp read).2
    cases impossible

end Hydra.BackendSubstitution
