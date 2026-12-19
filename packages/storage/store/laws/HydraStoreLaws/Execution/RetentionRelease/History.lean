module

public import HydraCompletionApi.ManagedRetention
public import HydraStoreLaws.Execution.PublicationRetention
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Basic

namespace Hydra.Completion.ManagedRetention

/-- Project a history onto one immutable staged dispatch and reference. -/
public structure Ledger where
  /-- The staging grant is still the pending winner, even before confirmation. -/
  pending : Prop
  /-- The exact staged success was accepted. -/
  accepted : Prop
  /-- This binding has been retired from new use. -/
  closed : Prop
  /-- Currently active consumer names. -/
  active : Set HoldId
  /-- Durable end markers, including ends before admission. -/
  ended : Set HoldId

namespace Ledger

/-- Changes visible in the projection. Ignore reads, confirmations, refusals
and unchanged retries. The projection permits any open pending success,
even if an implementation requires additional evidence. -/
public inductive Step : Ledger → Ledger → Prop where
  /-- A fresh guarded success of this dispatch. -/
  | commit {l : Ledger} (pending : l.pending) (live : ¬l.closed) :
      Step l {l with pending := False, accepted := True}
  /-- Supersession or settlement without this success. -/
  | discard {l : Ledger} (pending : l.pending) :
      Step l {l with pending := False}
  /-- A new admission, as distinct from recovery of a durable hold. -/
  | admit {l : Ledger} (id : HoldId) (won : l.accepted) (live : ¬l.closed)
      (fresh : id ∉ l.ended) : Step l {l with active := insert id l.active}
  /-- Record that the consumer has stopped, even if admission is uncertain. -/
  | endUse {l : Ledger} (id : HoldId) :
      Step l {l with active := l.active \ {id}, ended := insert id l.ended}
  /-- Close even when some prior consumers still hold the reference. -/
  | close {l : Ledger} (settled : ¬l.pending) : Step l {l with closed := True}

variable {a b : Ledger}

/-- An uncertain admission cannot revive a use that ended before it. -/
public theorem ended_persists (steps : Relation.ReflTransGen Step a b)
    {id : HoldId} (marked : id ∈ a.ended) (absent : id ∉ a.active) :
    id ∈ b.ended ∧ id ∉ b.active := by
  induction steps with
  | refl => exact ⟨marked, absent⟩
  | tail _ step ih =>
    cases step with
    | admit other _ _ fresh =>
      exact ⟨ih.1, fun h => (Set.mem_insert_iff.mp h).elim
        (fun eq => fresh (eq ▸ ih.1)) ih.2⟩
    | endUse other => exact ⟨Set.mem_insert_of_mem _ ih.1, fun h => ih.2 h.1⟩
    | _ => exact ih

/-- Between closing and the physical effect, exactly the newly ended names
disappear from the active set. Acceptance and the fence cannot change. -/
public theorem after_close (steps : Relation.ReflTransGen Step {a with closed := True} b)
    (settled : ¬a.pending) (distinct : Disjoint a.active a.ended) :
    b.closed ∧ ¬b.pending ∧ b.accepted = a.accepted ∧
      b.active = a.active \ b.ended := by
  induction steps with
  | refl =>
    refine ⟨trivial, settled, rfl, Set.Subset.antisymm ?_ (fun _ h => h.1)⟩
    exact fun _ h => ⟨h, Set.disjoint_left.mp distinct h⟩
  | tail _ step ih =>
    cases step with
    | commit pending _ | discard pending => exact (ih.2.1 pending).elim
    | admit _ _ live _ => exact (live ih.1).elim
    | close _ => exact ⟨trivial, ih.2⟩
    | endUse id =>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
      have eq := ih.2.2.2
      ext i
      have := Set.ext_iff.mp eq i
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff] at *
      tauto

/-- Retirement on a known binding. A pending winner keeps the binding open.
Otherwise retirement closes admission before reporting the remaining holds. -/
public noncomputable def retire {Op : Type} (l : Ledger) (owner : Owner Op) :
    Retirement Op × Ledger := by
  classical
  exact if l.pending then (.completionPending, l)
    else (if l.active = ∅ then .ready owner else .consumersActive, {l with closed := True})

/-- Every history capable of using the same binding must be covered.
Readiness in each such history can be observed at a different earlier cut. -/
public theorem ready_at_effect {History : Type*} {Op : Type}
    {cut effect : History → Ledger} {owner : History → Owner Op}
    (ready : ∀ h, ((cut h).retire (owner h)).1 = .ready (owner h))
    (steps : ∀ h, Relation.ReflTransGen Step ((cut h).retire (owner h)).2 (effect h)) :
    ∀ h, (effect h).closed ∧ ¬(effect h).pending ∧
      (effect h).accepted = (cut h).accepted ∧ (effect h).active = ∅ := by
  intro h
  specialize ready h
  specialize steps h
  unfold retire at ready steps
  split at ready
  · contradiction
  · rename_i settled
    rw [ite_eq_right settled] at steps
    split at ready
    · rename_i drained
      have stable := after_close steps settled (by simp [drained])
      exact ⟨stable.1, stable.2.1, stable.2.2.1, by simp [stable.2.2.2, drained]⟩
    · contradiction

end Ledger

end Hydra.Completion.ManagedRetention

namespace Hydra.RetentionRelease

open Availability Completion.ManagedRetention

/-- When every remaining obligation on a retired binding is represented
by a pending winner or a hold, the fence excludes that binding at every
affected observation. Surviving promises still require joint protection. -/
public theorem kept_after_ready {Use Time Route Artifact Binding History : Type*}
    {Op : Type} {owner : History → Owner Op}
    {cut : History → Ledger} {later : Time → History → Ledger}
    (p : Use → Promise Time Route Artifact)
    (view : Route → Time → StoreObservation Artifact) (lost : Route → Time → Set Artifact)
    (backs : Binding → Route → Time → Set Use) (retired : Binding) (affected : Set Time)
    (ready : ∀ h, ((cut h).retire (owner h)).1 = .ready (owner h))
    (steps : ∀ t ∈ affected, ∀ h,
      Relation.ReflTransGen Ledger.Step ((cut h).retire (owner h)).2 (later t h))
    (recorded : ∀ route t, t ∈ affected → ∀ i ∈ backs retired route t,
      ∃ h, (later t h).pending ∨ (later t h).active.Nonempty)
    (cover : ∀ i t, t ∈ (p i).interval → ∃ ref route,
      i ∈ backs ref route t ∧ (p i).allows view t route)
    (surviving : ∀ ref route t, (ref ≠ retired ∨ t ∉ affected) →
      usable (view route t).refersTo (view route t).available
        ((selections p).image (backs ref route t)) ∧
      Disjoint ((protects (view route t).refersTo (selections p)).image (backs ref route t))
        (lost route t)) :
    ∀ i, (p i).kept (remaining view lost) := by
  apply kept_after_retirement p view lost backs retired affected ∅ cover _ rfl surviving
  intro route t ht i hi
  obtain ⟨h, reason⟩ := recorded route t ht i hi
  obtain ⟨_, settled, _, drained⟩ := Ledger.ready_at_effect ready (steps t ht) h
  simp [settled, drained] at reason

end Hydra.RetentionRelease
