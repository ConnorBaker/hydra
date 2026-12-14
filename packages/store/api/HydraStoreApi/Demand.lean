module

public import Mathlib.Data.Set.Functor

/-! Evidence demands and their operations at a fixed accepted context. -/

namespace Hydra

/-- The results justified by a given set of accepted facts. -/
public abbrev Demand (Fact Result : Type*) := Set Fact → Set Result

namespace Demand

variable {Fact A B : Type*}

/-- Use a justified result in a further demand in the same evidence context. -/
public def bind (demand : Demand Fact A) (next : A → Demand Fact B) : Demand Fact B :=
  fun facts => {result | ∃ value ∈ demand facts, result ∈ next value facts}

/-- Observe a composed demand by taking both results in the same context. -/
public theorem mem_bind (demand : Demand Fact A) (next : A → Demand Fact B)
    (facts : Set Fact) (result : B) :
    result ∈ bind demand next facts ↔ ∃ value ∈ demand facts, result ∈ next value facts := by
  simp only [bind, Set.mem_ofPred_eq]

universe u

attribute [local instance] Set.monad in
/-- At a common universe the evidence bind is ReaderT over Mathlib's
noncomputable powerset monad. Every continuation reads the same evidence. -/
public theorem bind_eq_readerT {Fact A B : Type u}
    (demand : Demand Fact A) (next : A → Demand Fact B) :
    bind demand next = fun facts => SetM.run
      (ReaderT.run (m := SetM) (ReaderT.bind (m := SetM) demand next) facts) := by
  funext facts
  change bind demand next facts = (demand facts >>= fun value => next value facts)
  rw [Set.bind_def]
  ext result
  rw [mem_bind, Set.mem_iUnion₂]
  exact ⟨fun ⟨value, accepted, resultAccepted⟩ => ⟨value, accepted, resultAccepted⟩,
    fun ⟨value, accepted, resultAccepted⟩ => ⟨value, accepted, resultAccepted⟩⟩

/-- Apply a function to two independent demands in one evidence context.
This is the binary applicative lift of ReaderT over the powerset monad. -/
public theorem image2_eq_readerT {Fact A B C : Type u}
    (combine : A → B → C) (left : Demand Fact A) (right : Demand Fact B) :
    (fun facts => Set.image2 combine (left facts) (right facts)) = fun facts => SetM.run
      (ReaderT.run (m := SetM) (combine <$> left <*> right) facts) := by
  funext facts
  exact Set.image2_def combine (left facts) (right facts)

/-- Evaluating two demands against the same evidence with a fixed binary
combiner agrees with sequential substitution that does not use the first
answer to change the second demand. -/
public theorem image2_eq_bind {C : Type*} (combine : A → B → C)
    (left : Demand Fact A) (right : Demand Fact B) :
    (fun facts => Set.image2 combine (left facts) (right facts)) =
      bind left (fun first => bind right (fun second _ => {combine first second})) := by
  funext facts
  ext result
  simp only [Set.mem_image2, mem_bind, Set.mem_singleton_iff]
  exact ⟨fun ⟨first, hfirst, second, hsecond, hresult⟩ => ⟨first, hfirst, second, hsecond, hresult.symm⟩,
    fun ⟨first, hfirst, second, hsecond, hresult⟩ => ⟨first, hfirst, second, hsecond, hresult.symm⟩⟩

/-- Interpret a demand with some accepted facts already supplied. -/
public def residual (demand : Demand Fact A) (accepted : Set Fact) : Demand Fact A :=
  fun later => demand (accepted ∪ later)

/-- Observe a residual demand with the already accepted facts included. -/
public theorem residual_apply (demand : Demand Fact A) (accepted later : Set Fact) :
    residual demand accepted later = demand (accepted ∪ later) := by
  simp only [residual]

/-- Supplying no facts leaves the demand unchanged. -/
public theorem residual_empty (demand : Demand Fact A) :
    residual demand ∅ = demand := by
  funext facts
  simp only [residual_apply, Set.empty_union]

/-- Supplying facts in two batches is the same as supplying their union. -/
public theorem residual_union (demand : Demand Fact A) (first second : Set Fact) :
    residual (residual demand first) second = residual demand (first ∪ second) := by
  funext facts
  simp only [residual_apply, Set.union_assoc]

/-- Supplying the same facts to both parts preserves dependent composition. -/
public theorem residual_bind (demand : Demand Fact A) (next : A → Demand Fact B)
    (accepted : Set Fact) :
    residual (bind demand next) accepted =
      bind (residual demand accepted) (fun value => residual (next value) accepted) := by
  funext facts
  ext result
  simp only [residual_apply, mem_bind]

end Demand
end Hydra
