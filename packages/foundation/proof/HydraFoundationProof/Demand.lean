module

public import HydraFoundation.Demand
public import Mathlib.Data.Set.Functor
import all HydraFoundation.Demand

/-! Algebraic and monadic laws for evidence demands. -/

namespace Hydra.Demand

variable {Fact A B : Type*}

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
  simp only [mem_bind, Set.mem_iUnion₂, exists_prop]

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
  unfold residual bind
  rfl

end Hydra.Demand
