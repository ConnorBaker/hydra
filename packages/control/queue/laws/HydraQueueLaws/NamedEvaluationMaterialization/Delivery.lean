module

public import HydraQueue.NamedEvaluationMaterialization.Delivery
public import Cslib.Foundations.Control.Monad.IsMonadHom
import all HydraQueue.NamedEvaluationMaterialization.Delivery

namespace Hydra.Controller.NamedEvaluationMaterialization.Delivery

/-- Translating every delivery callback through a monad homomorphism commutes
with `deliverM`. -/
public theorem map_deliverM {m n : Type → Type} [Monad m] [Monad n]
    {Work Page Item Offer Ticket Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m Work Page Item Offer Ticket Key Out) :
    f (deliverM ops) = deliverM (ops.map f) := by
  simp only [deliverM, Ops.map, h.map_bind]
  congr 1; funext work; congr 1; funext opt
  cases opt with
  | none => exact h.map_pure none
  | some _ =>
    simp only [h.map_bind]
    repeat (congr 1; funext _)
    exact h.map_pure _

/-- Running `ReaderT` on `deliverM` applies the environment uniformly across all
callbacks. -/
public theorem deliverM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops (ReaderT ρ m) Work Page Item Offer Ticket Key Out) (r : ρ) :
    (deliverM ops).run r = deliverM (ops.map fun {_} x => x.run r) :=
  map_deliverM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic delivery into `StateT` leaves state untouched. -/
public theorem deliverM_stateT_lift {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Work Page Item Offer Ticket Key Out : Type}
    (ops : Ops m Work Page Item Offer Ticket Key Out) (s : σ) :
    (deliverM (ops.map (MonadLift.monadLift : ∀ {α}, m α → StateT σ m α))).run s =
      (·, s) <$> deliverM ops := by
  rw [← map_deliverM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]
  change (deliverM ops >>= fun x => pure (x, s)) = (·, s) <$> deliverM ops
  rw [bind_pure_comp]

namespace Repair

/-- Translating every repair callback through a monad homomorphism commutes
with `repairM`. -/
public theorem map_repairM {m n : Type → Type} [Monad m] [Monad n]
    {Staged Pending Completed Key Out : Type}
    (f : ∀ {α}, m α → n α) (h : Cslib.IsMonadHom m n f)
    (ops : Ops m Staged Pending Completed Key Out) :
    f (repairM ops) = repairM (ops.map f) := by
  simp only [repairM, Ops.map, h.map_bind]
  congr 1; funext ⟨_, status⟩
  cases status <;>
    (simp only [h.map_bind, h.map_pure]; congr 1; funext _; congr 1; funext ⟨_, pending'⟩;
      congr 1; funext _; cases pending' <;> simp only [Bool.false_eq_true, ↓reduceIte, h.map_bind, h.map_pure])

/-- Running `ReaderT` on `repairM` threads the environment uniformly across all
callbacks. -/
public theorem repairM_readerT {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type}
    (ops : Ops (ReaderT ρ m) Staged Pending Completed Key Out) (r : ρ) :
    (repairM ops).run r = repairM (ops.map fun {_} x => x.run r) :=
  map_repairM (fun x => x.run r) (Cslib.IsMonadHom.mk' (fun _ => rfl) (fun _ _ => rfl)) ops

/-- Lifting an underlying monadic repair into `ExceptT` preserves outcomes. -/
public theorem repairM_exceptT_lift {ε : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {Staged Pending Completed Key Out : Type}
    (ops : Ops m Staged Pending Completed Key Out) :
    (repairM (ops.map (MonadLift.monadLift : ∀ {α}, m α → ExceptT ε m α))).run =
      Except.ok <$> repairM ops := by
  rw [← map_repairM MonadLift.monadLift Cslib.IsMonadHom.monadLift ops]
  rfl

end Repair

end Hydra.Controller.NamedEvaluationMaterialization.Delivery
