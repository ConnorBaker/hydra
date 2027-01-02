module

public import HydraFoundationProof.WP
public import Std.Async.Basic
public import Std.Async.ContextAsync
import all Std.Async.Basic

/-! Shared reduction and lifting lemmas for `BaseAsync`, `EAsync`, `Async`, and
`ContextAsync` over `Hydra.WP.World`. -/

namespace Hydra.Web.Http.AsyncBridge

open Std Async Hydra.WP

variable {s t u : World}

/-- Unfold `BaseAsync.pure` to an immediate `MaybeTask.pure` value. -/
private theorem baseAsync_pure_eq {α : Type} (a : α) (s : World) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ :=
  Hydra.WP.BaseIO.pure_eq _ s

/-- Reduce `BaseAsync.bind` when the first action resolves immediately. -/
private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α}
    (done : action s = ⟨.pure x, t⟩) (f : α → BaseAsync β) :
    BaseAsync.bind action f .default false s = f x t := by
  unfold BaseAsync.bind
  change ((action.toRawBaseIO : _root_.BaseIO (MaybeTask α)) >>= _) s = _
  rw [Hydra.WP.BaseIO.bind_eq]
  change (BaseAsync.bind.bindAsyncTask Task.Priority.default false (action s).val f).toRawBaseIO
    (action s).state = _
  rw [done]; rfl

/-- Reduce `EAsync` bind when the first action succeeds immediately. -/
public theorem bindEAsync {α β : Type} {x : EAsync IO.Error α} {a : α}
    (done : x s = ⟨.pure (.ok a), t⟩) (f : α → EAsync IO.Error β) :
    (x >>= f) s = f a t :=
  bindBase done _

/-- Unfold `EAsync.pure` at `Async` to an immediate `.ok` result. -/
public theorem easync_pure_def {α : Type} (a : α) (s : World) :
    (EAsync.pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

/-- Reassociate and reduce the leftmost `Async` bind when `x` succeeds immediately. -/
public theorem easync_bind_left {α β γ : Type} {x : Async α} {f : α → Async β} {g : β → Async γ}
    {a : α} (done : x s = ⟨.pure (.ok a), t⟩) :
    ((x >>= f) >>= g) s = (f a >>= g) t := by
  change (((x.toRawBaseIO : _root_.BaseIO (MaybeTask (Except IO.Error α))) >>= _) >>= _) s =
    ((f a).toRawBaseIO >>= _) t
  rw [bind_assoc, Hydra.WP.BaseIO.bind_eq]
  change ((BaseAsync.bind.bindAsyncTask Task.Priority.default false (x s).val _).toRawBaseIO >>= _)
    (x s).state = _
  rw [done]; rfl

/-- Unfold a lifted `BaseIO` action in `Async`. -/
public theorem lift_baseIO_async {α : Type} (x : _root_.BaseIO α) (s : World) :
    (liftM x : Async α) s = ⟨.pure (.ok (x s).val), (x s).state⟩ := by
  change (((fun x => MaybeTask.map Except.ok .default false x) <$>
    ((x : _root_.BaseIO α) >>= (pure ∘ pure : α → _root_.BaseIO (MaybeTask α)))) : _root_.BaseIO _) s = _
  rw [Hydra.WP.BaseIO.map_eq, Hydra.WP.BaseIO.bind_eq]; dsimp only [Function.comp_def]
  rw [Hydra.WP.BaseIO.pure_eq]; rfl

/-- Unfold `EAsync.lift` on an `IO` action to its `toBaseIO` outcome. -/
public theorem lift_easync_eq {α : Type} (x : IO α) (s : World) :
    EAsync.lift x s = ⟨.pure (x.toBaseIO s).val, (x.toBaseIO s).state⟩ := by
  change (x.toBaseIO >>= (pure ∘ pure : _ → _root_.BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.bind_eq]; exact Hydra.WP.BaseIO.pure_eq _ _

/-- Unfold `MaybeTask.get` on `MaybeTask.pure`. -/
public theorem maybeTask_pure_get {α : Type} (a : α) :
    (MaybeTask.pure a).get = a := by rfl

/-- A successful lifted result retains the entire IO answer and its final state. -/
public theorem get_lift_io {α : Type} {action : IO α} {x : α} {ctx : CancellationContext}
    (ok : ((liftM (EAsync.lift action) : ContextAsync α) ctx s).val.get = .ok x) :
    action s = .ok x ((liftM (EAsync.lift action) : ContextAsync α) ctx s).state := by
  rw [show (liftM (EAsync.lift action) : ContextAsync α) ctx s = _ from lift_easync_eq action s] at ok ⊢
  exact Hydra.WP.EIO.toBaseIO_ok ok rfl

/-- Reduce a `ContextAsync` bind after `liftM (EAsync.lift action)` when `action` succeeds. -/
public theorem bindIO {α β : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) (f : α → ContextAsync β) (ctx : CancellationContext) :
    ((liftM (EAsync.lift action) : ContextAsync α) >>= f) ctx s = f x ctx t :=
  have lifted : EAsync.lift action s = ⟨.pure (.ok x), t⟩ :=
    (lift_easync_eq action s).trans (by rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr done])
  bindEAsync lifted (fun a => f a ctx)

/-- Reduce `tryCatch` in `ContextAsync` when the body succeeds immediately. -/
public theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ :=
  (bindBase done _).trans (baseAsync_pure_eq _ _)

end Hydra.Web.Http.AsyncBridge
