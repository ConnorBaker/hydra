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
public theorem baseAsync_pure_eq {α : Type} (a : α) (s : World) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ := by
  unfold BaseAsync.pure
  exact Hydra.WP.BaseIO.pure_eq _ s

/-- Reduce `BaseAsync.bind` when the first action resolves immediately. -/
public theorem bindBase {α β : Type} {action : BaseAsync α} {x : α}
    (done : action s = ⟨.pure x, t⟩) (f : α → BaseAsync β) :
    BaseAsync.bind action f .default false s = f x t := by
  unfold BaseAsync.bind
  change ((action.toRawBaseIO : _root_.BaseIO (MaybeTask α)) >>= fun t =>
    (BaseAsync.bind.bindAsyncTask Task.Priority.default false t f).toRawBaseIO) s = _
  rw [Hydra.WP.BaseIO.bind_eq]
  change (BaseAsync.bind.bindAsyncTask Task.Priority.default false (action s).val f).toRawBaseIO
    (action s).state = _
  rw [done]
  rfl

/-- Reduce `EAsync` bind when the first action succeeds immediately. -/
public theorem bindEAsync {α β : Type} {x : EAsync IO.Error α} {a : α}
    (done : x s = ⟨.pure (.ok a), t⟩) (f : α → EAsync IO.Error β) :
    (x >>= f) s = f a t := by
  change EAsync.bind x f s = _
  unfold EAsync.bind
  exact bindBase done _

/-- Unfold `EAsync.pure` at `Async` to an immediate `.ok` result. -/
public theorem easync_pure_def {α : Type} (a : α) (s : World) :
    (EAsync.pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

/-- Unfold `pure` at `Async` to an immediate `.ok` result. -/
public theorem easync_pure_eq {α : Type} (a : α) (s : World) :
    (pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

/-- Reduce `pure a >>= f` in `Async`. -/
public theorem easync_pure_bind {α β : Type} (a : α) (f : α → Async β) (s : World) :
    ((pure a : Async α) >>= f) s = f a s := by
  change EAsync.bind (EAsync.pure a) f s = _
  unfold EAsync.bind EAsync.pure
  exact bindBase (baseAsync_pure_eq _ s) _

/-- Reassociate and reduce the leftmost `Async` bind when `x` succeeds immediately. -/
public theorem easync_bind_left {α β γ : Type} {x : Async α} {f : α → Async β} {g : β → Async γ}
    {a : α} (done : x s = ⟨.pure (.ok a), t⟩) :
    ((x >>= f) >>= g) s = (f a >>= g) t := by
  change EAsync.bind (EAsync.bind x f) g s = EAsync.bind (f a) g t
  unfold EAsync.bind BaseAsync.bind
  change (((x.toRawBaseIO : _root_.BaseIO (MaybeTask (Except IO.Error α))) >>= _) >>= _) s =
    ((f a).toRawBaseIO >>= _) t
  rw [bind_assoc, Hydra.WP.BaseIO.bind_eq]
  change ((BaseAsync.bind.bindAsyncTask Task.Priority.default false (x s).val _).toRawBaseIO >>= _)
    (x s).state = _
  rw [done]
  rfl

/-- Reassociate and reduce a doubly-nested leftmost `Async` bind when `x` succeeds immediately. -/
public theorem easync_bind_left2 {α β γ δ : Type} {x : Async α} {f : α → Async β}
    {g : β → Async γ} {h : γ → Async δ} {a : α} (done : x s = ⟨.pure (.ok a), t⟩) :
    (((x >>= f) >>= g) >>= h) s = ((f a >>= g) >>= h) t := by
  change EAsync.bind (EAsync.bind (EAsync.bind x f) g) h s =
    EAsync.bind (EAsync.bind (f a) g) h t
  unfold EAsync.bind BaseAsync.bind
  change ((((x.toRawBaseIO : _root_.BaseIO (MaybeTask (Except IO.Error α))) >>= _) >>= _) >>= _) s =
    (((f a).toRawBaseIO >>= _) >>= _) t
  rw [bind_assoc, bind_assoc, Hydra.WP.BaseIO.bind_eq]
  unfold BaseAsync.toRawBaseIO
  rw [done]
  dsimp only [BaseAsync.bind.bindAsyncTask, BaseAsync.mk]
  change ((f a).toRawBaseIO >>= fun x => _) t = (((f a).toRawBaseIO >>= _) >>= _) t
  rw [← bind_assoc]

/-- Reduce `((pure a >>= f) >>= g)` in `Async`. -/
public theorem easync_pure_bind_left {α β γ : Type} (a : α) (f : α → Async β)
    (g : β → Async γ) (s : World) :
    (((pure a : Async α) >>= f) >>= g) s = (f a >>= g) s :=
  easync_bind_left (easync_pure_eq a s)

/-- Reduce `EAsync.tryFinally'` when both body and finalizer succeed immediately. -/
public theorem easync_tryFinally_pure {α β : Type} {x : Async α} {c : Option α → Async β}
    {a : α} {b : β}
    (hx : x s = ⟨.pure (.ok a), u⟩) (hc : c (some a) u = ⟨.pure (.ok b), t⟩) :
    EAsync.tryFinally' x c .default false s = ⟨.pure (.ok (a, b)), t⟩ := by
  let x' : BaseAsync (Except IO.Error α) := x
  have hx' : x' s = ⟨.pure (.ok a), u⟩ := hx
  let c' : BaseAsync (Except IO.Error β) := c (some a)
  have hc' : c' u = ⟨.pure (.ok b), t⟩ := hc
  unfold EAsync.tryFinally' BaseAsync.mk
  change BaseAsync.bind x' _ .default false s = _
  rw [bindBase hx']
  dsimp only
  change BaseAsync.bind c' _ .default false u = _
  rw [bindBase hc']
  exact baseAsync_pure_eq _ _

/-- Reduce `Functor.map` on `EAsync` when the underlying computation succeeds immediately. -/
public theorem easync_map_eq {α β : Type} (f : α → β) {y : EAsync IO.Error α} {a : α}
    (hy : y s = ⟨.pure (.ok a), t⟩) :
    (f <$> y) s = ⟨.pure (.ok (f a)), t⟩ := by
  unfold Functor.map EAsync.instFunctor EAsync.map BaseAsync.map
  change ((fun t => MaybeTask.map (Except.map f) .default false t) <$>
    (y.toRawBaseIO : _root_.BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.map_eq]
  unfold BaseAsync.toRawBaseIO
  rw [hy]
  rfl

/-- Unfold a lifted `BaseIO` action in `Async`. -/
public theorem lift_baseIO_async {α : Type} (x : _root_.BaseIO α) (s : World) :
    (liftM x : Async α) s = ⟨.pure (.ok (x s).val), (x s).state⟩ := by
  change BaseAsync.mk (BaseAsync.map Except.ok (BaseAsync.lift x)) s = _
  unfold BaseAsync.map BaseAsync.lift BaseAsync.toRawBaseIO
  change (((fun x => MaybeTask.map Except.ok .default false x) <$>
    ((x : _root_.BaseIO α) >>= (pure ∘ pure : α → _root_.BaseIO (MaybeTask α)))) : _root_.BaseIO _) s = _
  rw [Hydra.WP.BaseIO.map_eq, Hydra.WP.BaseIO.bind_eq]
  dsimp only [Function.comp_def]
  rw [Hydra.WP.BaseIO.pure_eq]
  rfl

/-- Unfold `EAsync.lift` on an `IO` action to its `toBaseIO` outcome. -/
public theorem lift_easync_eq {α : Type} (x : IO α) (s : World) :
    EAsync.lift x s = ⟨.pure (x.toBaseIO s).val, (x.toBaseIO s).state⟩ := by
  unfold EAsync.lift BaseAsync.lift
  change (x.toBaseIO >>= (pure ∘ pure : _ → _root_.BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.bind_eq]
  exact Hydra.WP.BaseIO.pure_eq _ _

/-- Reduce a lifted `IO` action in `Async` when the `IO` action succeeds. -/
public theorem lift_io_async_of_ok {α : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) :
    (liftM action : Async α) s = ⟨.pure (.ok x), t⟩ := by
  have hlift : (liftM action : Async α) = EAsync.lift action := rfl
  unfold EAsync.lift BaseAsync.lift at hlift
  change (action.toBaseIO >>= (pure ∘ pure : _ → _root_.BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.bind_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
  exact Hydra.WP.BaseIO.pure_eq _ _

/-- Unfold `Async.ofAsyncTask` to an immediate `MaybeTask.ofTask`. -/
public theorem ofAsyncTask_eq {α : Type} (task : AsyncTask α) (s : World) :
    Async.ofAsyncTask task s = ⟨.ofTask task, s⟩ := by
  unfold Async.ofAsyncTask
  exact Hydra.WP.BaseIO.pure_eq _ _

/-- Unfold `MaybeTask.get` on `MaybeTask.ofTask`. -/
public theorem maybeTask_ofTask_get {α : Type} (task : Task α) :
    (MaybeTask.ofTask task).get = task.get := by rfl

/-- Unfold `MaybeTask.get` on `MaybeTask.pure`. -/
public theorem maybeTask_pure_get {α : Type} (a : α) :
    (MaybeTask.pure a).get = a := by rfl

/-- Unfold `Async.ofIOTask` by splitting on the outer `IO` outcome. -/
public theorem ofIOTask_eq {α : Type} (x : IO (Task α)) (s : World) :
    Async.ofIOTask x s =
      (match (x.toBaseIO s).val with
       | .ok task => Async.ofAsyncTask (task.map Except.ok)
       | .error err => pure (f := _root_.BaseIO) (MaybeTask.pure (Except.error err))) (x.toBaseIO s).state := by
  unfold Async.ofIOTask
  exact bindEAsync (lift_baseIO_async x.toBaseIO s) _

/-- Reduce a `ContextAsync` bind after `liftM (EAsync.lift action)` when `action` succeeds. -/
public theorem bindIO {α β : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) (f : α → ContextAsync β) (ctx : CancellationContext) :
    ((liftM (EAsync.lift action) : ContextAsync α) >>= f) ctx s = f x ctx t := by
  have lifted : EAsync.lift action s = ⟨.pure (.ok x), t⟩ := by
    rw [lift_easync_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
  exact bindEAsync lifted (fun a => f a ctx)

/-- Reduce `tryCatch` in `ContextAsync` when the body succeeds immediately. -/
public theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  exact baseAsync_pure_eq _ _

/-- Reduce `tryCatch` in `Async` when the body succeeds immediately. -/
public theorem catchOk_async {α : Type} {action : Async α} {x : α}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : IO.Error → Async α) :
    (tryCatch action f) s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  exact baseAsync_pure_eq _ _

end Hydra.Web.Http.AsyncBridge
