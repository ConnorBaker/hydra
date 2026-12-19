module

public import Std.Sync.Mutex
public import HydraFoundationProof.WP
import all Std.Sync.Mutex
import all Init.Control.StateRef
import all Init.System.IO
import all Init.System.ST

/-! `Std.Sync.Mutex` and `Std.AtomicT` (`StateRefT'`) lemmas and `Std.WP`
specifications, isolating `Std.Sync.Mutex` and `Init.Control.StateRef`
internals from downstream proof modules. -/

namespace Hydra.WP

open Lean.Order Std.WP

/-- Opaque projection to a mutex's underlying `IO.Ref`. -/
public noncomputable def Mutex.ref {α : Type} (m : Std.Mutex α) : IO.Ref α := m.ref

/-- Unfold `Std.Mutex.atomically` in any lifted monad using `Mutex.ref`. -/
public theorem Mutex.atomically_def {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    {α β : Type} (mtx : Std.Mutex α) (k : Std.AtomicT α m β) :
    mtx.atomically k = (try mtx.mutex.lock; k (Mutex.ref mtx) finally mtx.mutex.unlock) := by
  unfold Mutex.ref Std.Mutex.atomically
  rfl

/-- Unfold `Std.Mutex.tryAtomically` in any lifted monad using `Mutex.ref`. -/
public theorem Mutex.tryAtomically_def {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    {α β : Type} (mtx : Std.Mutex α) (k : Std.AtomicT α m β) :
    mtx.tryAtomically k = (do
      if ← mtx.mutex.tryLock then
        try some <$> k (Mutex.ref mtx) finally mtx.mutex.unlock
      else return none) := by
  unfold Mutex.ref Std.Mutex.tryAtomically
  rfl

/-- Unfold `Std.Mutex.atomicallyOnce` in any lifted monad. -/
public theorem Mutex.atomicallyOnce_def {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    {α β : Type} (mtx : Std.Mutex α) (condvar : Std.Condvar)
    (pred : Std.AtomicT α m Bool) (k : Std.AtomicT α m β) :
    mtx.atomicallyOnce condvar pred k =
      let _ : MonadLift BaseIO (Std.AtomicT α m) := ⟨liftM⟩
      mtx.atomically (do condvar.waitUntil mtx pred; k) := by
  unfold Std.Mutex.atomicallyOnce
  rfl

/-- Underlying `IO.Ref` created by `Std.Mutex.new a s`. -/
public theorem Mutex.new_val_ref {α : Type} (a : α) (s : World) :
    Mutex.ref (Std.Mutex.new a s).val = (IO.mkRef a s).val := by
  unfold Mutex.ref Std.Mutex.new
  dsimp only [Bind.bind, Functor.map, instMonadBaseIO, instMonadBaseIO._aux_13,
    instMonadBaseIO._aux_1, ST.bind, ST.pure]
  cases IO.mkRef a s
  cases Std.BaseMutex.new _
  rfl

/-- Underlying `BaseMutex` created by `Std.Mutex.new a s`. -/
public theorem Mutex.new_val_mutex {α : Type} (a : α) (s : World) :
    (Std.Mutex.new a s).val.mutex = (Std.BaseMutex.new (IO.mkRef a s).state).val := by
  unfold Std.Mutex.new
  dsimp only [Bind.bind, Functor.map, instMonadBaseIO, instMonadBaseIO._aux_13,
    instMonadBaseIO._aux_1, ST.bind, ST.pure]
  cases IO.mkRef a s
  cases Std.BaseMutex.new _
  rfl

/-- Final `World` token produced by `Std.Mutex.new a s`. -/
public theorem Mutex.new_state {α : Type} (a : α) (s : World) :
    (Std.Mutex.new a s).state = (Std.BaseMutex.new (IO.mkRef a s).state).state := by
  unfold Std.Mutex.new
  dsimp only [Bind.bind, Functor.map, instMonadBaseIO, instMonadBaseIO._aux_13,
    instMonadBaseIO._aux_1, ST.bind, ST.pure]
  cases IO.mkRef a s
  cases Std.BaseMutex.new _
  rfl

/-- Exact `BaseIO` transition of `Std.Mutex.atomically`. -/
public theorem Mutex.atomically_BaseIO_eq {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (s : World) :
    m.atomically body s =
      let res := body (Mutex.ref m) (m.mutex.lock s).state
      .mk res.val (m.mutex.unlock res.state).state := by
  unfold Mutex.ref Std.Mutex.atomically
  rfl

/-- Return value of a `BaseIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_BaseIO_val {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (s : World) :
    (m.atomically body s).val = (body (Mutex.ref m) (m.mutex.lock s).state).val := by
  rw [Mutex.atomically_BaseIO_eq]

/-- Invert a `BaseIO` `Std.Mutex.atomically` result `⟨r, t⟩`. -/
public theorem Mutex.atomically_BaseIO_ok {α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α BaseIO β} {r : β} {s t : World}
    (ok : m.atomically body s = .mk r t) :
    ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .mk r u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_BaseIO_eq] at ok
  cases h : body (Mutex.ref m) (m.mutex.lock s).state with
  | mk r' u => rw [h] at ok; obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj ok; exact ⟨u, rfl, rfl⟩

/-- Exact `BaseIO` characterization of `Std.Mutex.atomically`. -/
public theorem Mutex.atomically_BaseIO_ok_iff {α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α BaseIO β} {r : β} {s t : World} :
    m.atomically body s = .mk r t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .mk r u ∧ (m.mutex.unlock u).state = t :=
  ⟨Mutex.atomically_BaseIO_ok, fun ⟨_, hbody, ht⟩ => by
    rw [Mutex.atomically_BaseIO_eq, hbody]
    dsimp only
    rw [ht]⟩

/-- Exact `EIO` transition of `Std.Mutex.atomically`, unlocking on both `.ok` and `.error`. -/
public theorem Mutex.atomically_eq {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (s : World) :
    m.atomically body s =
      match body (Mutex.ref m) (m.mutex.lock s).state with
      | .ok r u => .ok r (m.mutex.unlock u).state
      | .error e u => .error e (m.mutex.unlock u).state := by
  unfold Mutex.ref Std.Mutex.atomically
  dsimp only [tryFinally, MonadFinally.tryFinally', instMonadFinallyEIO, instMonadFinallyEIO._aux_1,
    Functor.map, instMonadEIO, instMonadEIO._aux_1, instMonadEIO._aux_13,
    Bind.bind, EST.bind, Pure.pure, EST.pure,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, BaseIO.toEIO]
  cases m.mutex.lock s
  cases body m.ref _ <;> simp <;> cases m.mutex.unlock _ <;> rfl

/-- Invert a successful `EIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_ok {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {r : β} {s t : World}
    (ok : m.atomically body s = .ok r t) :
    ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .ok r u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_eq] at ok
  cases h : body (Mutex.ref m) (m.mutex.lock s).state with
  | ok r' u => rw [h] at ok; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj ok; exact ⟨u, rfl, rfl⟩
  | error e u => rw [h] at ok; cases ok

/-- Exact `.ok` characterization of `Std.Mutex.atomically` in `EIO`. -/
public theorem Mutex.atomically_ok_iff {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {r : β} {s t : World} :
    m.atomically body s = .ok r t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .ok r u ∧ (m.mutex.unlock u).state = t :=
  ⟨Mutex.atomically_ok, fun ⟨_, hbody, ht⟩ => by
    rw [Mutex.atomically_eq, hbody]
    exact congrArg (EST.Out.ok _) ht⟩

/-- Invert a failing `EIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_error {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {e : ε} {s t : World}
    (err : m.atomically body s = .error e t) :
    ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .error e u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_eq] at err
  cases h : body (Mutex.ref m) (m.mutex.lock s).state with
  | ok r u => rw [h] at err; cases err
  | error e' u => rw [h] at err; obtain ⟨rfl, rfl⟩ := EST.Out.error.inj err; exact ⟨u, rfl, rfl⟩

/-- Exact `.error` characterization of `Std.Mutex.atomically` in `EIO`. -/
public theorem Mutex.atomically_error_iff {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {e : ε} {s t : World} :
    m.atomically body s = .error e t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .error e u ∧ (m.mutex.unlock u).state = t :=
  ⟨Mutex.atomically_error, fun ⟨_, hbody, ht⟩ => by
    rw [Mutex.atomically_eq, hbody]
    exact congrArg (EST.Out.error _) ht⟩

/-- Exact `BaseIO` transition of `Std.Mutex.tryAtomically`. -/
public theorem Mutex.tryAtomically_BaseIO_eq {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (s : World) :
    m.tryAtomically body s =
      match m.mutex.tryLock s with
      | .mk false u => .mk none u
      | .mk true u =>
        let res := body (Mutex.ref m) u
        .mk (some res.val) (m.mutex.unlock res.state).state := by
  unfold Mutex.ref Std.Mutex.tryAtomically
  dsimp only [Bind.bind, ST.bind, Pure.pure, ST.pure, Functor.map,
    instMonadBaseIO, instMonadBaseIO._aux_1, instMonadBaseIO._aux_13, instMonadBaseIO._aux_5,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    tryFinally, MonadFinally.tryFinally', instMonadFinallyBaseIO]
  cases m.mutex.tryLock s with
  | mk ok u =>
    cases ok <;> dsimp only
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]
      unfold instMonadFinallyBaseIO._aux_1 ST.bind ST.pure
      cases hbody : body m.ref u with
      | mk b v => simp [hbody]; rfl

/-- Exact `EIO` transition of `Std.Mutex.tryAtomically`. -/
public theorem Mutex.tryAtomically_eq {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (s : World) :
    m.tryAtomically body s =
      match m.mutex.tryLock s with
      | .mk false u => .ok none u
      | .mk true u =>
        match body (Mutex.ref m) u with
        | .ok r v => .ok (some r) (m.mutex.unlock v).state
        | .error e v => .error e (m.mutex.unlock v).state := by
  unfold Mutex.ref Std.Mutex.tryAtomically
  dsimp only [tryFinally, MonadFinally.tryFinally', instMonadFinallyEIO,
    Functor.map, instMonadEIO, instMonadEIO._aux_1, instMonadEIO._aux_13, instMonadEIO._aux_5,
    Bind.bind, EST.bind, Pure.pure, EST.pure,
    liftM, MonadLiftT.monadLift, MonadLift.monadLift, BaseIO.toEIO]
  cases m.mutex.tryLock s with
  | mk ok u =>
    cases ok <;> dsimp only
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]
      unfold instMonadFinallyEIO._aux_1 EST.bind EST.pure BaseIO.toEIO
      cases hbody : body m.ref u <;> simp [hbody] <;> rfl

/-- Evaluate `Std.AtomicT` bind by passing the shared reference to both steps. -/
public theorem AtomicT.bind_apply {α β γ : Type} {m : Type → Type} [Monad m]
    (x : Std.AtomicT α m β) (f : β → Std.AtomicT α m γ) (r : IO.Ref α) :
    (x >>= f) r = x r >>= fun b => f b r := rfl

/-- Evaluate a `Std.AtomicT α (EIO ε)` bind after the first step returns `.ok b u`. -/
public theorem AtomicT.bind_of_ok {ε α β γ : Type} {r : IO.Ref α}
    {x : Std.AtomicT α (EIO ε) β} {b : β} {s u : World}
    (f : β → Std.AtomicT α (EIO ε) γ) (h : x r s = .ok b u) :
    (x >>= f) r s = f b r u :=
  EIO.bind_of_ok (fun i => f i r) h

/-- Evaluate a `Std.AtomicT α (EIO ε)` bind after the first step returns `.error e u`. -/
public theorem AtomicT.bind_of_error {ε α β γ : Type} {r : IO.Ref α}
    {x : Std.AtomicT α (EIO ε) β} {e : ε} {s u : World}
    (f : β → Std.AtomicT α (EIO ε) γ) (h : x r s = .error e u) :
    (x >>= f) r s = .error e u :=
  EIO.bind_of_error (fun i => f i r) h

/-- Invert a successful `Std.AtomicT α (EIO ε)` bind. -/
public theorem AtomicT.bind_ok {ε α β γ : Type} {r : IO.Ref α}
    {x : Std.AtomicT α (EIO ε) β} {f : β → Std.AtomicT α (EIO ε) γ}
    {c : γ} {s t : World} :
    (x >>= f) r s = .ok c t ↔ ∃ b u, x r s = .ok b u ∧ f b r u = .ok c t := by
  change EST.bind (x r) (fun b => f b r) s = .ok c t ↔ _
  unfold EST.bind
  cases x r s <;> simp [and_assoc]

/-- Invert a failing `Std.AtomicT α (EIO ε)` bind. -/
public theorem AtomicT.bind_error {ε α β γ : Type} {r : IO.Ref α}
    {x : Std.AtomicT α (EIO ε) β} {f : β → Std.AtomicT α (EIO ε) γ}
    {e : ε} {s t : World} :
    (x >>= f) r s = .error e t ↔ x r s = .error e t ∨ ∃ b u, x r s = .ok b u ∧ f b r u = .error e t := by
  change EST.bind (x r) (fun b => f b r) s = .error e t ↔ _
  unfold EST.bind
  cases x r s <;> simp [and_assoc]

/-- Unfold `get` on `Std.AtomicT` to `IO.Ref.get`. -/
public theorem AtomicT.get_apply {α : Type} {m : Type → Type} [MonadLiftT (ST IO.RealWorld) m]
    (r : IO.Ref α) :
    (get : Std.AtomicT α m α) r = r.get := by
  change StateRefT'.get r = r.get
  unfold StateRefT'.get
  rfl

/-- Unfold `set` on `Std.AtomicT` to `IO.Ref.set`. -/
public theorem AtomicT.set_apply {α : Type} {m : Type → Type} [MonadLiftT (ST IO.RealWorld) m]
    (v : α) (r : IO.Ref α) :
    (set v : Std.AtomicT α m Unit) r = r.set v := by
  change StateRefT'.set v r = r.set v
  unfold StateRefT'.set
  rfl

/-- Unfold `modifyGet` on `Std.AtomicT` to `IO.Ref.modifyGet`. -/
public theorem AtomicT.modifyGet_apply {α β : Type} {m : Type → Type} [MonadLiftT (ST IO.RealWorld) m]
    (f : α → β × α) (r : IO.Ref α) :
    (modifyGet f : Std.AtomicT α m β) r = r.modifyGet f := by
  change StateRefT'.modifyGet f r = r.modifyGet f
  unfold StateRefT'.modifyGet
  rfl

/-- Unfold `modify` on `Std.AtomicT` to `IO.Ref.modifyGet`. -/
public theorem AtomicT.modify_apply {α : Type} {m : Type → Type} [MonadLiftT (ST IO.RealWorld) m]
    (f : α → α) (r : IO.Ref α) :
    (modify f : Std.AtomicT α m Unit) r = r.modifyGet fun a => ((), f a) := by
  change StateRefT'.modifyGet (fun a => ((), f a)) r = _
  unfold StateRefT'.modifyGet
  rfl

/-- Unfold `pure` on `Std.AtomicT`. -/
public theorem AtomicT.pure_apply {α β : Type} {m : Type → Type} [Monad m]
    (a : β) (r : IO.Ref α) :
    (pure a : Std.AtomicT α m β) r = pure a := rfl

/-- Unfold `liftM` on `Std.AtomicT`. -/
public theorem AtomicT.lift_apply {α β : Type} {m : Type → Type}
    (x : m β) (r : IO.Ref α) :
    (liftM x : Std.AtomicT α m β) r = x := by rfl

/-- Unfold `f <$> x` on `Std.AtomicT`. -/
public theorem AtomicT.map_apply {α β γ : Type} {m : Type → Type} [Monad m]
    (f : β → γ) (x : Std.AtomicT α m β) (r : IO.Ref α) :
    (f <$> x : Std.AtomicT α m γ) r = f <$> x r := rfl

/-- Evaluate `pure` on `Std.AtomicT α BaseIO`. -/
public theorem AtomicT.pure_BaseIO_eq {α β : Type} (a : β) (r : IO.Ref α) (s : World) :
    (pure a : Std.AtomicT α BaseIO β) r s = .mk a s := by
  rw [AtomicT.pure_apply]
  change ST.pure a s = .mk a s
  rfl

/-- Evaluate `pure` on `Std.AtomicT α (EIO ε)`. -/
public theorem AtomicT.pure_eq {ε α β : Type} (a : β) (r : IO.Ref α) (s : World) :
    (pure a : Std.AtomicT α (EIO ε) β) r s = .ok a s := by
  rw [AtomicT.pure_apply]
  change EST.pure a s = .ok a s
  rfl

/-- Invert a successful `pure` on `Std.AtomicT α (EIO ε)`. -/
public theorem AtomicT.pure_ok {ε α β : Type} {a b : β} {r : IO.Ref α} {s t : World}
    (h : (pure a : Std.AtomicT α (EIO ε) β) r s = .ok b t) : a = b ∧ s = t := by
  rw [AtomicT.pure_eq] at h
  exact EST.Out.ok.inj h

/-- Evaluate `(pure x >>= f)` on `Std.AtomicT α (EIO ε)`. -/
public theorem AtomicT.pure_bind_eq {ε α β γ : Type} (x : β)
    (f : β → Std.AtomicT α (EIO ε) γ) (r : IO.Ref α) (s : World) :
    (pure x >>= f) r s = f x r s := by
  rw [AtomicT.bind_apply, AtomicT.pure_apply]
  exact EIO.bind_of_ok (fun b => f b r) (AtomicT.pure_eq x r s)

/-- Invert `(liftM x : Std.AtomicT α BaseIO β) r s = .mk b t`. -/
public theorem AtomicT.lift_BaseIO_ok {α β : Type} {x : BaseIO β} {r : IO.Ref α} {b : β}
    {s t : World} (h : (liftM x : Std.AtomicT α BaseIO β) r s = .mk b t) : x s = .mk b t :=
  h

/-- Evaluate `(liftM x : Std.AtomicT α (EIO ε) β)` when `x : BaseIO β`. -/
public theorem AtomicT.lift_BaseIO_EIO_eq {ε α β : Type} (x : BaseIO β) (r : IO.Ref α) (s : World) :
    (liftM x : Std.AtomicT α (EIO ε) β) r s = .ok (x s).val (x s).state := by
  change BaseIO.toEIO x s = _
  unfold BaseIO.toEIO
  cases x s
  rfl

/-- Invert `(liftM x : Std.AtomicT α (EIO ε) β) r s = .ok b t` when `x : BaseIO β`. -/
public theorem AtomicT.lift_BaseIO_EIO_ok {ε α β : Type} {x : BaseIO β} {r : IO.Ref α} {b : β}
    {s t : World} (h : (liftM x : Std.AtomicT α (EIO ε) β) r s = .ok b t) : x s = .mk b t := by
  rw [AtomicT.lift_BaseIO_EIO_eq] at h
  cases hx : x s with
  | mk a u => rw [hx] at h; obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h; rfl

/-- Evaluate `(liftM x : Std.AtomicT α (EIO ε) β)` when `x : EIO ε β`. -/
public theorem AtomicT.lift_EIO_eq {ε α β : Type} (x : EIO ε β) (r : IO.Ref α) (s : World) :
    (liftM x : Std.AtomicT α (EIO ε) β) r s = x s := by rfl

/-- Invert `(liftM x : Std.AtomicT α (EIO ε) β) r s = .ok b t` when `x : EIO ε β`. -/
public theorem AtomicT.lift_EIO_ok {ε α β : Type} {x : EIO ε β} {r : IO.Ref α} {b : β}
    {s t : World} (h : (liftM x : Std.AtomicT α (EIO ε) β) r s = .ok b t) : x s = .ok b t := h

/-- Invert `(Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α (EIO ε) (Option β)) r s = .ok (some b) t`. -/
public theorem AtomicT.some_mapM_lift_EIO_ok {ε α β : Type} {x : EIO ε β} {r : IO.Ref α}
    {p : Option β} {s t : World}
    (h : (Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α (EIO ε) (Option β)) r s = .ok p t) :
    ∃ b, p = some b ∧ x s = .ok b t := by
  change (some <$> x) s = .ok p t at h
  rw [map_eq_pure_bind] at h
  cases hx : x s with
  | error e u => rw [EIO.bind_of_error _ hx] at h; cases h
  | ok b u =>
    rw [EIO.bind_of_ok _ hx] at h
    change EST.pure (some b) u = .ok p t at h
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
    exact ⟨b, rfl, rfl⟩

/-- Construct `(Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α (EIO ε) (Option β)) r s = .ok (some b) t`. -/
public theorem AtomicT.some_mapM_lift_EIO_of_ok {ε α β : Type} {x : EIO ε β} {r : IO.Ref α}
    {b : β} {s t : World} (h : x s = .ok b t) :
    (Option.mapM (fun x' => liftM x') (some x) : Std.AtomicT α (EIO ε) (Option β)) r s =
      .ok (some b) t := by
  change (some <$> x) s = .ok (some b) t
  rw [map_eq_pure_bind, EIO.bind_of_ok _ h]
  rfl

/-- Return value of `(f <$> (liftM x : Std.AtomicT α BaseIO β)) r s`. -/
public theorem AtomicT.map_lift_BaseIO_val {α β γ : Type} (f : β → γ) (x : BaseIO β)
    (r : IO.Ref α) (s : World) :
    ((f <$> (liftM x : Std.AtomicT α BaseIO β)) r s).val = f (x s).val := by
  rw [AtomicT.map_apply, AtomicT.lift_apply, map_eq_pure_bind]
  change ((ST.bind x fun b => ST.pure (f b)) s).val = f (x s).val
  unfold ST.bind ST.pure
  cases x s
  rfl

/-- Contradiction when `(f <$> x : Std.AtomicT α (EIO ε) γ) r s = .ok c t` and `∀ b, f b ≠ c`. -/
public theorem AtomicT.map_ne_absurd {ε α β γ : Type} {f : β → γ} {x : Std.AtomicT α (EIO ε) β}
    {r : IO.Ref α} {s t : World} {c : γ}
    (h : (f <$> x) r s = .ok c t) (hne : ∀ b, f b ≠ c) : False := by
  rw [AtomicT.map_apply, map_eq_pure_bind] at h
  cases hx : x r s with
  | error e u => rw [EIO.bind_of_error _ hx] at h; cases h
  | ok b u =>
    rw [EIO.bind_of_ok _ hx] at h
    change EST.pure (f b) u = .ok c t at h
    obtain ⟨hc, _⟩ := EST.Out.ok.inj h
    exact hne b hc

/-- Construct `(get : Std.AtomicT α (EIO ε) α) r s = .ok v t` from `(r.get : BaseIO α) s = .mk v t`. -/
public theorem AtomicT.get_EIO_of_mk {ε α : Type} {r : IO.Ref α} {v : α} {s t : World}
    (h : (r.get : BaseIO α) s = .mk v t) :
    (get : Std.AtomicT α (EIO ε) α) r s = .ok v t := by
  rw [AtomicT.get_apply]
  change BaseIO.toEIO (r.get : BaseIO α) s = .ok v t
  unfold BaseIO.toEIO
  rw [h]

/-- Evaluate `(set v : Std.AtomicT α (EIO ε) Unit) r s`. -/
public theorem AtomicT.set_EIO_eq {ε α : Type} (v : α) (r : IO.Ref α) (s : World) :
    (set v : Std.AtomicT α (EIO ε) Unit) r s = .ok () ((r.set v : BaseIO Unit) s).state := by
  rw [AtomicT.set_apply]
  change BaseIO.toEIO (r.set v : BaseIO Unit) s = _
  unfold BaseIO.toEIO
  cases (r.set v : BaseIO Unit) s with
  | mk u w => cases u; rfl

/-- Recover the underlying `BaseIO` read from a `Std.AtomicT α (EIO ε)` `get`. -/
public theorem AtomicT.get_ok {ε α : Type} {r : IO.Ref α} {v : α} {s t : World}
    (h : (get : Std.AtomicT α (EIO ε) α) r s = .ok v t) :
    (r.get : BaseIO α) s = .mk v t := by
  rw [AtomicT.get_apply] at h
  change BaseIO.toEIO (r.get : BaseIO α) s = .ok v t at h
  unfold BaseIO.toEIO at h
  cases hget : (r.get : BaseIO α) s with
  | mk a u =>
    rw [hget] at h
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
    rfl

/-- Recover the underlying `BaseIO` write from a `Std.AtomicT α (EIO ε)` `set`. -/
public theorem AtomicT.set_ok {ε α : Type} {r : IO.Ref α} {v : α} {s t : World}
    (h : (set v : Std.AtomicT α (EIO ε) Unit) r s = .ok () t) :
    (r.set v : BaseIO Unit) s = .mk () t := by
  rw [AtomicT.set_apply] at h
  change BaseIO.toEIO (r.set v : BaseIO Unit) s = .ok () t at h
  unfold BaseIO.toEIO at h
  cases hset : (r.set v : BaseIO Unit) s with
  | mk a u =>
    cases a
    rw [hset] at h
    obtain ⟨_, rfl⟩ := EST.Out.ok.inj h
    rfl

public instance AtomicT.instWP {α β : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts] :
    WP (Std.AtomicT α m β) β (IO.Ref α → Pred) EPosts where
  trans x := PredTrans.mk (fun post eposts r => wp (x r) (fun a => post a r) eposts)
    fun hpost heposts r => WP.wp_monotone (fun a => hpost a r) heposts

/-- Unfold `wp` on a `Std.AtomicT` action to its underlying monad at `r`. -/
@[simp, grind =]
public theorem AtomicT.wp_apply_eq {α β : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    (x : Std.AtomicT α m β) (post : β → IO.Ref α → Pred) (eposts : EPosts) (r : IO.Ref α) :
    wp x post eposts r = wp (x r) (fun a => post a r) eposts := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance AtomicT.instWPMonad {α : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts] :
    WPMonad (Std.AtomicT α m) (IO.Ref α → Pred) EPosts where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts r := by
    rw [AtomicT.wp_apply_eq]
    exact WPMonad.pure_le_wp_pure x (fun a => post a r) eposts
  bind_le_wp_bind x f post eposts r := by
    rw [AtomicT.wp_apply_eq, AtomicT.wp_apply_eq]
    have hb : (x >>= f) r = x r >>= fun a => f a r := rfl
    have hf : (fun a => wp (f a) post eposts r) = (fun a => wp (f a r) (fun b => post b r) eposts) :=
      funext fun a => AtomicT.wp_apply_eq (f a) post eposts r
    rw [hb, hf]
    exact WPMonad.bind_le_wp_bind (x r) (fun a => f a r) (fun a => post a r) eposts

public instance AtomicT.instWPConjunctive {α β : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    (x : Std.AtomicT α m β) [∀ r, WPConjunctive (x r)] : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ r := by
    simp only [WP.trans_apply_eq, AtomicT.wp_apply_eq, meet_apply]
    have h := (inferInstance : WPConjunctive (x r)).wp_meet_wp_le (fun a => Q₁ a r) (fun a => Q₂ a r) E₁ E₂
    have heq : ((fun a => Q₁ a r) ⊓ (fun a => Q₂ a r)) = (fun a => Q₁ a r ⊓ Q₂ a r) :=
      funext fun _ => meet_apply _ _ _
    simp only [WP.trans_apply_eq, heq] at h
    exact h

@[spec]
public theorem Spec.atomicT_get_BaseIO {α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (get : Std.AtomicT α BaseIO α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq]
  change match (r.get : BaseIO α) s with | .mk a u => post a r u
  cases hget : (r.get : BaseIO α) s with
  | mk a u => exact h a u hget

@[spec]
public theorem Spec.stateRefT_get_BaseIO {α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (StateRefT'.get : Std.AtomicT α BaseIO α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts :=
  Spec.atomicT_get_BaseIO post eposts

@[spec]
public theorem Spec.atomicT_set_BaseIO {α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (set v : Std.AtomicT α BaseIO Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq]
  change match (r.set v : BaseIO Unit) s with | .mk () u => post () r u
  cases hset : (r.set v : BaseIO Unit) s with
  | mk a u => cases a; exact h u hset

@[spec]
public theorem Spec.stateRefT_set_BaseIO {α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (StateRefT'.set v : Std.AtomicT α BaseIO Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts :=
  Spec.atomicT_set_BaseIO v post eposts

@[spec]
public theorem Spec.atomicT_modifyGet_BaseIO {α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (modifyGet f : Std.AtomicT α BaseIO β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq]
  change match (r.modifyGet f : BaseIO β) s with | .mk b u => post b r u
  cases hmod : (r.modifyGet f : BaseIO β) s with
  | mk b u => exact h b u hmod

@[spec]
public theorem Spec.stateRefT_modifyGet_BaseIO {α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (StateRefT'.modifyGet f : Std.AtomicT α BaseIO β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts :=
  Spec.atomicT_modifyGet_BaseIO f post eposts

@[spec]
public theorem Spec.atomicT_get_EIO {ε α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (get : Std.AtomicT α (EIO ε) α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq]
  change match BaseIO.toEIO (r.get : BaseIO α) s with | .ok a u => post a r u | .error e u => eposts e u
  unfold BaseIO.toEIO
  cases hget : (r.get : BaseIO α) s with
  | mk a u => exact h a u hget

@[spec]
public theorem Spec.stateRefT_get_EIO {ε α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (StateRefT'.get : Std.AtomicT α (EIO ε) α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts :=
  Spec.atomicT_get_EIO post eposts

@[spec]
public theorem Spec.atomicT_set_EIO {ε α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (set v : Std.AtomicT α (EIO ε) Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq]
  change match BaseIO.toEIO (r.set v : BaseIO Unit) s with | .ok () u => post () r u | .error e u => eposts e u
  unfold BaseIO.toEIO
  cases hset : (r.set v : BaseIO Unit) s with
  | mk a u => cases a; exact h u hset

@[spec]
public theorem Spec.stateRefT_set_EIO {ε α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (StateRefT'.set v : Std.AtomicT α (EIO ε) Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts :=
  Spec.atomicT_set_EIO v post eposts

@[spec]
public theorem Spec.atomicT_modifyGet_EIO {ε α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (modifyGet f : Std.AtomicT α (EIO ε) β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq]
  change match BaseIO.toEIO (r.modifyGet f : BaseIO β) s with | .ok b u => post b r u | .error e u => eposts e u
  unfold BaseIO.toEIO
  cases hmod : (r.modifyGet f : BaseIO β) s with
  | mk b u => exact h b u hmod

@[spec]
public theorem Spec.stateRefT_modifyGet_EIO {ε α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (StateRefT'.modifyGet f : Std.AtomicT α (EIO ε) β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts :=
  Spec.atomicT_modifyGet_EIO f post eposts

@[spec]
public theorem Spec.monadLift_AtomicT {α β : Type} {m : Type → Type} {Pred EPosts : Type}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    (x : m α) (post : α → IO.Ref β → Pred) (eposts : EPosts) :
    Triple (MonadLift.monadLift x : Std.AtomicT β m α)
      (fun r => wp x (fun a => post a r) eposts)
      post eposts := by
  refine Triple.intro fun r => ?_
  rw [AtomicT.wp_apply_eq]
  exact PartialOrder.rel_refl

@[spec]
public theorem Spec.atomicT_throw_EIO {ε α β : Type} (e : ε)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.throw e : Std.AtomicT α (EIO ε) β)
      (fun _ => eposts e) post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq]
  exact h

@[spec]
public theorem Spec.atomicT_tryCatch_EIO {ε α β : Type}
    (x : Std.AtomicT α (EIO ε) β) (h : ε → Std.AtomicT α (EIO ε) β)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.tryCatch x h)
      (fun r s => wp x post (fun e s' => wp (h e) post eposts r s') r s)
      post eposts := by
  refine Triple.intro fun r s hs => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq] at hs ⊢
  change match EST.tryCatch (x r) (fun e => h e r) s with | .ok a s' => post a r s' | .error e s' => eposts e s'
  unfold EST.tryCatch
  cases hxr : x r s with
  | ok a s' => rw [hxr] at hs; exact hs
  | error e s' =>
    rw [hxr] at hs
    dsimp only at hs
    rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq] at hs
    exact hs

@[spec]
public theorem Spec.atomicT_tryCatch_MonadExcept_EIO {ε α β : Type}
    (x : Std.AtomicT α (EIO ε) β) (h : ε → Std.AtomicT α (EIO ε) β)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun r s => wp x post (fun e s' => wp (h e) post eposts r s') r s)
      post eposts :=
  Spec.atomicT_tryCatch_EIO x h post eposts

@[spec low]
public theorem Spec.call_AtomicT_BaseIO {α β : Type} (x : Std.AtomicT α BaseIO β)
    (post : β → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple x (fun r s => ∀ a u, x r s = .mk a u → post a r u) post eposts := by
  refine Triple.intro fun r s h => ?_
  rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq]
  cases hxs : x r s with
  | mk a u => exact h a u hxs

@[spec low]
public theorem Spec.call_AtomicT_EIO {ε α β : Type} (x : Std.AtomicT α (EIO ε) β)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple x
      (fun r s => (∀ a u, x r s = .ok a u → post a r u) ∧ (∀ e u, x r s = .error e u → eposts e u))
      post eposts := by
  refine Triple.intro fun r s ⟨hok, herr⟩ => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq]
  cases hxs : x r s with
  | ok a u => exact hok a u hxs
  | error e u => exact herr e u hxs

@[spec]
public theorem Spec.atomically_BaseIO {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (post : β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (m.atomically body)
      (fun s => wp body (fun b _ u => post b (m.mutex.unlock u).state) estack⟨⟩
        (Mutex.ref m) (m.mutex.lock s).state)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq] at hs
  rw [BaseIO.wp_apply_eq, Mutex.atomically_BaseIO_eq]
  cases hbody : body (Mutex.ref m) (m.mutex.lock s).state with
  | mk b u => rw [hbody] at hs; exact hs

@[spec]
public theorem Spec.atomically_EIO {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (post : β → World → Prop) (eposts : ε → World → Prop) :
    Triple (m.atomically body)
      (fun s => wp body
        (fun b _ u => post b (m.mutex.unlock u).state)
        (fun e u => eposts e (m.mutex.unlock u).state)
        (Mutex.ref m) (m.mutex.lock s).state)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq] at hs
  rw [EIO.wp_apply_eq, Mutex.atomically_eq]
  cases hbody : body (Mutex.ref m) (m.mutex.lock s).state with
  | ok b u => rw [hbody] at hs; exact hs
  | error e u => rw [hbody] at hs; exact hs

@[spec]
public theorem Spec.tryAtomically_BaseIO {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (post : Option β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (m.tryAtomically body)
      (fun s => match m.mutex.tryLock s with
        | .mk false u => post none u
        | .mk true u =>
          wp body (fun b _ v => post (some b) (m.mutex.unlock v).state) estack⟨⟩ (Mutex.ref m) u)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [BaseIO.wp_apply_eq, Mutex.tryAtomically_BaseIO_eq]
  cases htry : m.mutex.tryLock s with
  | mk ok u =>
    rw [htry] at hs
    cases ok <;> dsimp only at hs ⊢
    · exact hs
    · rw [AtomicT.wp_apply_eq, BaseIO.wp_apply_eq] at hs
      cases hbody : body (Mutex.ref m) u with
      | mk b v => rw [hbody] at hs; exact hs

@[spec]
public theorem Spec.tryAtomically_EIO {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (post : Option β → World → Prop) (eposts : ε → World → Prop) :
    Triple (m.tryAtomically body)
      (fun s => match m.mutex.tryLock s with
        | .mk false u => post none u
        | .mk true u =>
          wp body
            (fun b _ v => post (some b) (m.mutex.unlock v).state)
            (fun e v => eposts e (m.mutex.unlock v).state)
            (Mutex.ref m) u)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq, Mutex.tryAtomically_eq]
  cases htry : m.mutex.tryLock s with
  | mk ok u =>
    rw [htry] at hs
    cases ok <;> dsimp only at hs ⊢
    · exact hs
    · rw [AtomicT.wp_apply_eq, EIO.wp_apply_eq] at hs
      cases hbody : body (Mutex.ref m) u with
      | ok b v => rw [hbody] at hs; exact hs
      | error e v => rw [hbody] at hs; exact hs

@[spec]
public theorem Spec.mutex_new_BaseIO {α : Type} (a : α)
    (post : Std.Mutex α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (Std.Mutex.new a)
      (fun s => ∀ m u, Std.Mutex.new a s = .mk m u → post m u)
      post eposts :=
  Spec.call_BaseIO (Std.Mutex.new a) post eposts

@[spec]
public theorem Spec.mutex_new_EIO {ε α : Type} (a : α)
    (post : Std.Mutex α → World → Prop) (eposts : ε → World → Prop) :
    Triple (liftM (Std.Mutex.new a) : EIO ε (Std.Mutex α))
      (fun s => ∀ m u, Std.Mutex.new a s = .mk m u → post m u)
      post eposts := by
  refine Triple.intro fun s h => ?_
  apply (Spec.monadLift_BaseIO_EIO (ε := ε) (Std.Mutex.new a) post eposts).le_wp s
  rw [BaseIO.wp_apply_eq]
  cases hm : Std.Mutex.new a s with
  | mk m u => exact h m u hm

end Hydra.WP
