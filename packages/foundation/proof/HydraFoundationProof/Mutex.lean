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
  | mk r' u =>
    rw [h] at ok
    obtain ⟨rfl, rfl⟩ := ST.Out.mk.inj ok
    exact ⟨u, rfl, rfl⟩

/-- Exact `BaseIO` characterization of `Std.Mutex.atomically`. -/
public theorem Mutex.atomically_BaseIO_ok_iff {α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α BaseIO β} {r : β} {s t : World} :
    m.atomically body s = .mk r t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .mk r u ∧ (m.mutex.unlock u).state = t := by
  constructor
  · exact Mutex.atomically_BaseIO_ok
  · rintro ⟨u, hbody, rfl⟩
    rw [Mutex.atomically_BaseIO_eq, hbody]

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
  | ok r' u =>
    rw [h] at ok
    obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj ok
    exact ⟨u, rfl, rfl⟩
  | error e u =>
    rw [h] at ok
    cases ok

/-- Exact `.ok` characterization of `Std.Mutex.atomically` in `EIO`. -/
public theorem Mutex.atomically_ok_iff {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {r : β} {s t : World} :
    m.atomically body s = .ok r t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .ok r u ∧ (m.mutex.unlock u).state = t := by
  constructor
  · exact Mutex.atomically_ok
  · rintro ⟨u, hbody, rfl⟩
    rw [Mutex.atomically_eq, hbody]

/-- Invert a failing `EIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_error {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {e : ε} {s t : World}
    (err : m.atomically body s = .error e t) :
    ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .error e u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_eq] at err
  cases h : body (Mutex.ref m) (m.mutex.lock s).state with
  | ok r u =>
    rw [h] at err
    cases err
  | error e' u =>
    rw [h] at err
    obtain ⟨rfl, rfl⟩ := EST.Out.error.inj err
    exact ⟨u, rfl, rfl⟩

/-- Exact `.error` characterization of `Std.Mutex.atomically` in `EIO`. -/
public theorem Mutex.atomically_error_iff {ε α β : Type} {m : Std.Mutex α}
    {body : Std.AtomicT α (EIO ε) β} {e : ε} {s t : World} :
    m.atomically body s = .error e t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .error e u ∧ (m.mutex.unlock u).state = t := by
  constructor
  · exact Mutex.atomically_error
  · rintro ⟨u, hbody, rfl⟩
    rw [Mutex.atomically_eq, hbody]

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

end Hydra.WP
