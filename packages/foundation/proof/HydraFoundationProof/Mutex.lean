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
private theorem Mutex.atomically_BaseIO_eq {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (s : World) :
    m.atomically body s =
      let res := body (Mutex.ref m) (m.mutex.lock s).state
      .mk res.val (m.mutex.unlock res.state).state := by
  unfold Mutex.ref Std.Mutex.atomically
  rfl

/-- Exact `EIO` transition of `Std.Mutex.atomically`, unlocking on both `.ok` and `.error`. -/
private theorem Mutex.atomically_eq {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (s : World) :
    m.atomically body s =
      match body (Mutex.ref m) (m.mutex.lock s).state with
      | .ok r u => .ok r (m.mutex.unlock u).state
      | .error e u => .error e (m.mutex.unlock u).state := by
  unfold Mutex.ref Std.Mutex.atomically
  rw [EIO.tryFinally_eq, EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _)]
  cases body m.ref _ <;> simp only [EIO.lift_BaseIO_eq]

/-- Invert a successful `EIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_ok_iff {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (r : β) (s t : World) :
    m.atomically body s = .ok r t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .ok r u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_eq]
  cases body (Mutex.ref m) (m.mutex.lock s).state <;> simp [and_assoc, exists_and_left]

/-- Invert a failing `EIO` `Std.Mutex.atomically` call. -/
public theorem Mutex.atomically_error_iff {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (e : ε) (s t : World) :
    m.atomically body s = .error e t ↔
      ∃ u, body (Mutex.ref m) (m.mutex.lock s).state = .error e u ∧ (m.mutex.unlock u).state = t := by
  rw [Mutex.atomically_eq]
  cases body (Mutex.ref m) (m.mutex.lock s).state <;> simp [and_assoc, exists_and_left]

/-- Exact `BaseIO` transition of `Std.Mutex.tryAtomically`. -/
private theorem Mutex.tryAtomically_BaseIO_eq {α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α BaseIO β) (s : World) :
    m.tryAtomically body s =
      match m.mutex.tryLock s with
      | .mk false u => .mk none u
      | .mk true u =>
        let res := body (Mutex.ref m) u
        .mk (some res.val) (m.mutex.unlock res.state).state := by
  unfold Mutex.ref Std.Mutex.tryAtomically
  rw [BaseIO.bind_eq]
  change (if (m.mutex.tryLock s).val then tryFinally (some <$> body m.ref) m.mutex.unlock else pure none) (m.mutex.tryLock s).state = _
  cases m.mutex.tryLock s with
  | mk ok u => cases ok <;> simp [BaseIO.pure_eq, BaseIO.tryFinally_eq, BaseIO.map_eq]

/-- Exact `EIO` transition of `Std.Mutex.tryAtomically`. -/
private theorem Mutex.tryAtomically_eq {ε α β : Type} (m : Std.Mutex α)
    (body : Std.AtomicT α (EIO ε) β) (s : World) :
    m.tryAtomically body s =
      match m.mutex.tryLock s with
      | .mk false u => .ok none u
      | .mk true u =>
        match body (Mutex.ref m) u with
        | .ok r v => .ok (some r) (m.mutex.unlock v).state
        | .error e v => .error e (m.mutex.unlock v).state := by
  unfold Mutex.ref Std.Mutex.tryAtomically
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _)]
  cases m.mutex.tryLock s with
  | mk ok u =>
    cases ok <;> simp [EIO.pure_eq, EIO.tryFinally_eq, EIO.map_eq]
    cases body m.ref u <;> simp only [EIO.lift_BaseIO_eq]

/-- A successful atomic write is exactly the reference write, including its final world. -/
public theorem AtomicT.set_ok_iff {ε α : Type} {v : α} {r : IO.Ref α} {s t : World} :
    (set v : Std.AtomicT α (EIO ε) Unit) r s = .ok () t ↔ (r.set v : BaseIO Unit) s = .mk () t :=
  BaseIO.toEIO_eq_ok (x := (r.set v : BaseIO Unit))

/- `AtomicT` is `StateRefT' IO.RealWorld`, a reader of the cell, not of its contents.
Use the standard reader interpretation, leaving all reads and writes in the base monad. -/
section
variable {α β : Type} {m : Type → Type} {Pred EPosts : Type}
  [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]

public instance AtomicT.instWP : WP (Std.AtomicT α m β) β (IO.Ref α → Pred) EPosts :=
  inferInstanceAs (WP (ReaderT (IO.Ref α) m β) β (IO.Ref α → Pred) EPosts)

public instance AtomicT.instWPMonad : WPMonad (Std.AtomicT α m) (IO.Ref α → Pred) EPosts :=
  inferInstanceAs (WPMonad (ReaderT (IO.Ref α) m) (IO.Ref α → Pred) EPosts)

public instance AtomicT.instWPConjunctive (x : Std.AtomicT α m β) [base : ∀ r, WPConjunctive (x r)] :
    WPConjunctive x :=
  Std.WP.ReaderT.instWPConjunctive (x : ReaderT (IO.Ref α) m β) (base := base)

@[simp, grind =]
public theorem AtomicT.wp_apply_eq (x : Std.AtomicT α m β) (post : β → IO.Ref α → Pred)
    (eposts : EPosts) (r : IO.Ref α) :
    wp x post eposts r = wp (x r) (fun a => post a r) eposts :=
  Std.WP.ReaderT.wp_apply_eq x post eposts r

@[spec]
public theorem Spec.monadLift_AtomicT (x : m α) (post : α → IO.Ref β → Pred) (eposts : EPosts) :
    Triple (MonadLift.monadLift x : Std.AtomicT β m α)
      (fun r => wp x (fun a => post a r) eposts) post eposts :=
  Std.WP.Spec.monadLift_ReaderT x post

/-- Pointwise specifications for computations with a shared reference. -/
public theorem Triple.atomicT {x : Std.AtomicT α m β} {pre : IO.Ref α → Pred}
    {post : β → IO.Ref α → Pred} {eposts : EPosts}
    (h : ∀ r, Triple (x r) (pre r) (fun b => post b r) eposts) : Triple x pre post eposts :=
  Triple.intro fun r => by rw [AtomicT.wp_apply_eq]; exact (h r).le_wp
end

@[spec]
public theorem Spec.atomicT_get_BaseIO {α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (get : Std.AtomicT α BaseIO α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts :=
  Triple.atomicT fun r => Spec.stRef_get_BaseIO r (fun a => post a r) eposts

@[spec]
public theorem Spec.atomicT_set_BaseIO {α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (set v : Std.AtomicT α BaseIO Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts :=
  Triple.atomicT fun r => Spec.stRef_set_BaseIO r v (fun a => post a r) eposts

@[spec]
public theorem Spec.atomicT_modifyGet_BaseIO {α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (modifyGet f : Std.AtomicT α BaseIO β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts :=
  Triple.atomicT fun r => Spec.call_BaseIO (r.modifyGet f) (fun b => post b r) eposts

@[spec]
public theorem Spec.atomicT_get_EIO {ε α : Type}
    (post : α → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (get : Std.AtomicT α (EIO ε) α)
      (fun r s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a r u)
      post eposts :=
  Triple.atomicT fun r => Spec.stRef_get_EIO r (fun a => post a r) eposts

@[spec]
public theorem Spec.atomicT_set_EIO {ε α : Type} (v : α)
    (post : PUnit → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (set v : Std.AtomicT α (EIO ε) Unit)
      (fun r s => ∀ u, (r.set v : BaseIO Unit) s = .mk () u → post () r u)
      post eposts :=
  Triple.atomicT fun r => Spec.stRef_set_EIO r v (fun a => post a r) eposts

@[spec]
public theorem Spec.atomicT_modifyGet_EIO {ε α β : Type} (f : α → β × α)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (modifyGet f : Std.AtomicT α (EIO ε) β)
      (fun r s => ∀ b u, (r.modifyGet f : BaseIO β) s = .mk b u → post b r u)
      post eposts :=
  Triple.atomicT fun r => Triple.of_BaseIO_lift _ (Spec.call_BaseIO (r.modifyGet f) (fun b => post b r) estack⟨⟩)

@[spec]
public theorem Spec.atomicT_throw_EIO {ε α β : Type} (e : ε)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.throw e : Std.AtomicT α (EIO ε) β)
      (fun _ => eposts e) post eposts :=
  Triple.atomicT fun r => Spec.throw_EIO e (fun a => post a r) eposts

@[spec]
public theorem Spec.atomicT_tryCatch_EIO {ε α β : Type}
    (x : Std.AtomicT α (EIO ε) β) (h : ε → Std.AtomicT α (EIO ε) β)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.tryCatch x h)
      (fun r s => wp x post (fun e s' => wp (h e) post eposts r s') r s)
      post eposts :=
  Triple.atomicT fun r => by
    simp only [AtomicT.wp_apply_eq]
    exact Spec.tryCatch_EIO (x r) (fun e => h e r) (fun a => post a r) eposts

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
    Triple x (fun r s => ∀ a u, x r s = .mk a u → post a r u) post eposts :=
  Triple.atomicT fun r => Spec.call_BaseIO (x r) (fun b => post b r) eposts

@[spec low]
public theorem Spec.call_AtomicT_EIO {ε α β : Type} (x : Std.AtomicT α (EIO ε) β)
    (post : β → IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple x
      (fun r s => (∀ a u, x r s = .ok a u → post a r u) ∧ (∀ e u, x r s = .error e u → eposts e u))
      post eposts :=
  Triple.atomicT fun r => Spec.call_EIO (x r) (fun b => post b r) eposts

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
  exact hs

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
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.mutex_new_BaseIO a post estack⟨⟩)

end Hydra.WP
