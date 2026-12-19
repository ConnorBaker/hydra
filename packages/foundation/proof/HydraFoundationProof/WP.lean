module

public import Std.WP
public import Init.System.IO
public import Init.System.ST
import all Init.System.IO
import all Init.System.ST

/-! Weakest-precondition (`Std.WP`) support for `EST`, `EIO`, and `BaseIO`
over opaque `WorldToken` / `World` tokens, enabling `vcgen`-based proofs
without exposing private `Init.System.IO` / `Init.System.ST` internals. -/

namespace Hydra.WP

open Lean.Order Std.WP

attribute [scoped instance] Std.Internal.Order.instPartialOrderProp
  Std.Internal.Order.instCompleteLatticeProp Lean.Order.instCCPOOfCompleteLattice

/-- Opaque state token for an `EST` / `ST` state thread. -/
public abbrev WorldToken (σ : Type) := ST.Internal.Void σ

/-- Opaque world token for `IO`, `EIO`, and `BaseIO`. -/
public abbrev World := WorldToken IO.RealWorld

public instance {ε σ : Type} : LawfulMonad (EST ε σ) := by
  refine LawfulMonad.mk' (EST ε σ) ?_ ?_ ?_
  · intro α x; funext s
    show EST.bind x EST.pure s = x s
    unfold EST.bind EST.pure
    cases x s <;> rfl
  · intro α β a f; funext s; rfl
  · intro α β γ x f g; funext s
    show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
    unfold EST.bind
    cases x s <;> rfl

public instance {ε : Type} : LawfulMonad (EIO ε) := by
  refine LawfulMonad.mk' (EIO ε) ?_ ?_ ?_
  · intro α x; funext s
    show EST.bind x EST.pure s = x s
    unfold EST.bind EST.pure
    cases x s <;> rfl
  · intro α β a f; funext s; rfl
  · intro α β γ x f g; funext s
    show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
    unfold EST.bind
    cases x s <;> rfl

public instance : LawfulMonad BaseIO := by
  refine LawfulMonad.mk' BaseIO ?_ ?_ ?_
  · intro α x; funext s
    show ST.bind x ST.pure s = x s
    unfold ST.bind ST.pure
    cases x s; rfl
  · intro α β a f; funext s; rfl
  · intro α β γ x f g; funext s
    show ST.bind (ST.bind x f) g s = ST.bind x (fun a => ST.bind (f a) g) s
    unfold ST.bind
    cases x s; rfl

public instance EST.wpInst {ε σ α : Type} :
    WP (EST ε σ α) α (WorldToken σ → Prop) (ε → WorldToken σ → Prop) where
  trans x := PredTrans.mk (fun post eposts s => match x s with
    | .ok a s' => post a s'
    | .error e s' => eposts e s') fun hpost heposts s => by
    cases hxs : x s with
    | ok a s' => simpa [hxs] using hpost a s'
    | error e s' => simpa [hxs] using heposts e s'

/-- Unfold `wp` on an `EST` action directly to its `EST.Out` match. -/
public theorem EST.wp_apply_eq {ε σ α : Type} (x : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) (s : WorldToken σ) :
    wp x post eposts s = match x s with
      | .ok a s' => post a s'
      | .error e s' => eposts e s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance EST.instWPMonad {ε σ : Type} :
    WPMonad (EST ε σ) (WorldToken σ → Prop) (ε → WorldToken σ → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [EST.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [EST.wp_apply_eq, EST.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .ok a s' => f a s' | .error e s' => .error e s' := by
      show EST.bind x f s = _; unfold EST.bind; cases x s <;> rfl
    rw [hbind]
    cases hxs : x s with
    | ok a s' => dsimp only; rw [EST.wp_apply_eq]; exact id
    | error e s' => exact id

public instance EST.instWPConjunctive {ε σ α : Type} (x : EST ε σ α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, EST.wp_apply_eq, meet_apply]
    cases x s <;> exact PartialOrder.rel_refl

public instance EIO.wpInst {ε α : Type} : WP (EIO ε α) α (World → Prop) (ε → World → Prop) where
  trans x := PredTrans.mk (fun post eposts s => match x s with
    | .ok a s' => post a s'
    | .error e s' => eposts e s') fun hpost heposts s => by
    cases hxs : x s with
    | ok a s' => simpa [hxs] using hpost a s'
    | error e s' => simpa [hxs] using heposts e s'

/-- Unfold `wp` on an `EIO` action directly to its `EST.Out` match. -/
public theorem EIO.wp_apply_eq {ε α : Type} (x : EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) (s : World) :
    wp x post eposts s = match x s with
      | .ok a s' => post a s'
      | .error e s' => eposts e s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance EIO.instWPMonad {ε : Type} : WPMonad (EIO ε) (World → Prop) (ε → World → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [EIO.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [EIO.wp_apply_eq, EIO.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .ok a s' => f a s' | .error e s' => .error e s' := by
      show EST.bind x f s = _; unfold EST.bind; cases x s <;> rfl
    rw [hbind]
    cases hxs : x s with
    | ok a s' => dsimp only; rw [EIO.wp_apply_eq]; exact id
    | error e s' => exact id

public instance EIO.instWPConjunctive {ε α : Type} (x : EIO ε α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, EIO.wp_apply_eq, meet_apply]
    cases x s <;> exact PartialOrder.rel_refl

public instance BaseIO.wpInst {α : Type} : WP (BaseIO α) α (World → Prop) EStack⟨⟩ where
  trans x := PredTrans.mk (fun post _ s => match x s with | .mk a s' => post a s') fun hpost _ s => by
    cases hxs : x s with
    | mk a s' => simpa [hxs] using hpost a s'

/-- Unfold `wp` on a `BaseIO` action directly to its `ST.Out` match. -/
public theorem BaseIO.wp_apply_eq {α : Type} (x : BaseIO α)
    (post : α → World → Prop) (eposts : EStack⟨⟩) (s : World) :
    wp x post eposts s = match x s with | .mk a s' => post a s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance BaseIO.instWPMonad : WPMonad BaseIO (World → Prop) EStack⟨⟩ where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [BaseIO.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [BaseIO.wp_apply_eq, BaseIO.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .mk a s' => f a s' := by
      show ST.bind x f s = _; unfold ST.bind; cases x s; rfl
    rw [hbind]
    cases hxs : x s with
    | mk a s' => dsimp only; rw [BaseIO.wp_apply_eq]; exact id

public instance BaseIO.instWPConjunctive {α : Type} (x : BaseIO α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, BaseIO.wp_apply_eq, meet_apply]
    cases x s
    exact PartialOrder.rel_refl

@[spec]
public theorem Spec.throw_EST {ε σ α : Type} (e : ε)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExceptOf.throw e : EST ε σ α) (eposts e) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [EST.wp_apply_eq]
  exact h

@[spec]
public theorem Spec.throw_EIO {ε α : Type} (e : ε)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.throw e : EIO ε α) (eposts e) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [EIO.wp_apply_eq]
  exact h

@[spec]
public theorem Spec.tryCatch_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExceptOf.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EST.wp_apply_eq] at hs ⊢
  change match EST.tryCatch x h s with | .ok a s' => post a s' | .error e s' => eposts e s'
  unfold EST.tryCatch
  cases hxs : x s with
  | ok a s' => rw [hxs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [EST.wp_apply_eq] at hs
    exact hs

@[spec]
public theorem Spec.tryCatch_EIO {ε α : Type} (x : EIO ε α) (h : ε → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq] at hs ⊢
  change match EST.tryCatch x h s with | .ok a s' => post a s' | .error e s' => eposts e s'
  unfold EST.tryCatch
  cases hxs : x s with
  | ok a s' => rw [hxs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [EIO.wp_apply_eq] at hs
    exact hs

@[spec]
public theorem Spec.tryCatch_MonadExcept_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.tryCatch_MonadExcept_EIO {ε α : Type} (x : EIO ε α) (h : ε → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EIO x h post eposts

@[spec]
public theorem Spec.tryCatchThe_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (tryCatchThe ε x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.tryCatchThe_EIO {ε α : Type} (x : EIO ε α) (h : ε → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (tryCatchThe ε x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EIO x h post eposts

@[spec]
public theorem Spec.orElse_EST {ε σ α : Type} (x : EST ε σ α) (h : Unit → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (OrElse.orElse x h)
      (fun s => wp x post (fun _ s' => wp (h ()) post eposts s') s)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EST.wp_apply_eq] at hs ⊢
  change match EST.tryCatch x (fun _ => h ()) s with | .ok a s' => post a s' | .error e s' => eposts e s'
  unfold EST.tryCatch
  cases hxs : x s with
  | ok a s' => rw [hxs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [EST.wp_apply_eq] at hs
    exact hs

@[spec]
public theorem Spec.orElse_EIO {ε α : Type} (x : EIO ε α) (h : Unit → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (OrElse.orElse x h)
      (fun s => wp x post (fun _ s' => wp (h ()) post eposts s') s)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq] at hs ⊢
  change match EST.tryCatch x (fun _ => h ()) s with | .ok a s' => post a s' | .error e s' => eposts e s'
  unfold EST.tryCatch
  cases hxs : x s with
  | ok a s' => rw [hxs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [EIO.wp_apply_eq] at hs
    exact hs

@[spec]
public theorem Spec.hOrElse_EST {ε σ α : Type} (x h : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (x <|> h)
      (fun s => wp x post (fun _ s' => wp h post eposts s') s)
      post eposts :=
  Spec.orElse_EST x (fun _ => h) post eposts

@[spec]
public theorem Spec.hOrElse_EIO {ε α : Type} (x h : EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (x <|> h)
      (fun s => wp x post (fun _ s' => wp h post eposts s') s)
      post eposts :=
  Spec.orElse_EIO x (fun _ => h) post eposts

@[spec]
public theorem Spec.tryFinally'_EST {ε σ α β : Type} (x : EST ε σ α) (f : Option α → EST ε σ β)
    (post : α × β → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (tryFinally' x f)
      (wp x
        (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') eposts s')
        (fun e s' => wp (f none) (fun _ s'' => eposts e s'') eposts s'))
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EST.wp_apply_eq] at hs ⊢
  dsimp only [MonadFinally.tryFinally', instMonadFinallyEST]
  cases hxs : x s with
  | ok a s' =>
    rw [hxs] at hs
    dsimp only at hs ⊢
    rw [EST.wp_apply_eq] at hs
    cases hfs : f (some a) s' with
    | ok b s'' => rw [hfs] at hs; exact hs
    | error e s'' => rw [hfs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs ⊢
    rw [EST.wp_apply_eq] at hs
    cases hfs : f none s' with
    | ok _ s'' => rw [hfs] at hs; exact hs
    | error e' s'' => rw [hfs] at hs; exact hs

@[spec]
public theorem Spec.tryFinally'_EIO {ε α β : Type} (x : EIO ε α) (f : Option α → EIO ε β)
    (post : α × β → World → Prop) (eposts : ε → World → Prop) :
    Triple (tryFinally' x f)
      (wp x
        (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') eposts s')
        (fun e s' => wp (f none) (fun _ s'' => eposts e s'') eposts s'))
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EIO.wp_apply_eq] at hs ⊢
  dsimp only [MonadFinally.tryFinally', instMonadFinallyEIO, instMonadFinallyEIO._aux_1, instMonadFinallyEST]
  cases hxs : x s with
  | ok a s' =>
    rw [hxs] at hs
    dsimp only at hs ⊢
    rw [EIO.wp_apply_eq] at hs
    cases hfs : f (some a) s' with
    | ok b s'' => rw [hfs] at hs; exact hs
    | error e s'' => rw [hfs] at hs; exact hs
  | error e s' =>
    rw [hxs] at hs
    dsimp only at hs ⊢
    rw [EIO.wp_apply_eq] at hs
    cases hfs : f none s' with
    | ok _ s'' => rw [hfs] at hs; exact hs
    | error e' s'' => rw [hfs] at hs; exact hs

@[spec]
public theorem Spec.tryFinally'_BaseIO {α β : Type} (x : BaseIO α) (f : Option α → BaseIO β)
    (post : α × β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (tryFinally' x f)
      (wp x (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') estack⟨⟩ s') estack⟨⟩)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [BaseIO.wp_apply_eq] at hs ⊢
  dsimp only [MonadFinally.tryFinally', instMonadFinallyBaseIO, instMonadFinallyBaseIO._aux_1]
  cases hxs : x s with
  | mk a s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [BaseIO.wp_apply_eq] at hs
    cases hfs : f (some a) s' with
    | mk b s'' => rw [hfs] at hs; exact hs

@[spec]
public theorem Spec.tryFinally {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts] [MonadFinally m]
    {α β : Type} (x : m α) (finalizer : m β) (post : α → Pred) (eposts : EPosts) :
    Triple (_root_.tryFinally x finalizer)
      (wp (tryFinally' x (fun _ => finalizer)) (fun p => post p.1) eposts)
      post eposts := by
  refine Triple.intro ?_
  rw [_root_.tryFinally]
  exact WPMonad.map_le_wp_map (fun p => p.1) (tryFinally' x (fun _ => finalizer)) post eposts

@[spec]
public theorem Spec.ofExcept_EST {ε σ α : Type} (e : Except ε α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExcept.ofExcept e : EST ε σ α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts err s))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EST.wp_apply_eq]
  cases he : e with
  | ok a => exact hok a he
  | error err => exact herr err he

@[spec]
public theorem Spec.ofExcept_EIO {ε α : Type} (e : Except ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExcept.ofExcept e : EIO ε α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts err s))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EIO.wp_apply_eq]
  cases he : e with
  | ok a => exact hok a he
  | error err => exact herr err he

@[spec]
public theorem Spec.ofExcept_IO {ε α : Type} [ToString ε] (e : Except ε α)
    (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (IO.ofExcept e)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts (IO.userError (toString err)) s))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EIO.wp_apply_eq]
  cases he : e with
  | ok a => exact hok a he
  | error err => exact herr err he

@[spec]
public theorem Spec.monadLift_BaseIO_EIO {ε α : Type} (x : BaseIO α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadLift.monadLift x : EIO ε α) (wp x post estack⟨⟩) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq] at h
  rw [EIO.wp_apply_eq]
  change match BaseIO.toEIO x s with | .ok a s' => post a s' | .error e s' => eposts e s'
  unfold BaseIO.toEIO
  cases hx : x s with
  | mk a s' => rw [hx] at h; exact h

@[spec]
public theorem Spec.lift_BaseIO_EIO {ε α : Type} (x : BaseIO α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadLiftT.monadLift x : EIO ε α) (wp x post estack⟨⟩) post eposts :=
  Spec.monadLift_BaseIO_EIO x post eposts

@[spec]
public theorem Spec.monadLift_refl {m : Type → Type} {Pred EPosts} [Monad m] [Assertion Pred] [Assertion EPosts]
    [WPMonad m Pred EPosts] {α : Type} (x : m α) (post : α → Pred) (eposts : EPosts) :
    Triple (MonadLiftT.monadLift x : m α) (wp x post eposts) post eposts :=
  Triple.intro PartialOrder.rel_refl

@[spec]
public theorem Spec.toIO_BaseIO {α : Type} (x : BaseIO α)
    (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (BaseIO.toIO x) (wp x post estack⟨⟩) post eposts :=
  Spec.monadLift_BaseIO_EIO x post eposts

@[spec]
public theorem Spec.toBaseIO_EIO {ε α : Type} (x : EIO ε α)
    (post : Except ε α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (EIO.toBaseIO x) (wp x (fun a => post (.ok a)) (fun e => post (.error e))) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [EIO.wp_apply_eq] at h
  rw [BaseIO.wp_apply_eq]
  change match EIO.toBaseIO x s with | .mk a s' => post a s'
  unfold EIO.toBaseIO
  cases hx : x s with
  | ok a s' => rw [hx] at h; exact h
  | error e s' => rw [hx] at h; exact h

@[spec]
public theorem Spec.discard {m : Type → Type} {Pred EPosts} [Monad m] [Assertion Pred] [Assertion EPosts]
    [WPMonad m Pred EPosts] {α : Type} (x : m α) (post : PUnit → Pred) (eposts : EPosts) :
    Triple (Functor.discard x) (wp x (fun _ => post PUnit.unit) eposts) post eposts := by
  refine Triple.intro ?_
  rw [Functor.discard, LawfulFunctor.map_const]
  exact WPMonad.map_le_wp_map (Function.const α PUnit.unit) x post eposts

@[spec]
public theorem Spec.list_mapM {α : Type u} {β : Type v} {m : Type v → Type w}
    {Pred : Type p} {EPosts : Type q}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {xs : List α} {f : α → m β} (inv : Invariant α (List β) Pred) {eposts : EPosts}
    (hstep : ∀ (pref : List α) (cur : α) (suff : List α),
      xs = pref ++ cur :: suff → ∀ (ys : List β),
        Triple (f cur) (inv pref (cur :: suff) ys)
          (fun y => inv (pref ++ [cur]) suff (ys ++ [y])) eposts) :
    Triple (List.mapM f xs) (inv [] xs []) (fun ys => inv xs [] ys) eposts := by
  have hloop : ∀ (suff pref : List α) (acc : List β),
      xs = pref ++ suff →
      Triple (List.mapM.loop f suff acc.reverse) (inv pref suff acc) (fun ys => inv xs [] ys) eposts := by
    intro suff
    induction suff with
    | nil =>
      intro pref acc hxs
      rw [List.append_nil] at hxs
      rw [hxs, List.mapM.loop, List.reverse_reverse]
      exact Triple.pure acc PartialOrder.rel_refl
    | cons cur rest ih =>
      intro pref acc hxs
      rw [List.mapM.loop]
      refine Triple.bind (f cur) (fun y => List.mapM.loop f rest (y :: acc.reverse))
        (fun y => inv (pref ++ [cur]) rest (acc ++ [y]))
        (hstep pref cur rest hxs acc) ?_
      intro y
      have hxs' : xs = (pref ++ [cur]) ++ rest := by simpa [List.append_assoc] using hxs
      have hrev : y :: acc.reverse = (acc ++ [y]).reverse := by simp
      rw [hrev]
      exact ih (pref ++ [cur]) (acc ++ [y]) hxs'
  simpa [List.mapM] using hloop xs [] [] rfl

@[spec]
public theorem Spec.array_mapM {α : Type u} {β : Type v} {m : Type v → Type w}
    {Pred : Type p} {EPosts : Type q}
    [Monad m] [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {xs : Array α} {f : α → m β} (inv : Invariant α (Array β) Pred) {eposts : EPosts}
    (hstep : ∀ (pref : List α) (cur : α) (suff : List α),
      xs.toList = pref ++ cur :: suff → ∀ (ys : Array β),
        Triple (f cur) (inv pref (cur :: suff) ys)
          (fun y => inv (pref ++ [cur]) suff (ys.push y)) eposts) :
    Triple (Array.mapM f xs) (inv [] xs.toList #[]) (fun ys => inv xs.toList [] ys) eposts := by
  rw [Array.mapM_eq_foldlM]
  refine Spec.foldlM_array inv ?_
  intro pref cur suff hxs ys
  rw [← LawfulMonad.bind_pure_comp]
  refine Triple.bind (f cur) (fun y => pure (ys.push y))
    (fun y => inv (pref ++ [cur]) suff (ys.push y))
    (hstep pref cur suff hxs ys) ?_
  intro y
  exact Triple.pure (ys.push y) PartialOrder.rel_refl

@[spec]
public theorem Spec.read_MonadReader_ReaderT {m : Type u → Type v} {Pred EPosts : Type u} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {ρ : Type u} {eposts : EPosts} (post : ρ → ρ → Pred) :
    Triple (MonadReader.read : ReaderT ρ m ρ) (fun r => post r r) post eposts :=
  Std.WP.Spec.read_ReaderT post

@[spec low]
public theorem Spec.call_EST {ε σ α : Type} (x : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple x
      (fun s => (∀ a s', x s = .ok a s' → post a s') ∧ (∀ e s', x s = .error e s' → eposts e s'))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EST.wp_apply_eq]
  cases hxs : x s with
  | ok a s' => exact hok a s' hxs
  | error e s' => exact herr e s' hxs

@[spec low]
public theorem Spec.call_EIO {ε α : Type} (x : EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple x
      (fun s => (∀ a s', x s = .ok a s' → post a s') ∧ (∀ e s', x s = .error e s' → eposts e s'))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => ?_
  rw [EIO.wp_apply_eq]
  cases hxs : x s with
  | ok a s' => exact hok a s' hxs
  | error e s' => exact herr e s' hxs

@[spec low]
public theorem Spec.call_BaseIO {α : Type} (x : BaseIO α)
    (post : α → World → Prop) (eposts : EStack⟨⟩) :
    Triple x (fun s => ∀ a s', x s = .mk a s' → post a s') post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq]
  cases hxs : x s with
  | mk a s' => exact h a s' hxs

@[spec low]
public theorem Spec.call_ExceptT {ε ε' α : Type} (x : ExceptT ε (EIO ε') α)
    (post : α → World → Prop) (eposts : (ε → World → Prop) × (ε' → World → Prop)) :
    Triple x
      (fun s => (∀ a s', x.run s = .ok (.ok a) s' → post a s') ∧
        (∀ e s', x.run s = .ok (.error e) s' → eposts.1 e s') ∧
        (∀ e' s', x.run s = .error e' s' → eposts.2 e' s'))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr, hio⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.pushExceptT, PredTrans.apply_mk]
  cases hxs : x.run s with
  | ok res s' =>
    cases res with
    | ok a => exact hok a s' hxs
    | error e => exact herr e s' hxs
  | error e' s' => exact hio e' s' hxs

@[spec low]
public theorem Spec.call_OptionT {ε α : Type} (x : OptionT (EIO ε) α)
    (post : α → World → Prop) (eposts : (Unit → World → Prop) × (ε → World → Prop)) :
    Triple x
      (fun s => (∀ a s', x.run s = .ok (some a) s' → post a s') ∧
        (∀ s', x.run s = .ok none s' → eposts.1 () s') ∧
        (∀ e s', x.run s = .error e s' → eposts.2 e s'))
      post eposts := by
  refine Triple.intro fun s ⟨hsome, hnone, hio⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk]
  cases hxs : x.run s with
  | ok res s' =>
    cases res with
    | some a => exact hsome a s' hxs
    | none => exact hnone s' hxs
  | error e s' => exact hio e s' hxs

@[spec low]
public theorem Spec.call_ReaderT {ρ ε α : Type} (x : ReaderT ρ (EIO ε) α)
    (post : α → ρ → World → Prop) (eposts : ε → World → Prop) :
    Triple x
      (fun r s => (∀ a s', x.run r s = .ok a s' → post a r s') ∧
        (∀ e s', x.run r s = .error e s' → eposts e s'))
      post eposts := by
  refine Triple.intro fun r s ⟨hok, herr⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]
  change match x.run r s with | .ok a s' => post a r s' | .error e s' => eposts e s'
  cases hxs : x.run r s with
  | ok a s' => exact hok a s' hxs
  | error e s' => exact herr e s' hxs

-- `Mutex.atomically` specs live in `HydraFoundationProof.Mutex` to keep `Mutex` internals isolated.

/-- Evaluate an `EIO` bind after the first action has returned `.ok a t`. -/
public theorem EIO.bind_of_ok {ε α β : Type} {x : EIO ε α} {a : α} {s t : World}
    (f : α → EIO ε β) (h : x s = .ok a t) :
    (x >>= f) s = f a t := by
  change EST.bind x f s = f a t
  unfold EST.bind
  rw [h]

/-- Evaluate an `EIO` bind after the first action has returned `.error e t`. -/
public theorem EIO.bind_of_error {ε α β : Type} {x : EIO ε α} {e : ε} {s t : World}
    (f : α → EIO ε β) (h : x s = .error e t) :
    (x >>= f) s = .error e t := by
  change EST.bind x f s = .error e t
  unfold EST.bind
  rw [h]

/-- Evaluate an `EST` bind after the first action has returned `.ok a t`. -/
public theorem EST.bind_of_ok {ε σ α β : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ}
    (f : α → EST ε σ β) (h : x s = .ok a t) :
    (x >>= f) s = f a t := by
  change EST.bind x f s = f a t
  unfold EST.bind
  rw [h]

/-- Evaluate an `EST` bind after the first action has returned `.error e t`. -/
public theorem EST.bind_of_error {ε σ α β : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ}
    (f : α → EST ε σ β) (h : x s = .error e t) :
    (x >>= f) s = .error e t := by
  change EST.bind x f s = .error e t
  unfold EST.bind
  rw [h]

/-- Equivalence between `BaseIO.toIO x` returning `.ok a t` and `x` returning `⟨a, t⟩`. -/
public theorem BaseIO.toIO_eq_ok {α : Type} {x : BaseIO α} {a : α} {s t : World} :
    x.toIO s = .ok a t ↔ x s = .mk a t := by
  change (match x s with | .mk a' s' => .ok a' s') = EST.Out.ok a t ↔ _
  cases x s
  simp

/-- Equivalence between `EIO.toBaseIO x` returning `⟨.ok a, t⟩` and `x` returning `.ok a t`. -/
public theorem EIO.toBaseIO_eq_ok {ε α : Type} {x : EIO ε α} {a : α} {s t : World} :
    x.toBaseIO s = .mk (.ok a) t ↔ x s = .ok a t := by
  change (match x s with | EST.Out.ok a' s' => ST.Out.mk (Except.ok a') s' | EST.Out.error e s' => ST.Out.mk (Except.error e) s') =
    ST.Out.mk (Except.ok a) t ↔ _
  cases x s <;> simp

/-- Equivalence between `EIO.toBaseIO x` returning `⟨.error e, t⟩` and `x` returning `.error e t`. -/
public theorem EIO.toBaseIO_eq_error {ε α : Type} {x : EIO ε α} {e : ε} {s t : World} :
    x.toBaseIO s = .mk (.error e) t ↔ x s = .error e t := by
  change (match x s with | EST.Out.ok a s' => ST.Out.mk (Except.ok a) s' | EST.Out.error e' s' => ST.Out.mk (Except.error e') s') =
    ST.Out.mk (Except.error e) t ↔ _
  cases x s <;> simp

/-- Backward outcome inversion for an `EIO` action returning `.ok a t`,
driving `vcgen` over the action's monadic structure. -/
public theorem Triple.of_ok {ε α : Type} {x : EIO ε α} {a : α} {s t : World} {P : Prop}
    (h : x s = .ok a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) (fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `EIO` action returning `.error e t`,
driving `vcgen` over the action's monadic structure. -/
public theorem Triple.of_error {ε α : Type} {x : EIO ε α} {e : ε} {s t : World} {P : Prop}
    (h : x s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True) (fun err u => err = e → u = t → P)) :
    P := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `EST` action returning `.ok a t`. -/
public theorem Triple.of_EST_ok {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (h : x s = .ok a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) (fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp s rfl
  rw [EST.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `EST` action returning `.error e t`. -/
public theorem Triple.of_EST_error {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ} {P : Prop}
    (h : x s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True) (fun err u => err = e → u = t → P)) :
    P := by
  have hwp := ht.le_wp s rfl
  rw [EST.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for a `BaseIO` action returning `⟨a, t⟩`. -/
public theorem Triple.of_BaseIO {α : Type} {x : BaseIO α} {a : α} {s t : World} {P : Prop}
    (h : x s = .mk a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) estack⟨⟩) :
    P := by
  have hwp := ht.le_wp s rfl
  rw [BaseIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Forward `BaseIO` verification via `Triple` and `vcgen`. -/
public theorem Triple.BaseIO_of {α : Type} {x : BaseIO α} {a : α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) estack⟨⟩) :
    x s = .mk a t := by
  have hwp := ht.le_wp s rfl
  rw [BaseIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | mk r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Forward `.ok` verification via `Triple` and `vcgen`. -/
public theorem Triple.ok_of {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) (fun _ _ => False)) :
    x s = .ok a t := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl
  | error e u => rw [hxs] at hwp; exact False.elim hwp

/-- Forward `.ok` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_ok_of {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) (fun _ _ => False)) :
    x s = .ok a t := by
  have hwp := ht.le_wp s rfl
  rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl
  | error e u => rw [hxs] at hwp; exact False.elim hwp

/-- Forward `.error` existence via `Triple` and `vcgen`. -/
public theorem Triple.exists_error_of {ε α : Type} {x : EIO ε α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun _ u => u = t)) :
    ∃ e, x s = .error e t := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error e u => rw [hxs] at hwp; subst hwp; exact ⟨e, rfl⟩

/-- Forward `.error` verification via `Triple` and `vcgen`. -/
public theorem Triple.error_of {ε α : Type} {x : EIO ε α} {e : ε} {s t : World}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun err u => err = e ∧ u = t)) :
    x s = .error e t := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error err u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Forward `.error` existence for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_exists_error_of {ε σ α : Type} {x : EST ε σ α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun _ u => u = t)) :
    ∃ e, x s = .error e t := by
  have hwp := ht.le_wp s rfl
  rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error e u => rw [hxs] at hwp; subst hwp; exact ⟨e, rfl⟩

/-- Forward `.error` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_error_of {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun err u => err = e ∧ u = t)) :
    x s = .error e t := by
  have hwp := ht.le_wp s rfl
  rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error err u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Bidirectional `.ok` characterization for `EIO` via `Triple` and `vcgen`. -/
public theorem Triple.iff_ok {ε α : Type} {x : EIO ε α} {a : α} {s t : World} {P : Prop}
    (ht : Triple x (fun u => u = s) (fun r u => (r = a ∧ u = t) ↔ P) (fun _ _ => ¬P)) :
    x s = .ok a t ↔ P := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u =>
    rw [hxs] at hwp
    simpa [EST.Out.ok.injEq] using hwp
  | error e u =>
    rw [hxs] at hwp
    exact iff_of_false (by intro h; cases h) hwp

/-- Bidirectional `.error` characterization for `EIO` via `Triple` and `vcgen`. -/
public theorem Triple.iff_error {ε α : Type} {x : EIO ε α} {e : ε} {s t : World} {P : Prop}
    (ht : Triple x (fun u => u = s) (fun _ _ => ¬P) (fun err u => (err = e ∧ u = t) ↔ P)) :
    x s = .error e t ↔ P := by
  have hwp := ht.le_wp s rfl
  rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u =>
    rw [hxs] at hwp
    exact iff_of_false (by intro h; cases h) hwp
  | error err u =>
    rw [hxs] at hwp
    simpa [EST.Out.error.injEq] using hwp

/-- Backward outcome inversion for an `ExceptT` action returning `.ok (.ok a) t`. -/
public theorem Triple.of_ExceptT_ok {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {a : α} {s t : World} {P : Prop}
    (h : x.run s = .ok (.ok a) t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P)
      (fun _ _ => True, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `ExceptT` action returning `.ok (.error e) t`. -/
public theorem Triple.of_ExceptT_error {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {e : ε} {s t : World} {P : Prop}
    (h : x.run s = .ok (.error e) t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True)
      (fun err u => err = e → u = t → P, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `ExceptT` action returning an underlying `.error e' t`. -/
public theorem Triple.of_ExceptT_ioError {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {e' : ε'} {s t : World} {P : Prop}
    (h : x.run s = .error e' t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True)
      (fun _ _ => True, fun err u => err = e' → u = t → P)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `OptionT` action returning `.ok (some a) t`. -/
public theorem Triple.of_OptionT_some {ε α : Type} {x : OptionT (EIO ε) α}
    {a : α} {s t : World} {P : Prop}
    (h : x.run s = .ok (some a) t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P)
      (fun _ _ => True, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_OptionT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for an `OptionT` action returning `.ok none t`. -/
public theorem Triple.of_OptionT_none {ε α : Type} {x : OptionT (EIO ε) α}
    {s t : World} {P : Prop}
    (h : x.run s = .ok none t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True)
      (fun _ u => u = t → P, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_OptionT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl

/-- Backward outcome inversion for an `OptionT` action returning an underlying `.error e t`. -/
public theorem Triple.of_OptionT_ioError {ε α : Type} {x : OptionT (EIO ε) α}
    {e : ε} {s t : World} {P : Prop}
    (h : x.run s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True)
      (fun _ _ => True, fun err u => err = e → u = t → P)) :
    P := by
  have hwp := (Spec.run_OptionT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for a `ReaderT` action returning `.ok a t`. -/
public theorem Triple.of_ReaderT_ok {ρ ε α : Type} {x : ReaderT ρ (EIO ε) α} {r : ρ}
    {a : α} {s t : World} {P : Prop}
    (h : x.run r s = .ok a t)
    (ht : Triple x (fun u v => u = r ∧ v = s) (fun res _ v => res = a → v = t → P) (fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp r s ⟨rfl, rfl⟩
  simp only [WP.wp, WP.trans, PredTrans.apply_mk] at hwp
  change match x.run r s with | .ok res u => res = a → u = t → P | .error _ _ => True at hwp
  rw [h] at hwp
  exact hwp rfl rfl

/-- Backward outcome inversion for a `ReaderT` action returning `.error e t`. -/
public theorem Triple.of_ReaderT_error {ρ ε α : Type} {x : ReaderT ρ (EIO ε) α} {r : ρ}
    {e : ε} {s t : World} {P : Prop}
    (h : x.run r s = .error e t)
    (ht : Triple x (fun u v => u = r ∧ v = s) (fun _ _ _ => True) (fun err u => err = e → u = t → P)) :
    P := by
  have hwp := ht.le_wp r s ⟨rfl, rfl⟩
  simp only [WP.wp, WP.trans, PredTrans.apply_mk] at hwp
  change match x.run r s with | .ok _ _ => True | .error err u => err = e → u = t → P at hwp
  rw [h] at hwp
  exact hwp rfl rfl

end Hydra.WP
