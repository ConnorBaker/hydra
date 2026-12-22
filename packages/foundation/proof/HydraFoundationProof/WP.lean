module

public import Std.WP
public import Init.System.IO
public import Init.System.ST
import all Init.System.IO
import all Init.System.ST

/-! Weakest-precondition (`Std.WP`) support for `EIO` and `BaseIO`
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

public instance {ε : Type} : LawfulMonad (EIO ε) :=
  inferInstanceAs (LawfulMonad (EST ε IO.RealWorld))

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

public instance EIO.wpInst {ε α : Type} : WP (EIO ε α) α (World → Prop) (ε → World → Prop) where
  trans x := PredTrans.mk (fun post eposts s => match x s with
    | .ok a s' => post a s' | .error e s' => eposts e s') fun hpost heposts s => by
    cases hxs : x s
    · simpa [hxs] using hpost _ _
    · simpa [hxs] using heposts _ _

/-- Unfold `wp` on an `EIO` action directly to its `EST.Out` match. -/
@[simp, grind =]
public theorem EIO.wp_apply_eq {ε α : Type} (x : EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) (s : World) :
    wp x post eposts s = match x s with
      | .ok a s' => post a s' | .error e s' => eposts e s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance EIO.instWPMonad {ε : Type} : WPMonad (EIO ε) (World → Prop) (ε → World → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [EIO.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [EIO.wp_apply_eq, EIO.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .ok a s' => f a s' | .error e s' => .error e s' := by
      show EST.bind x f s = _; unfold EST.bind; cases x s <;> rfl
    rw [hbind]; cases x s <;> simp [EIO.wp_apply_eq]

public instance EIO.instWPConjunctive {ε α : Type} (x : EIO ε α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, EIO.wp_apply_eq, meet_apply]
    cases x s <;> exact PartialOrder.rel_refl

public instance BaseIO.wpInst {α : Type} : WP (BaseIO α) α (World → Prop) EStack⟨⟩ where
  trans x := PredTrans.mk (fun post _ s => match x s with | .mk a s' => post a s') fun hpost _ s => by
    cases hxs : x s; simpa [hxs] using hpost _ _

/-- Unfold `wp` on a `BaseIO` action directly to its `ST.Out` match. -/
@[simp, grind =]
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
    rw [hbind]; cases x s; simp [BaseIO.wp_apply_eq]

public instance BaseIO.instWPConjunctive {α : Type} (x : BaseIO α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, BaseIO.wp_apply_eq, meet_apply]
    cases x s
    exact PartialOrder.rel_refl

@[spec]
public theorem Spec.throw_EIO {ε α : Type} (e : ε)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExceptOf.throw e : EIO ε α) (eposts e) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [EIO.wp_apply_eq]
  exact h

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
public theorem Spec.tryCatch_MonadExcept_EIO {ε α : Type} (x : EIO ε α) (h : ε → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EIO x h post eposts

@[spec]
public theorem Spec.tryCatchThe_EIO {ε α : Type} (x : EIO ε α) (h : ε → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (tryCatchThe ε x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EIO x h post eposts

@[spec]
public theorem Spec.orElse_EIO {ε α : Type} (x : EIO ε α) (h : Unit → EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (OrElse.orElse x h)
      (fun s => wp x post (fun _ s' => wp (h ()) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EIO x (fun _ => h ()) post eposts

@[spec]
public theorem Spec.hOrElse_EIO {ε α : Type} (x h : EIO ε α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (x <|> h)
      (fun s => wp x post (fun _ s' => wp h post eposts s') s)
      post eposts :=
  Spec.orElse_EIO x (fun _ => h) post eposts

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
  dsimp only [MonadFinally.tryFinally', instMonadFinallyEIO, instMonadFinallyEIO._aux_1]
  cases hxs : x s with
  | ok a s' =>
    rw [hxs] at hs; dsimp only at hs ⊢; rw [EIO.wp_apply_eq] at hs
    cases hfs : f (some a) s' <;> rw [hfs] at hs <;> exact hs
  | error e s' =>
    rw [hxs] at hs; dsimp only at hs ⊢; rw [EIO.wp_apply_eq] at hs
    cases hfs : f none s' <;> rw [hfs] at hs <;> exact hs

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
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `EIO` action returning `.error e t`,
driving `vcgen` over the action's monadic structure. -/
public theorem Triple.of_error {ε α : Type} {x : EIO ε α} {e : ε} {s t : World} {P : Prop}
    (h : x s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True) (fun err u => err = e → u = t → P)) :
    P := by
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for a `BaseIO` action returning `⟨a, t⟩`. -/
public theorem Triple.of_BaseIO {α : Type} {x : BaseIO α} {a : α} {s t : World} {P : Prop}
    (h : x s = .mk a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) estack⟨⟩) :
    P := by
  have hwp := ht.le_wp s rfl; rw [BaseIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Forward `BaseIO` verification via `Triple` and `vcgen`. -/
public theorem Triple.BaseIO_of {α : Type} {x : BaseIO α} {a : α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) estack⟨⟩) :
    x s = .mk a t := by
  have hwp := ht.le_wp s rfl; rw [BaseIO.wp_apply_eq] at hwp
  cases hxs : x s with | mk r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Forward `.ok` verification via `Triple` and `vcgen`. -/
public theorem Triple.ok_of {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) (fun _ _ => False)) :
    x s = .ok a t := by
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl
  | error e u => rw [hxs] at hwp; exact False.elim hwp

/-- Forward `.error` existence via `Triple` and `vcgen`. -/
public theorem Triple.exists_error_of {ε α : Type} {x : EIO ε α} {s t : World}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun _ u => u = t)) :
    ∃ e, x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error e u => rw [hxs] at hwp; subst hwp; exact ⟨e, rfl⟩

/-- Forward `.error` verification via `Triple` and `vcgen`. -/
public theorem Triple.error_of {ε α : Type} {x : EIO ε α} {e : ε} {s t : World}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun err u => err = e ∧ u = t)) :
    x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error err u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Bidirectional `.ok` characterization for `EIO` via `Triple` and `vcgen`. -/
public theorem Triple.iff_ok {ε α : Type} {x : EIO ε α} {a : α} {s t : World} {P : Prop}
    (ht : Triple x (fun u => u = s) (fun r u => (r = a ∧ u = t) ↔ P) (fun _ _ => ¬P)) :
    x s = .ok a t ↔ P := by
  have hwp := ht.le_wp s rfl; rw [EIO.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; simpa [EST.Out.ok.injEq] using hwp
  | error e u => rw [hxs] at hwp; exact iff_of_false (by intro h; cases h) hwp

/-- Backward outcome inversion for an `ExceptT` action returning `.ok (.ok a) t`. -/
public theorem Triple.of_ExceptT_ok {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {a : α} {s t : World} {P : Prop}
    (h : x.run s = .ok (.ok a) t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P)
      (fun _ _ => True, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `ExceptT` action returning `.ok (.error e) t`. -/
public theorem Triple.of_ExceptT_error {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {e : ε} {s t : World} {P : Prop}
    (h : x.run s = .ok (.error e) t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True)
      (fun err u => err = e → u = t → P, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `OptionT` action returning `.ok (some a) t`. -/
public theorem Triple.of_OptionT_some {ε α : Type} {x : OptionT (EIO ε) α}
    {a : α} {s t : World} {P : Prop}
    (h : x.run s = .ok (some a) t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P)
      (fun _ _ => True, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_OptionT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for a `ReaderT` action returning `.ok a t`. -/
public theorem Triple.of_ReaderT_ok {ρ ε α : Type} {x : ReaderT ρ (EIO ε) α} {r : ρ}
    {a : α} {s t : World} {P : Prop}
    (h : x.run r s = .ok a t)
    (ht : Triple x (fun u v => u = r ∧ v = s) (fun res _ v => res = a → v = t → P) (fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp r s ⟨rfl, rfl⟩
  simp only [WP.wp, WP.trans, PredTrans.apply_mk] at hwp; rw [h] at hwp; exact hwp rfl rfl

/-! ## `Returns` and operational bridge lemmas -/

/-- Outcome predicate for `EIO` returning `.ok a t` from state `s`. -/
@[expose] public def EIO.Returns {ε α : Type} (x : EIO ε α) (a : α)
    (s t : World) : Prop :=
  x s = .ok a t

/-- Outcome predicate for `BaseIO` returning `⟨a, t⟩` from state `s`. -/
@[expose] public def BaseIO.Returns {α : Type} (x : BaseIO α) (a : α)
    (s t : World) : Prop :=
  x s = .mk a t

/-- Evaluate `pure` on `EIO`. -/
public theorem EIO.pure_eq {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s := by
  change EST.pure a s = .ok a s
  rfl

/-- Invert a successful `EIO` `pure`. -/
public theorem EIO.pure_ok {ε α : Type} {a b : α} {s t : World}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  rw [EIO.pure_eq] at h
  exact EST.Out.ok.inj h

/-- Characterization of `EIO` `pure` returning `.ok b t`. -/
@[grind =]
public theorem EIO.pure_ok_iff {ε α : Type} {a b : α} {s t : World} :
    (pure a : EIO ε α) s = .ok b t ↔ a = b ∧ s = t :=
  ⟨EIO.pure_ok, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ EIO.pure_eq a s⟩

/-- A `pure` action in `EIO` cannot return `.error`. -/
public theorem EIO.pure_error_absurd {ε α : Type} {a : α} {e : ε} {s t : World}
    (h : (pure a : EIO ε α) s = .error e t) : False := by
  rw [EIO.pure_eq] at h
  cases h

/-- Evaluate `pure` on `BaseIO`. -/
public theorem BaseIO.pure_eq {α : Type} (a : α) (s : World) :
    (pure a : BaseIO α) s = .mk a s := by
  change ST.pure a s = .mk a s
  rfl

/-- Characterization of `BaseIO` `pure` returning `⟨b, t⟩`. -/
@[grind =]
public theorem BaseIO.pure_mk_iff {α : Type} {a b : α} {s t : World} :
    (pure a : BaseIO α) s = .mk b t ↔ a = b ∧ s = t := by
  rw [BaseIO.pure_eq]
  simp [ST.Out.mk.injEq]

/-- Evaluate `throw` on `EIO`. -/
public theorem EIO.throw_eq {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  change EST.throw e s = .error e s
  rfl

/-- A `throw` action in `EIO` cannot return `.ok`. -/
public theorem EIO.throw_ok_absurd {ε α : Type} {e : ε} {a : α} {s t : World}
    (h : (throw e : EIO ε α) s = .ok a t) : False := by
  rw [EIO.throw_eq] at h
  cases h

/-- Characterization of `EIO` `throw` returning `.error e' t`. -/
@[grind =]
public theorem EIO.throw_error_iff {ε α : Type} {e e' : ε} {s t : World} :
    (throw e : EIO ε α) s = .error e' t ↔ e = e' ∧ s = t := by
  rw [EIO.throw_eq]
  simp [EST.Out.error.injEq]

/-- Full expansion of `EIO` bind. -/
public theorem EIO.bind_eq {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : World) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok f hx
  | error e u => exact EIO.bind_of_error f hx

/-- Invert a successful `EIO` bind. -/
public theorem EIO.bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  rw [EIO.bind_eq] at h
  cases hx : x s with
  | ok a u => rw [hx] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [hx] at h; cases h

/-- Characterization of `EIO` bind returning `.ok b t`. -/
@[grind =]
public theorem EIO.bind_ok_iff {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  ⟨EIO.bind_ok, fun ⟨_, _, hx, hf⟩ => (EIO.bind_of_ok f hx).trans hf⟩

/-- Invert a failing `EIO` bind. -/
public theorem EIO.bind_error {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {e : ε} {s t : World} (h : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  rw [EIO.bind_eq] at h
  cases hx : x s with
  | ok a u => rw [hx] at h; exact .inr ⟨a, u, rfl, h⟩
  | error e' u =>
    rw [hx] at h
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := EST.Out.error.inj h
    exact .inl rfl

/-- Characterization of `EIO` bind returning `.error e t`. -/
@[grind =]
public theorem EIO.bind_error_iff {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {e : ε} {s t : World} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t :=
  ⟨EIO.bind_error, fun h => by
    rcases h with hx | ⟨a, u, hx, hf⟩
    · exact EIO.bind_of_error f hx
    · exact (EIO.bind_of_ok f hx).trans hf⟩

/-- Evaluate an `EIO` bind starting with `throw e`. -/
public theorem EIO.bind_throw_eq {ε α β : Type} (e : ε) (f : α → EIO ε β) (s : World) :
    ((throw e : EIO ε α) >>= f) s = .error e s :=
  EIO.bind_of_error f (EIO.throw_eq e s)

/-- Evaluate `f <$> x` on `EIO` after `x` returns `.ok a t`. -/
public theorem EIO.map_of_ok {ε α β : Type} (f : α → β) {x : EIO ε α} {a : α}
    {s t : World} (h : x s = .ok a t) :
    (f <$> x) s = .ok (f a) t := by
  rw [map_eq_pure_bind, EIO.bind_of_ok _ h, EIO.pure_eq]

/-- Evaluate `f <$> x` on `EIO` after `x` returns `.error e t`. -/
public theorem EIO.map_of_error {ε α β : Type} (f : α → β) {x : EIO ε α} {e : ε}
    {s t : World} (h : x s = .error e t) :
    (f <$> x) s = .error e t := by
  rw [map_eq_pure_bind, EIO.bind_of_error _ h]

/-- Full expansion of `BaseIO` bind. -/
public theorem BaseIO.bind_eq {α β : Type} (x : BaseIO α) (f : α → BaseIO β) (s : World) :
    (x >>= f) s = f (x s).val (x s).state := by
  change ST.bind x f s = f (x s).val (x s).state
  unfold ST.bind
  cases x s
  rfl

/-- Evaluate a `BaseIO` bind after the first action returns `⟨a, t⟩`. -/
public theorem BaseIO.bind_of_mk {α β : Type} {x : BaseIO α} {a : α} {s t : World}
    (f : α → BaseIO β) (h : x s = .mk a t) :
    (x >>= f) s = f a t := by
  rw [BaseIO.bind_eq, h]

/-- Characterization of `BaseIO` bind returning `⟨b, t⟩`. -/
@[grind =]
public theorem BaseIO.bind_mk_iff {α β : Type} {x : BaseIO α} {f : α → BaseIO β}
    {b : β} {s t : World} :
    (x >>= f) s = .mk b t ↔ f (x s).val (x s).state = .mk b t := by
  rw [BaseIO.bind_eq]

/-- Evaluate `f <$> x` on `BaseIO`. -/
public theorem BaseIO.map_eq {α β : Type} (f : α → β) (x : BaseIO α) (s : World) :
    (f <$> x) s = .mk (f (x s).val) (x s).state := by
  rw [map_eq_pure_bind, BaseIO.bind_eq, BaseIO.pure_eq]

@[simp, grind =]
public theorem BaseIO.Returns.pure_iff {α : Type} {a b : α} {s t : World} :
    BaseIO.Returns (pure a : BaseIO α) b s t ↔ a = b ∧ s = t :=
  BaseIO.pure_mk_iff

@[simp, grind =]
public theorem BaseIO.Returns.bind_iff {α β : Type} {x : BaseIO α} {f : α → BaseIO β}
    {b : β} {s t : World} :
    BaseIO.Returns (x >>= f) b s t ↔ ∃ a u, BaseIO.Returns x a s u ∧ BaseIO.Returns (f a) b u t := by
  constructor
  · intro h
    rw [BaseIO.Returns, BaseIO.bind_eq] at h
    exact ⟨(x s).val, (x s).state, rfl, h⟩
  · rintro ⟨a, u, hx, hf⟩
    rw [BaseIO.Returns, BaseIO.bind_eq, hx]
    exact hf

/-- Unfold `BaseIO.toEIO` on `s`. -/
@[grind =]
public theorem BaseIO.toEIO_eq {ε α : Type} (x : BaseIO α) (s : World) :
    (x.toEIO : EIO ε α) s = EST.Out.ok (x s).val (x s).state := by
  change (match x s with | .mk a s' => EST.Out.ok a s') = _
  cases x s
  rfl

/-- Equivalence between `BaseIO.toEIO x` returning `.ok a t` and `x` returning `⟨a, t⟩`. -/
@[grind =]
public theorem BaseIO.toEIO_eq_ok {ε α : Type} {x : BaseIO α} {a : α} {s t : World} :
    (x.toEIO : EIO ε α) s = EST.Out.ok a t ↔ x s = ST.Out.mk a t := by
  rw [BaseIO.toEIO_eq]
  cases x s
  simp [EST.Out.ok.injEq, ST.Out.mk.injEq]

/-- Unfold `BaseIO.toIO` on `s`. -/
@[grind =]
public theorem BaseIO.toIO_eq {α : Type} (x : BaseIO α) (s : World) :
    x.toIO s = .ok (x s).val (x s).state :=
  BaseIO.toEIO_eq x s

/-- Unfold `EIO.toBaseIO` on `s`. -/
@[grind =]
public theorem EIO.toBaseIO_eq {ε α : Type} (x : EIO ε α) (s : World) :
    x.toBaseIO s = match x s with
      | EST.Out.ok a u => ST.Out.mk (Except.ok a) u
      | EST.Out.error e u => ST.Out.mk (Except.error e) u := by
  change (match x s with
    | EST.Out.ok a u => ST.Out.mk (Except.ok a) u
    | EST.Out.error e u => ST.Out.mk (Except.error e) u) = _
  rfl

/-- Evaluate `(liftM x : EIO ε α)` on `s` when `x : BaseIO α`. -/
public theorem EIO.lift_BaseIO_eq {ε α : Type} (x : BaseIO α) (s : World) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state :=
  BaseIO.toEIO_eq x s

/-- Invert `(liftM x : EIO ε α) s = .ok a t` when `x : BaseIO α`. -/
public theorem EIO.lift_BaseIO_ok {ε α : Type} {x : BaseIO α} {a : α} {s t : World}
    (h : (liftM x : EIO ε α) s = EST.Out.ok a t) : x s = ST.Out.mk a t :=
  BaseIO.toEIO_eq_ok.mp h

/-- `(liftM x : EIO ε α)` cannot return `.error` when `x : BaseIO α`. -/
public theorem EIO.lift_BaseIO_error_absurd {ε α : Type} {x : BaseIO α} {e : ε} {s t : World}
    (h : (liftM x : EIO ε α) s = .error e t) : False := by
  rw [EIO.lift_BaseIO_eq] at h
  cases h

/-- Recover `x s = .ok a t` from `(liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t`. -/
public theorem EIO.lift_toBaseIO_ok {α : Type} {x : IO α} {a : α} {s t : World}
    (h : (liftM x.toBaseIO : IO (Except IO.Error α)) s = .ok (.ok a) t) :
    x s = .ok a t :=
  EIO.toBaseIO_eq_ok.mp (EIO.lift_BaseIO_ok h)

/-- Invert `(discard x : EIO ε Unit) s = .ok () t`. -/
public theorem EIO.discard_ok {ε α : Type} {x : EIO ε α} {s t : World}
    (h : discard x s = .ok () t) : ∃ a, x s = .ok a t := by
  rw [Functor.discard, LawfulFunctor.map_const] at h
  change (Function.const α PUnit.unit <$> x) s = .ok () t at h
  rw [map_eq_pure_bind] at h
  obtain ⟨a, _, hx, hp⟩ := EIO.bind_ok h
  obtain ⟨_, rfl⟩ := EIO.pure_ok hp
  exact ⟨a, hx⟩

/-- Characterization of `discard x` in `EIO` returning `.ok () t`. -/
@[grind =]
public theorem EIO.discard_ok_iff {ε α : Type} {x : EIO ε α} {s t : World} :
    (discard x : EIO ε Unit) s = .ok () t ↔ ∃ a, x s = .ok a t :=
  ⟨EIO.discard_ok, fun ⟨a, hx⟩ => by
    rw [Functor.discard, LawfulFunctor.map_const]
    change (Function.const α PUnit.unit <$> x) s = .ok () t
    rw [map_eq_pure_bind, EIO.bind_of_ok _ hx, EIO.pure_eq]⟩

@[spec]
public theorem Spec.tryFinally_EIO {ε α β : Type} (x : EIO ε α) (cleanup : EIO ε β)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (_root_.tryFinally x cleanup)
      (wp x (fun a s' => wp cleanup (fun _ s'' => post a s'') eposts s')
        (fun e s' => wp cleanup (fun _ s'' => eposts e s'') eposts s'))
      post eposts :=
  Triple.intro fun s hs =>
    (Spec.tryFinally x cleanup post eposts).le_wp s
      ((Spec.tryFinally'_EIO x (fun _ => cleanup) (fun p => post p.1) eposts).le_wp s hs)

/-- Invert a successful `tryFinally` in `EIO`. -/
public theorem EIO.tryFinally_ok {ε α : Type} {x : EIO ε α} {cleanup : EIO ε Unit}
    {a : α} {s t : World} (h : tryFinally x cleanup s = .ok a t) :
    ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  have hwp := (Spec.tryFinally_EIO x cleanup
    (fun r v => r = a → v = t → ∃ u, x s = .ok a u ∧ cleanup u = .ok () t)
    (fun _ _ => True)).le_wp s ?_
  · rw [EIO.wp_apply_eq, h] at hwp; exact hwp rfl rfl
  · rw [EIO.wp_apply_eq]
    cases hxs : x s with
    | error e u => dsimp only; rw [EIO.wp_apply_eq]; cases cleanup u <;> trivial
    | ok r u =>
      dsimp only; rw [EIO.wp_apply_eq]
      cases hcu : cleanup u with
      | error e v => trivial
      | ok u' v => cases u'; intro hr hv; subst hr hv; exact ⟨u, rfl, hcu⟩

/-- Construct a successful `tryFinally` in `EIO`. -/
public theorem EIO.tryFinally_ok_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {a : α} {b : β} {s u t : World} (hx : x s = .ok a u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .ok a t := by
  refine Triple.ok_of (Triple.intro fun w hw => ?_)
  cases hw
  refine (Spec.tryFinally_EIO x cleanup (fun r v => r = a ∧ v = t) (fun _ _ => False)).le_wp s ?_
  rw [EIO.wp_apply_eq, hx]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Construct a failing `tryFinally` in `EIO` when the main action fails and cleanup succeeds. -/
public theorem EIO.tryFinally_error_of {ε α β : Type} {x : EIO ε α} {cleanup : EIO ε β}
    {e : ε} {b : β} {s u t : World} (hx : x s = .error e u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .error e t := by
  refine Triple.error_of (Triple.intro fun w hw => ?_)
  cases hw
  refine (Spec.tryFinally_EIO x cleanup (fun _ _ => False) (fun err v => err = e ∧ v = t)).le_wp s ?_
  rw [EIO.wp_apply_eq, hx]; dsimp only; rw [EIO.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Unfold `IO.ofExcept`. -/
public theorem IO.ofExcept_eq {ε α : Type} [ToString ε] (e : Except ε α) :
    IO.ofExcept e = match e with
      | .ok a => pure a
      | .error err => throw (IO.userError (toString err)) := by
  unfold IO.ofExcept
  rfl

/-- Evaluate `IO.ofExcept (.ok a)` to `pure a`. -/
public theorem IO.ofExcept_ok_eq {ε α : Type} [ToString ε] (a : α) :
    IO.ofExcept (.ok a : Except ε α) = pure a := by
  rw [IO.ofExcept_eq]

/-- Invert `IO.ofExcept x s = .ok a t`. -/
public theorem IO.ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World}
    (h : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x with
  | ok b =>
    rw [IO.ofExcept_ok_eq] at h
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok h
    exact ⟨rfl, rfl⟩
  | error err =>
    rw [IO.ofExcept_eq] at h
    exact (EIO.throw_ok_absurd h).elim

/-- Characterization of `IO.ofExcept x s = .ok a t`. -/
@[grind =]
public theorem IO.ofExcept_ok_iff {ε α : Type} [ToString ε] {x : Except ε α} {a : α} {s t : World} :
    IO.ofExcept x s = .ok a t ↔ x = .ok a ∧ s = t :=
  ⟨IO.ofExcept_ok, fun ⟨hx, hs⟩ => hx ▸ hs ▸ (by rw [IO.ofExcept_ok_eq, EIO.pure_eq])⟩

/-- Characterization of `IO.ofExcept x s = .error err t`. -/
@[grind =]
public theorem IO.ofExcept_error_iff {ε α : Type} [ToString ε] {x : Except ε α} {err : IO.Error}
    {s t : World} :
    IO.ofExcept x s = .error err t ↔ ∃ e, x = .error e ∧ IO.userError (toString e) = err ∧ s = t := by
  cases x with
  | ok a =>
    rw [IO.ofExcept_ok_eq]
    constructor
    · intro h; exact (EIO.pure_error_absurd h).elim
    · rintro ⟨e, h, _⟩; cases h
  | error e =>
    rw [IO.ofExcept_eq]
    simp [EIO.throw_error_iff]

/-- Unfold `IO.FS.withFile` to opening the handle and passing it to `f`. -/
@[grind =]
public theorem IO.FS.withFile_eq {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) :
    IO.FS.withFile fn mode f = (IO.FS.Handle.mk fn mode >>= f) := by
  unfold IO.FS.withFile
  rfl

/-- Characterization of `IO.FS.withFile` returning `.ok a t`. -/
@[grind =]
public theorem IO.FS.withFile_ok_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {a : α} {s t : World} :
    IO.FS.withFile fn mode f s = .ok a t ↔
      ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .ok a t := by
  rw [IO.FS.withFile_eq, EIO.bind_ok_iff]

/-- Characterization of `IO.FS.withFile` returning `.error e t`. -/
@[grind =]
public theorem IO.FS.withFile_error_iff {α : Type} {fn : System.FilePath} {mode : IO.FS.Mode}
    {f : IO.FS.Handle → IO α} {e : IO.Error} {s t : World} :
    IO.FS.withFile fn mode f s = .error e t ↔
      IO.FS.Handle.mk fn mode s = .error e t ∨
        ∃ hnd u, IO.FS.Handle.mk fn mode s = .ok hnd u ∧ f hnd u = .error e t := by
  rw [IO.FS.withFile_eq, EIO.bind_error_iff]

@[spec]
public theorem Spec.withFile {α : Type} (fn : System.FilePath) (mode : IO.FS.Mode)
    (f : IO.FS.Handle → IO α) (post : α → World → Prop) (eposts : IO.Error → World → Prop) :
    Triple (IO.FS.withFile fn mode f)
      (wp (IO.FS.Handle.mk fn mode) (fun hnd => wp (f hnd) post eposts) eposts)
      post eposts := by
  rw [IO.FS.withFile_eq]
  exact Spec.bind (IO.FS.Handle.mk fn mode) f

/-- Unfold `ST.Ref.modifyGet` in any lifted monad to `liftM (ST.Prim.Ref.modifyGet r f)`. -/
public theorem ST.Ref.modifyGet_lift_eq {σ α β : Type} {m : Type → Type} [Monad m] [MonadLiftT (ST σ) m]
    (r : ST.Ref σ α) (f : α → β × α) :
    (r.modifyGet f : m β) = liftM (ST.Prim.Ref.modifyGet r f) := by
  unfold ST.Ref.modifyGet
  rfl

/-- Equivalence between `(r.get : IO α) s = .ok a t` and `(r.get : BaseIO α) s = .mk a t`. -/
@[grind =]
public theorem ST.Ref.get_IO_eq_ok {α : Type} {r : IO.Ref α} {a : α} {s t : World} :
    (r.get : IO α) s = .ok a t ↔ (r.get : BaseIO α) s = .mk a t :=
  BaseIO.toIO_eq_ok

/-- Evaluate `(r.set a : IO Unit)` in terms of `(r.set a : BaseIO Unit).toIO`. -/
public theorem ST.Ref.set_IO_eq {α : Type} (r : IO.Ref α) (a : α) (s : World) :
    (r.set a : IO Unit) s = (r.set a : BaseIO Unit).toIO s := by
  change BaseIO.toEIO (ST.Prim.Ref.set r a) s = _
  rfl

/-- Evaluate `(r.modifyGet f : BaseIO β)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modifyGet_BaseIO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α)
    (s : World) :
    (r.modifyGet f : BaseIO β) s =
      let rd := (r.get : BaseIO α) s
      let res := f rd.val
      let wr := (r.set res.2 : BaseIO Unit) rd.state
      .mk res.1 wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modifyGet r f s =
    let rd := ST.Prim.Ref.get r s
    let res := f rd.val
    let wr := ST.Prim.Ref.set r res.2 rd.state
    .mk res.1 wr.state
  unfold ST.Prim.Ref.modifyGet
  change (ST.bind (ST.Prim.Ref.get r) fun v =>
    let p := f v
    ST.bind (ST.Prim.Ref.set r p.2) fun _ => ST.pure p.1) s = _
  unfold ST.bind ST.pure
  cases hget : (ST.Prim.Ref.get r : BaseIO α) s with
  | mk v u => dsimp only

/-- Evaluate `(r.modifyGet f : IO β)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modifyGet_IO_eq {α β : Type} (r : IO.Ref α) (f : α → β × α) (s : World) :
    (r.modifyGet f : IO β) s =
      let rd := (r.get : BaseIO α) s
      let res := f rd.val
      let wr := (r.set res.2 : BaseIO Unit) rd.state
      .ok res.1 wr.state := by
  change BaseIO.toEIO (r.modifyGet f : BaseIO β) s = _
  rw [BaseIO.toEIO_eq, ST.Ref.modifyGet_BaseIO_eq]

/-- Evaluate `(r.modify f : BaseIO Unit)` in terms of `get` and `set`. -/
@[grind =]
public theorem ST.Ref.modify_BaseIO_eq {α : Type} (r : IO.Ref α) (f : α → α) (s : World) :
    (r.modify f : BaseIO Unit) s =
      let rd := (r.get : BaseIO α) s
      let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
      .mk () wr.state := by
  unfold ST.Ref.get ST.Ref.set
  change ST.Prim.Ref.modify r f s =
    let rd := ST.Prim.Ref.get r s
    let wr := ST.Prim.Ref.set r (f rd.val) rd.state
    .mk () wr.state
  unfold ST.Prim.Ref.modify
  change (ST.bind (ST.Prim.Ref.get r) fun v => ST.Prim.Ref.set r (f v)) s = _
  unfold ST.bind
  cases hget : (ST.Prim.Ref.get r : BaseIO α) s with
  | mk v u => dsimp only

private theorem Triple.of_BaseIO_lift {ε α : Type} (x : BaseIO α)
    {pre : World → Prop} {post : α → World → Prop} {eposts : ε → World → Prop}
    (ht : Triple x pre post estack⟨⟩) :
    Triple (MonadLift.monadLift x : EIO ε α) pre post eposts :=
  Triple.intro fun s h => (Spec.monadLift_BaseIO_EIO (ε := ε) x post eposts).le_wp s (ht.le_wp s h)

@[spec]
public theorem Spec.stRef_get_BaseIO {α : Type} (r : IO.Ref α)
    (post : α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.get : BaseIO α)
      (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u)
      post eposts :=
  Spec.call_BaseIO (r.get : BaseIO α) post eposts

@[spec]
public theorem Spec.stRef_get_EIO {ε α : Type} (r : IO.Ref α)
    (post : α → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.get : EIO ε α)
      (fun s => ∀ a u, (r.get : BaseIO α) s = .mk a u → post a u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_get_BaseIO r post estack⟨⟩)

@[spec]
public theorem Spec.stRef_set_BaseIO {α : Type} (r : IO.Ref α) (a : α)
    (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.set a : BaseIO Unit)
      (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq]
  cases hset : (r.set a : BaseIO Unit) s with
  | mk u' u => cases u'; exact h u hset

@[spec]
public theorem Spec.stRef_set_EIO {ε α : Type} (r : IO.Ref α) (a : α)
    (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.set a : EIO ε Unit)
      (fun s => ∀ u, (r.set a : BaseIO Unit) s = .mk () u → post () u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_set_BaseIO r a post estack⟨⟩)

@[spec]
public theorem Spec.stRef_modifyGet_BaseIO {α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modifyGet f : BaseIO β)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let res := f rd.val
        let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq, ST.Ref.modifyGet_BaseIO_eq]
  exact h

@[spec]
public theorem Spec.stRef_modifyGet_EIO {ε α β : Type} (r : IO.Ref α) (f : α → β × α)
    (post : β → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modifyGet f : EIO ε β)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let res := f rd.val
        let wr := (r.set res.2 : BaseIO Unit) rd.state
        post res.1 wr.state)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modifyGet_BaseIO r f post estack⟨⟩)

@[spec]
public theorem Spec.stRef_modify_BaseIO {α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : EStack⟨⟩) :
    Triple (r.modify f : BaseIO Unit)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state)
      post eposts := by
  refine Triple.intro fun s h => ?_
  rw [BaseIO.wp_apply_eq, ST.Ref.modify_BaseIO_eq]
  exact h

@[spec]
public theorem Spec.stRef_modify_EIO {ε α : Type} (r : IO.Ref α) (f : α → α)
    (post : PUnit → World → Prop) (eposts : ε → World → Prop) :
    Triple (r.modify f : EIO ε Unit)
      (fun s =>
        let rd := (r.get : BaseIO α) s
        let wr := (r.set (f rd.val) : BaseIO Unit) rd.state
        post () wr.state)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.stRef_modify_BaseIO r f post estack⟨⟩)

@[spec]
public theorem Spec.io_mkRef_BaseIO {α : Type} (a : α)
    (post : IO.Ref α → World → Prop) (eposts : EStack⟨⟩) :
    Triple (IO.mkRef a : BaseIO (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u)
      post eposts :=
  Spec.call_BaseIO (IO.mkRef a : BaseIO (IO.Ref α)) post eposts

@[spec]
public theorem Spec.io_mkRef_EIO {ε α : Type} (a : α)
    (post : IO.Ref α → World → Prop) (eposts : ε → World → Prop) :
    Triple (IO.mkRef a : EIO ε (IO.Ref α))
      (fun s => ∀ r u, (IO.mkRef a : BaseIO (IO.Ref α)) s = .mk r u → post r u)
      post eposts :=
  Triple.of_BaseIO_lift _ (Spec.io_mkRef_BaseIO a post estack⟨⟩)

/-- Invert a successful `OptionT (EIO ε)` bind returning `some v`. -/
public theorem OptionT.bind_some {ε α β : Type} {x : OptionT (EIO ε) α} {k : α → OptionT (EIO ε) β}
    {v : β} {s t : World} (ok : (x >>= k).run s = .ok (some v) t) :
    ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
  cases res with
  | none => cases (EIO.pure_ok hk).1
  | some a => exact ⟨a, m, hx, hk⟩

/-- Characterization of `(x >>= k).run s = .ok (some v) t` in `OptionT (EIO ε)`. -/
@[grind =]
public theorem OptionT.bind_some_iff {ε α β : Type} {x : OptionT (EIO ε) α}
    {k : α → OptionT (EIO ε) β} {v : β} {s t : World} :
    (x >>= k).run s = .ok (some v) t ↔
      ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  constructor
  · exact OptionT.bind_some
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | some a => (k a).run | none => pure none) s = .ok (some v) t
    rw [EIO.bind_of_ok _ hx]
    exact hk

/-- Invert `(OptionT.lift x).run s = .ok (some a) t` in `EIO ε`. -/
public theorem OptionT.lift_some {ε α : Type} {x : EIO ε α} {a : α} {s t : World}
    (ok : (OptionT.lift x).run s = .ok (some a) t) : x s = .ok a t := by
  obtain ⟨val, _, hx, hp⟩ := EIO.bind_ok ok
  obtain ⟨hsome, rfl⟩ := EIO.pure_ok hp
  cases hsome
  exact hx

/-- Characterization of `(OptionT.lift x).run s = .ok (some a) t` in `EIO ε`. -/
@[grind =]
public theorem OptionT.lift_some_iff {ε α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (OptionT.lift x).run s = .ok (some a) t ↔ x s = .ok a t := by
  constructor
  · exact OptionT.lift_some
  · intro hx
    change (x >>= fun a => pure (some a)) s = .ok (some a) t
    rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

/-- Invert `(guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t`. -/
public theorem OptionT.guard_some {ε : Type} {p : Prop} [Decidable p] {s t : World}
    (ok : (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t) : p ∧ s = t := by
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run] at ok
    exact ⟨hp, (EIO.pure_ok ok).2⟩
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run] at ok
    cases (EIO.pure_ok ok).1

/-- Characterization of `(guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t`. -/
@[grind =]
public theorem OptionT.guard_some_iff {ε : Type} {p : Prop} [Decidable p] {s t : World} :
    (guard p : OptionT (EIO ε) Unit).run s = .ok (some ()) t ↔ p ∧ s = t := by
  constructor
  · exact OptionT.guard_some
  · rintro ⟨hp, rfl⟩
    simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run]
    exact EIO.pure_eq (some ()) _

/-- Invert `(OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t`. -/
public theorem OptionT.pure_some {ε α : Type} {o : Option α} {a : α} {s t : World}
    (ok : (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t) :
    o = some a ∧ s = t :=
  EIO.pure_ok ok

/-- Characterization of `(OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t`. -/
@[grind =]
public theorem OptionT.pure_some_iff {ε α : Type} {o : Option α} {a : α} {s t : World} :
    (OptionT.mk (pure o) : OptionT (EIO ε) α).run s = .ok (some a) t ↔ o = some a ∧ s = t :=
  EIO.pure_ok_iff

/-- Invert a successful `ExceptT ε' (EIO ε)` bind returning `.ok (.ok b) t`. -/
public theorem ExceptT.bind_ok {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World}
    (ok : (x >>= k).run s = .ok (.ok b) t) :
    ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  obtain ⟨res, m, hx, hk⟩ := EIO.bind_ok ok
  cases res with
  | error => cases (EIO.pure_ok hk).1
  | ok a => exact ⟨a, m, hx, hk⟩

/-- Characterization of `(x >>= k).run s = .ok (.ok b) t` in `ExceptT ε' (EIO ε)`. -/
@[grind =]
public theorem ExceptT.bind_ok_iff {ε ε' α β : Type} {x : ExceptT ε' (EIO ε) α}
    {k : α → ExceptT ε' (EIO ε) β} {b : β} {s t : World} :
    (x >>= k).run s = .ok (.ok b) t ↔
      ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  constructor
  · exact ExceptT.bind_ok
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | Except.ok a => (k a).run | Except.error e => pure (.error e)) s = .ok (.ok b) t
    rw [EIO.bind_of_ok _ hx]
    exact hk

/-- Characterization of `(ExceptT.lift x).run s = .ok (.ok a) t` in `EIO ε`. -/
@[grind =]
public theorem ExceptT.lift_ok_iff {ε ε' α : Type} {x : EIO ε α} {a : α} {s t : World} :
    (ExceptT.lift x : ExceptT ε' (EIO ε) α).run s = .ok (.ok a) t ↔ x s = .ok a t := by
  constructor
  · intro ok
    obtain ⟨val, _, hx, hp⟩ := EIO.bind_ok ok
    obtain ⟨hok, rfl⟩ := EIO.pure_ok hp
    cases hok
    exact hx
  · intro hx
    change (x >>= fun a => pure (Except.ok a)) s = EST.Out.ok (Except.ok a) t
    rw [EIO.bind_of_ok _ hx, EIO.pure_eq]

/-- Invert a successful `ReaderT ρ (EIO ε)` bind returning `.ok b t`. -/
public theorem ReaderT.bind_ok {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World}
    (ok : (x >>= k).run r s = .ok b t) :
    ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t :=
  EIO.bind_ok ok

/-- Characterization of `(x >>= k).run r s = .ok b t` in `ReaderT ρ (EIO ε)`. -/
@[grind =]
public theorem ReaderT.bind_ok_iff {ρ ε α β : Type} {x : ReaderT ρ (EIO ε) α}
    {k : α → ReaderT ρ (EIO ε) β} {r : ρ} {b : β} {s t : World} :
    (x >>= k).run r s = .ok b t ↔ ∃ a m, x.run r s = .ok a m ∧ (k a).run r m = .ok b t :=
  EIO.bind_ok_iff

/-- Characterization of `(MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t`. -/
@[grind =]
public theorem ReaderT.lift_ok_iff {ρ ε α : Type} {x : EIO ε α} {r : ρ} {a : α} {s t : World} :
    (MonadLift.monadLift x : ReaderT ρ (EIO ε) α).run r s = .ok a t ↔ x s = .ok a t :=
  Iff.rfl

/-- Unfold `(x >>= k).run` in `OptionT m`. -/
public theorem OptionT.run_bind {m : Type → Type} [Monad m] {α β : Type}
    (x : OptionT m α) (k : α → OptionT m β) :
    (x >>= k).run = (x.run >>= fun | none => pure none | some a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | none => rfl | some _ => rfl)

/-- Unfold `(pure a : OptionT m α).run`. -/
public theorem OptionT.run_pure {m : Type → Type} [Monad m] {α : Type} (a : α) :
    (Pure.pure a : OptionT m α).run = pure (some a) := rfl

/-- Unfold `(failure : OptionT m α).run`. -/
public theorem OptionT.run_failure {m : Type → Type} [Monad m] {α : Type} :
    (failure : OptionT m α).run = pure none := rfl

/-- Unfold `(liftM x : OptionT (ReaderT ρ IO) α).run.run r`. -/
public theorem OptionT.readerT_monadLift_io_run {ρ α : Type} (x : IO α) (r : ρ) :
    (liftM x : OptionT (ReaderT ρ IO) α).run.run r = (x >>= fun a => pure (some a)) := rfl

/-- Unfold `(x >>= k).run r` in `ReaderT ρ m`. -/
public theorem ReaderT.run_bind {ρ : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ReaderT ρ m α) (k : α → ReaderT ρ m β) (r : ρ) :
    (x >>= k).run r = (x.run r >>= fun a => (k a).run r) := rfl

/-- Unfold `(pure a : ReaderT ρ m α).run r`. -/
public theorem ReaderT.run_pure {ρ : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) (r : ρ) : (Pure.pure a : ReaderT ρ m α).run r = pure a := rfl

/-- Unfold `(throw e : ReaderT ρ m α).run r`. -/
public theorem ReaderT.run_throw {ρ ε : Type} {m : Type → Type} [Monad m] [MonadExceptOf ε m]
    {α : Type} (e : ε) (r : ρ) : (throw e : ReaderT ρ m α).run r = throw e := rfl

/-- Unfold `(MonadReader.read >>= k).run r` in `ReaderT ρ m`. -/
public theorem ReaderT.run_read_bind {ρ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {α : Type} (r : ρ) (k : ρ → ReaderT ρ m α) :
    (MonadReader.read >>= k).run r = (k r).run r :=
  pure_bind (m := m) r (fun env => (k env).run r)

/-- Unfold `(x >>= k).run` in `ExceptT ε m`. -/
public theorem ExceptT.run_bind {ε : Type} {m : Type → Type} [Monad m] {α β : Type}
    (x : ExceptT ε m α) (k : α → ExceptT ε m β) :
    (x >>= k).run = (x.run >>= fun | .error e => pure (.error e) | .ok a => (k a).run) :=
  congrArg (x.run >>= ·) (funext fun | .error _ => rfl | .ok _ => rfl)

/-- Unfold `(pure a : ExceptT ε m α).run`. -/
public theorem ExceptT.run_pure {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (a : α) : (Pure.pure a : ExceptT ε m α).run = pure (.ok a) := rfl

/-- Unfold `(throw e : ExceptT ε m α).run`. -/
public theorem ExceptT.run_throw {ε : Type} {m : Type → Type} [Monad m] {α : Type}
    (e : ε) : (throw e : ExceptT ε m α).run = pure (.error e) := rfl

/-- `ReaderT ρ (ExceptT ε IO)` throwing on the left of `>>=` yields an error. -/
public theorem ReaderT.exceptT_throw_bind_error {ρ ε α β : Type} {r : ρ} {e : ε}
    {k : α → ReaderT ρ (ExceptT ε IO) β} {s t : World} {out : Except ε β}
    (h : ((throw e >>= k).run r).run s = .ok out t) : ∃ err, out = .error err := by
  rw [ReaderT.run_bind, ReaderT.run_throw, ExceptT.run_bind, ExceptT.run_throw, pure_bind] at h
  dsimp only at h
  obtain ⟨he, _⟩ := EIO.pure_ok h
  exact ⟨e, he.symm⟩

/-- Unfold `MonadReader.read >>= k` in `OptionT (ReaderT ρ IO)`. -/
public theorem OptionT.readerT_read_bind {ρ α : Type}
    (r : ρ) (k : ρ → OptionT (ReaderT ρ IO) α) :
    ((MonadReader.read : OptionT (ReaderT ρ IO) ρ) >>= k).run.run r = (k r).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  change (((Pure.pure r : IO ρ) >>= fun a => pure (some a)) >>= _) = _
  rw [pure_bind, pure_bind]

/-- Unfold `OptionT.mk (pure (some a)) >>= k` in `OptionT (ReaderT ρ IO)`. -/
public theorem OptionT.readerT_mk_some_bind {ρ α β : Type}
    (r : ρ) (a : α) (k : α → OptionT (ReaderT ρ IO) β) :
    (OptionT.mk (pure (some a)) >>= k).run.run r = (k a).run.run r := by
  rw [OptionT.run_bind, ReaderT.run_bind]
  dsimp only [OptionT.run, ReaderT.run, OptionT.mk, ReaderT.pure]
  exact pure_bind (m := IO) (some a) _

/-- Binding after `throw` in `EIO` cannot return `.ok`. -/
public theorem EIO.throw_bind_ok_absurd {ε α β : Type} {e : ε} {f : α → EIO ε β}
    {b : β} {s t : World} (h : (throw e >>= f) s = .ok b t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h
  exact EIO.throw_ok_absurd ht

/-- `failure` in `OptionT (EIO ε)` cannot return `some`. -/
public theorem OptionT.fail_EIO_some_absurd {ε α : Type} {x : α} {s t : World}
    (h : (failure : OptionT (EIO ε) α).run s = .ok (some x) t) : False := by
  cases (EIO.pure_ok (h := h)).1

/-- Lifting a `throw` into `OptionT (EIO ε)` cannot return `some`. -/
public theorem OptionT.lift_throw_EIO_some_absurd {ε α : Type} {e : ε} {x : α} {s t : World}
    (h : (OptionT.lift (throw e : EIO ε α)).run s = .ok (some x) t) : False := by
  obtain ⟨_, _, ht, _⟩ := EIO.bind_ok h
  exact EIO.throw_ok_absurd ht

/-- Invert `OptionT.run (IO.ofExcept x) s = .ok (some y) t`. -/
public theorem OptionT.ofExcept_IO_some_ok {ε α : Type} [ToString ε] {x : Except ε (Option α)}
    {y : α} {s t : World} (h : OptionT.run (IO.ofExcept x) s = .ok (some y) t) :
    x = .ok (some y) ∧ s = t :=
  IO.ofExcept_ok h

/-- Relate `List.mapM` over `EIO` when each step relates its input/output and preserves `World`. -/
public theorem List.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.length = ys.length ∧ (∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]) ∧ s = t := by
  induction xs generalizing s ys with
  | nil =>
    rw [List.mapM_nil] at run
    obtain ⟨hm, rfl⟩ := EIO.pure_ok run
    cases hm
    exact ⟨rfl, fun i hx => absurd hx (by simp), rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y, u, first, rest⟩ := EIO.bind_ok run
    obtain ⟨ys', v, tail, done⟩ := EIO.bind_ok rest
    obtain ⟨hd, rfl⟩ := EIO.pure_ok done
    cases hd
    obtain ⟨h, rfl⟩ := step _ _ _ _ first
    obtain ⟨hlen, hi, rfl⟩ := ih tail
    refine ⟨by simp [hlen], fun i hx hy => ?_, rfl⟩
    cases i with
    | zero => exact h
    | succ j => exact hi j (by simpa using hx) (by simpa using hy)

/-- Relate `Array.mapM` over `EIO` when each step relates its input/output and preserves `World`. -/
public theorem Array.mapM_EIO_ok {ε α β : Type} {f : α → EIO ε β} {xs : Array α} {ys : Array β}
    {s t : World} (R : α → β → Prop)
    (step : ∀ x y (u v : World), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.size = ys.size ∧ (∀ i (hx : i < xs.size) (hy : i < ys.size), R xs[i] ys[i]) ∧ s = t := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]
    exact EIO.bind_ok_iff.mpr ⟨ys, t, run, EIO.pure_eq _ _⟩
  exact List.mapM_EIO_ok R step mapped

/-- WP spec for lifting an `Except` value into `ExceptT ε (EIO ε')`. -/
@[spec]
public theorem Spec.ofExcept_ExceptT {ε ε' α : Type} (e : Except ε α)
    (post : α → World → Prop)
    (eposts : (ε → World → Prop) × (ε' → World → Prop)) :
    Triple (MonadExcept.ofExcept e : ExceptT ε (EIO ε') α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts.1 err s))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr⟩ => (Spec.call_ExceptT _ post eposts).le_wp s ?_
  cases e with
  | ok a =>
    exact ⟨fun _ _ h => by
      change (pure (Except.ok a) : EIO ε' (Except ε α)) s = _ at h
      simp only [EIO.pure_ok_iff, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hok a rfl,
    fun _ _ h => by
      change (pure (Except.ok a) : EIO ε' (Except ε α)) s = _ at h
      simp [EIO.pure_ok_iff] at h,
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩
  | error err =>
    exact ⟨fun _ _ h => by
      change (pure (Except.error err) : EIO ε' (Except ε α)) s = _ at h
      simp [EIO.pure_ok_iff] at h,
    fun _ _ h => by
      change (pure (Except.error err) : EIO ε' (Except ε α)) s = _ at h
      simp only [EIO.pure_ok_iff, Except.error.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact herr err rfl,
    fun _ _ h => (EIO.pure_error_absurd h).elim⟩

/-- Backward outcome inversion for an `ExceptT` action returning `.ok a t`
for any `Except` outcome `a`. -/
public theorem Triple.of_ExceptT_run {ε ε' α : Type} {x : ExceptT ε (EIO ε') α}
    {a : Except ε α} {s t : World} {P : Prop}
    (h : x.run s = .ok a t)
    (ht : Triple x (fun u => u = s)
      (fun r u => .ok r = a → u = t → P)
      (fun err u => .error err = a → u = t → P, fun _ _ => True)) :
    P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EIO.wp_apply_eq, h] at hwp
  cases a <;> exact hwp rfl rfl

/-- Stateful invariant induction for `List.mapM` over `EIO`. -/
public theorem List.mapM_EIO_inv {ε α β : Type} {f : α → EIO ε β} {xs : List α} {ys : List β}
    {s t : World} (Inv : List α → List β → World → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs = pref ++ cur :: suff →
      Inv pref acc u →
      f cur u = .ok y v →
      Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s)
    (run : xs.mapM f s = .ok ys t) :
    Inv xs ys t := by
  have hloop : ∀ suff pref acc u,
      xs = pref ++ suff →
      Inv pref acc u →
      List.mapM.loop f suff acc.reverse u = .ok ys t →
      Inv xs ys t := by
    intro suff
    induction suff with
    | nil =>
      intro pref acc u hxs hinv hrun
      rw [List.append_nil] at hxs
      rw [hxs]
      rw [List.mapM.loop, List.reverse_reverse] at hrun
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hrun
      exact hinv
    | cons cur rest ih =>
      intro pref acc u hxs hinv hrun
      rw [List.mapM.loop] at hrun
      obtain ⟨y, v, hf, htail⟩ := EIO.bind_ok hrun
      have hinv' := hstep pref cur rest acc u y v hxs hinv hf
      have hxs' : xs = (pref ++ [cur]) ++ rest := by simpa [List.append_assoc] using hxs
      have hrev : y :: acc.reverse = (acc ++ [y]).reverse := by simp
      rw [hrev] at htail
      exact ih (pref ++ [cur]) (acc ++ [y]) v hxs' hinv' htail
  simpa [List.mapM] using hloop xs [] [] s rfl hinit run

/-- Stateful invariant induction for `Array.mapM` over `EIO`. -/
public theorem Array.mapM_EIO_inv {ε α β : Type} {f : α → EIO ε β} {xs : Array α} {ys : Array β}
    {s t : World} (Inv : List α → List β → World → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs.toList = pref ++ cur :: suff →
      Inv pref acc u →
      f cur u = .ok y v →
      Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s)
    (run : xs.mapM f s = .ok ys t) :
    Inv xs.toList ys.toList t := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]
    exact EIO.bind_ok_iff.mpr ⟨ys, t, run, EIO.pure_eq _ _⟩
  exact List.mapM_EIO_inv Inv hstep hinit mapped

/-- Stateful invariant induction for `List.foldlM` over `EIO`. -/
public theorem foldlM_EIO_inv {ε α β : Type} {f : β → α → EIO ε β} {xs : List α}
    {init out : β} {s t : World} (Inv : List α → β → World → Prop)
    (hstep : ∀ pref cur suff acc u acc' v,
      xs = pref ++ cur :: suff →
      Inv pref acc u →
      f acc cur u = .ok acc' v →
      Inv (pref ++ [cur]) acc' v)
    (hinit : Inv [] init s)
    (run : xs.foldlM f init s = .ok out t) :
    Inv xs out t := by
  have hloop : ∀ suff pref acc u,
      xs = pref ++ suff →
      Inv pref acc u →
      suff.foldlM f acc u = .ok out t →
      Inv xs out t := by
    intro suff
    induction suff with
    | nil =>
      intro pref acc u hxs hinv hrun
      rw [List.append_nil] at hxs
      rw [hxs]
      simp only [List.foldlM_nil] at hrun
      obtain ⟨rfl, rfl⟩ := EIO.pure_ok hrun
      exact hinv
    | cons cur rest ih =>
      intro pref acc u hxs hinv hrun
      rw [List.foldlM_cons] at hrun
      obtain ⟨acc', v, hf, htail⟩ := EIO.bind_ok hrun
      have hinv' := hstep pref cur rest acc u acc' v hxs hinv hf
      have hxs' : xs = (pref ++ [cur]) ++ rest := by simpa [List.append_assoc] using hxs
      exact ih (pref ++ [cur]) acc' v hxs' hinv' htail
  exact hloop xs [] init s rfl hinit run

end Hydra.WP
