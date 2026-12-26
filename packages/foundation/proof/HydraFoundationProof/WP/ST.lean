module

public import Std.WP
public import Init.System.ST
import all Init.System.ST

/-! Weakest-precondition (`Std.WP`) support for arbitrary `EST ε σ` and `ST σ`
state threads over opaque `WorldToken σ` tokens, enabling `vcgen`-based proofs
without exposing private `Init.System.ST` internals. Mathlib-free. -/

namespace Hydra.WP

open Lean.Order Std.WP

attribute [scoped instance] Std.Internal.Order.instPartialOrderProp
  Std.Internal.Order.instCompleteLatticeProp Lean.Order.instCCPOOfCompleteLattice

/-- Opaque state token for an `EST` / `ST` state thread. -/
public abbrev WorldToken (σ : Type) := ST.Internal.Void σ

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

public instance {σ : Type} : LawfulMonad (ST σ) := by
  refine LawfulMonad.mk' (ST σ) ?_ ?_ ?_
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
    | .ok a s' => post a s' | .error e s' => eposts e s') fun hpost heposts s => by
    cases hxs : x s
    · simpa [hxs] using hpost _ _
    · simpa [hxs] using heposts _ _

/-- Unfold `wp` on an `EST` action directly to its `EST.Out` match. -/
@[simp, grind =]
public theorem EST.wp_apply_eq {ε σ α : Type} (x : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) (s : WorldToken σ) :
    wp x post eposts s = match x s with
      | .ok a s' => post a s' | .error e s' => eposts e s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance EST.instWPMonad {ε σ : Type} :
    WPMonad (EST ε σ) (WorldToken σ → Prop) (ε → WorldToken σ → Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [EST.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [EST.wp_apply_eq, EST.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .ok a s' => f a s' | .error e s' => .error e s' := by
      show EST.bind x f s = _; unfold EST.bind; cases x s <;> rfl
    rw [hbind]; cases x s <;> simp [EST.wp_apply_eq]

public instance EST.instWPConjunctive {ε σ α : Type} (x : EST ε σ α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, EST.wp_apply_eq, meet_apply]
    cases x s <;> exact PartialOrder.rel_refl

public instance ST.wpInst {σ α : Type} : WP (ST σ α) α (WorldToken σ → Prop) EStack⟨⟩ where
  trans x := PredTrans.mk (fun post _ s => match x s with | .mk a s' => post a s') fun hpost _ s => by
    cases hxs : x s; simpa [hxs] using hpost _ _

/-- Unfold `wp` on an `ST` action directly to its `ST.Out` match. -/
@[simp, grind =]
public theorem ST.wp_apply_eq {σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : EStack⟨⟩) (s : WorldToken σ) :
    wp x post eposts s = match x s with | .mk a s' => post a s' := by
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]

public instance ST.instWPMonad {σ : Type} : WPMonad (ST σ) (WorldToken σ → Prop) EStack⟨⟩ where
  toWP _ := inferInstance
  pure_le_wp_pure x post eposts s := by rw [ST.wp_apply_eq]; exact id
  bind_le_wp_bind x f post eposts s := by
    rw [ST.wp_apply_eq, ST.wp_apply_eq]
    have hbind : (x >>= f) s = match x s with | .mk a s' => f a s' := by
      show ST.bind x f s = _; unfold ST.bind; cases x s; rfl
    rw [hbind]; cases x s; simp [ST.wp_apply_eq]

public instance ST.instWPConjunctive {σ α : Type} (x : ST σ α) : WPConjunctive x where
  wp_meet_wp_le Q₁ Q₂ E₁ E₂ s := by
    simp only [WP.trans_apply_eq, ST.wp_apply_eq, meet_apply]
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
public theorem Spec.tryCatch_MonadExcept_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.tryCatchThe_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (tryCatchThe ε x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.orElse_EST {ε σ α : Type} (x : EST ε σ α) (h : Unit → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (OrElse.orElse x h)
      (fun s => wp x post (fun _ s' => wp (h ()) post eposts s') s)
      post eposts :=
  Spec.tryCatch_EST x (fun _ => h ()) post eposts

@[spec]
public theorem Spec.hOrElse_EST {ε σ α : Type} (x h : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (x <|> h)
      (fun s => wp x post (fun _ s' => wp h post eposts s') s)
      post eposts :=
  Spec.orElse_EST x (fun _ => h) post eposts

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
    rw [hxs] at hs; dsimp only at hs ⊢; rw [EST.wp_apply_eq] at hs
    cases hfs : f (some a) s' <;> rw [hfs] at hs <;> exact hs
  | error e s' =>
    rw [hxs] at hs; dsimp only at hs ⊢; rw [EST.wp_apply_eq] at hs
    cases hfs : f none s' <;> rw [hfs] at hs <;> exact hs

@[spec]
public theorem Spec.tryFinally'_ST {σ α β : Type} (x : ST σ α) (f : Option α → ST σ β)
    (post : α × β → WorldToken σ → Prop) (eposts : EStack⟨⟩) :
    Triple (tryFinally' x f)
      (wp x (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') estack⟨⟩ s') estack⟨⟩)
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [ST.wp_apply_eq] at hs ⊢
  dsimp only [MonadFinally.tryFinally', instMonadFinallyST]
  cases hxs : x s with
  | mk a s' =>
    rw [hxs] at hs
    dsimp only at hs
    rw [ST.wp_apply_eq] at hs
    cases hfs : f (some a) s' with
    | mk b s'' => rw [hfs] at hs; exact hs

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
public theorem Spec.monadLift_ST_EST {ε σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadLift.monadLift x : EST ε σ α) (wp x post estack⟨⟩) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [ST.wp_apply_eq] at h
  rw [EST.wp_apply_eq]
  change match x s with | .mk a s' => post a s'
  cases hx : x s with
  | mk a s' => rw [hx] at h; exact h

@[spec]
public theorem Spec.lift_ST_EST {ε σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadLiftT.monadLift x : EST ε σ α) (wp x post estack⟨⟩) post eposts :=
  Spec.monadLift_ST_EST x post eposts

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
public theorem Spec.call_ST {σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : EStack⟨⟩) :
    Triple x (fun s => ∀ a s', x s = .mk a s' → post a s') post eposts := by
  refine Triple.intro fun s h => ?_
  rw [ST.wp_apply_eq]
  cases hxs : x s with
  | mk a s' => exact h a s' hxs

/-! ## `Triple` outcome bridges for `EST` and `ST` -/

/-- Backward outcome inversion for an `EST` action returning `.ok a t`. -/
public theorem Triple.of_EST_ok {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (h : x s = .ok a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) (fun _ _ => True)) :
    P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `EST` action returning `.error e t`. -/
public theorem Triple.of_EST_error {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ} {P : Prop}
    (h : x s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True) (fun err u => err = e → u = t → P)) :
    P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `ST` action returning `⟨a, t⟩`. -/
public theorem Triple.of_ST {σ α : Type} {x : ST σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (h : x s = .mk a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) estack⟨⟩) :
    P := by
  have hwp := ht.le_wp s rfl; rw [ST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Forward `ST` verification via `Triple` and `vcgen`. -/
public theorem Triple.ST_of {σ α : Type} {x : ST σ α} {a : α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) estack⟨⟩) :
    x s = .mk a t := by
  have hwp := ht.le_wp s rfl; rw [ST.wp_apply_eq] at hwp
  cases hxs : x s with | mk r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Forward `.ok` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_ok_of {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) (fun _ _ => False)) :
    x s = .ok a t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl
  | error e u => rw [hxs] at hwp; exact False.elim hwp

/-- Forward `.error` existence for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_exists_error_of {ε σ α : Type} {x : EST ε σ α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun _ u => u = t)) :
    ∃ e, x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error e u => rw [hxs] at hwp; subst hwp; exact ⟨e, rfl⟩

/-- Forward `.error` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_error_of {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun err u => err = e ∧ u = t)) :
    x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; exact False.elim hwp
  | error err u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Bidirectional `.ok` characterization for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_iff_ok {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (ht : Triple x (fun u => u = s) (fun r u => (r = a ∧ u = t) ↔ P) (fun _ _ => ¬P)) :
    x s = .ok a t ↔ P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; simpa [EST.Out.ok.injEq] using hwp
  | error e u => rw [hxs] at hwp; exact iff_of_false (by intro h; cases h) hwp

/-! ## `Returns` and operational bridge lemmas for `EST` and `ST` -/

/-- Outcome predicate for `EST` returning `.ok a t` from state `s`. -/
@[expose] public def EST.Returns {ε σ α : Type} (x : EST ε σ α) (a : α)
    (s t : WorldToken σ) : Prop :=
  x s = .ok a t

/-- Outcome predicate for `ST` returning `⟨a, t⟩` from state `s`. -/
@[expose] public def ST.Returns {σ α : Type} (x : ST σ α) (a : α)
    (s t : WorldToken σ) : Prop :=
  x s = .mk a t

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

/-- Evaluate `pure` on `EST`. -/
public theorem EST.pure_eq {ε σ α : Type} (a : α) (s : WorldToken σ) :
    (pure a : EST ε σ α) s = .ok a s := by
  change EST.pure a s = .ok a s
  rfl

/-- Invert a successful `EST` `pure`. -/
public theorem EST.pure_ok {ε σ α : Type} {a b : α} {s t : WorldToken σ}
    (h : (pure a : EST ε σ α) s = .ok b t) : a = b ∧ s = t := by
  rw [EST.pure_eq] at h
  exact EST.Out.ok.inj h

/-- Characterization of `EST` `pure` returning `.ok b t`. -/
@[grind =]
public theorem EST.pure_ok_iff {ε σ α : Type} {a b : α} {s t : WorldToken σ} :
    (pure a : EST ε σ α) s = .ok b t ↔ a = b ∧ s = t :=
  ⟨EST.pure_ok, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ EST.pure_eq a s⟩

/-- A `pure` action in `EST` cannot return `.error`. -/
public theorem EST.pure_error_absurd {ε σ α : Type} {a : α} {e : ε} {s t : WorldToken σ}
    (h : (pure a : EST ε σ α) s = .error e t) : False := by
  rw [EST.pure_eq] at h
  cases h

/-- Evaluate `pure` on `ST`. -/
public theorem ST.pure_eq {σ α : Type} (a : α) (s : WorldToken σ) :
    (pure a : ST σ α) s = .mk a s := by
  change ST.pure a s = .mk a s
  rfl

/-- Characterization of `ST` `pure` returning `⟨b, t⟩`. -/
@[grind =]
public theorem ST.pure_mk_iff {σ α : Type} {a b : α} {s t : WorldToken σ} :
    (pure a : ST σ α) s = .mk b t ↔ a = b ∧ s = t := by
  rw [ST.pure_eq]
  simp [ST.Out.mk.injEq]

/-- Evaluate `throw` on `EST`. -/
public theorem EST.throw_eq {ε σ α : Type} (e : ε) (s : WorldToken σ) :
    (throw e : EST ε σ α) s = .error e s := by
  change EST.throw e s = .error e s
  rfl

/-- A `throw` action in `EST` cannot return `.ok`. -/
public theorem EST.throw_ok_absurd {ε σ α : Type} {e : ε} {a : α} {s t : WorldToken σ}
    (h : (throw e : EST ε σ α) s = .ok a t) : False := by
  rw [EST.throw_eq] at h
  cases h

/-- Characterization of `EST` `throw` returning `.error e' t`. -/
@[grind =]
public theorem EST.throw_error_iff {ε σ α : Type} {e e' : ε} {s t : WorldToken σ} :
    (throw e : EST ε σ α) s = .error e' t ↔ e = e' ∧ s = t := by
  rw [EST.throw_eq]
  simp [EST.Out.error.injEq]

/-- Full expansion of `EST` bind. -/
public theorem EST.bind_eq {ε σ α β : Type} (x : EST ε σ α) (f : α → EST ε σ β) (s : WorldToken σ) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EST.bind_of_ok f hx
  | error e u => exact EST.bind_of_error f hx

/-- Invert a successful `EST` bind. -/
public theorem EST.bind_ok {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {b : β} {s t : WorldToken σ} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  rw [EST.bind_eq] at h
  cases hx : x s with
  | ok a u => rw [hx] at h; exact ⟨a, u, rfl, h⟩
  | error e u => rw [hx] at h; cases h

/-- Characterization of `EST` bind returning `.ok b t`. -/
@[grind =]
public theorem EST.bind_ok_iff {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {b : β} {s t : WorldToken σ} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t :=
  ⟨EST.bind_ok, fun ⟨_, _, hx, hf⟩ => (EST.bind_of_ok f hx).trans hf⟩

/-- Invert a failing `EST` bind. -/
public theorem EST.bind_error {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {e : ε} {s t : WorldToken σ} (h : (x >>= f) s = .error e t) :
    x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  rw [EST.bind_eq] at h
  cases hx : x s with
  | ok a u => rw [hx] at h; exact .inr ⟨a, u, rfl, h⟩
  | error e' u =>
    rw [hx] at h
    dsimp only at h
    obtain ⟨rfl, rfl⟩ := EST.Out.error.inj h
    exact .inl rfl

/-- Characterization of `EST` bind returning `.error e t`. -/
@[grind =]
public theorem EST.bind_error_iff {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {e : ε} {s t : WorldToken σ} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t :=
  ⟨EST.bind_error, fun h => by
    rcases h with hx | ⟨a, u, hx, hf⟩
    · exact EST.bind_of_error f hx
    · exact (EST.bind_of_ok f hx).trans hf⟩

/-- Evaluate an `EST` bind starting with `throw e`. -/
public theorem EST.bind_throw_eq {ε σ α β : Type} (e : ε) (f : α → EST ε σ β) (s : WorldToken σ) :
    ((throw e : EST ε σ α) >>= f) s = .error e s :=
  EST.bind_of_error f (EST.throw_eq e s)

/-- Evaluate `f <$> x` on `EST` after `x` returns `.ok a t`. -/
public theorem EST.map_of_ok {ε σ α β : Type} (f : α → β) {x : EST ε σ α} {a : α}
    {s t : WorldToken σ} (h : x s = .ok a t) :
    (f <$> x) s = .ok (f a) t := by
  rw [map_eq_pure_bind, EST.bind_of_ok _ h, EST.pure_eq]

/-- Full expansion of `ST` bind. -/
public theorem ST.bind_eq {σ α β : Type} (x : ST σ α) (f : α → ST σ β) (s : WorldToken σ) :
    (x >>= f) s = f (x s).val (x s).state := by
  change ST.bind x f s = f (x s).val (x s).state
  unfold ST.bind
  cases x s
  rfl

/-- Evaluate an `ST` bind after the first action returns `⟨a, t⟩`. -/
public theorem ST.bind_of_mk {σ α β : Type} {x : ST σ α} {a : α} {s t : WorldToken σ}
    (f : α → ST σ β) (h : x s = .mk a t) :
    (x >>= f) s = f a t := by
  rw [ST.bind_eq, h]

/-- Characterization of `ST` bind returning `⟨b, t⟩`. -/
@[grind =]
public theorem ST.bind_mk_iff {σ α β : Type} {x : ST σ α} {f : α → ST σ β}
    {b : β} {s t : WorldToken σ} :
    (x >>= f) s = .mk b t ↔ f (x s).val (x s).state = .mk b t := by
  rw [ST.bind_eq]

/-- Evaluate `f <$> x` on `ST`. -/
public theorem ST.map_eq {σ α β : Type} (f : α → β) (x : ST σ α) (s : WorldToken σ) :
    (f <$> x) s = .mk (f (x s).val) (x s).state := by
  rw [map_eq_pure_bind, ST.bind_eq, ST.pure_eq]

@[simp, grind =]
public theorem ST.Returns.pure_iff {σ α : Type} {a b : α} {s t : WorldToken σ} :
    ST.Returns (pure a : ST σ α) b s t ↔ a = b ∧ s = t :=
  ST.pure_mk_iff

@[simp, grind =]
public theorem ST.Returns.bind_iff {σ α β : Type} {x : ST σ α} {f : α → ST σ β}
    {b : β} {s t : WorldToken σ} :
    ST.Returns (x >>= f) b s t ↔ ∃ a u, ST.Returns x a s u ∧ ST.Returns (f a) b u t := by
  constructor
  · intro h
    rw [ST.Returns, ST.bind_eq] at h
    exact ⟨(x s).val, (x s).state, rfl, h⟩
  · rintro ⟨a, u, hx, hf⟩
    rw [ST.Returns, ST.bind_eq, hx]
    exact hf

end Hydra.WP
