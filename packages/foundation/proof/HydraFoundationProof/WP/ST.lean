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
  · intro α x; funext s; show EST.bind x EST.pure s = x s; unfold EST.bind EST.pure; cases x s <;> rfl
  · intro α β a f; funext s; rfl
  · intro α β γ x f g; funext s; show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
    unfold EST.bind; cases x s <;> rfl

public instance {σ : Type} : LawfulMonad (ST σ) := by
  refine LawfulMonad.mk' (ST σ) ?_ ?_ ?_
  · intro α x; funext s; show ST.bind x ST.pure s = x s; unfold ST.bind ST.pure; cases x s; rfl
  · intro α β a f; funext s; rfl
  · intro α β γ x f g; funext s; show ST.bind (ST.bind x f) g s = ST.bind x (fun a => ST.bind (f a) g) s
    unfold ST.bind; cases x s; rfl

public instance EST.wpInst {ε σ α : Type} :
    WP (EST ε σ α) α (WorldToken σ → Prop) (ε → WorldToken σ → Prop) where
  trans x := PredTrans.mk (fun post eposts s => match x s with
    | .ok a s' => post a s' | .error e s' => eposts e s') fun hpost heposts s => by
    cases hxs : x s with | ok _ _ => simpa [hxs] using hpost _ _ | error _ _ => simpa [hxs] using heposts _ _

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
    simp only [WP.trans_apply_eq, EST.wp_apply_eq, meet_apply]; cases x s <;> exact PartialOrder.rel_refl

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
    simp only [WP.trans_apply_eq, ST.wp_apply_eq, meet_apply]; cases x s; exact PartialOrder.rel_refl

@[spec]
public theorem Spec.throw_EST {ε σ α : Type} (e : ε)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExceptOf.throw e : EST ε σ α) (eposts e) post eposts :=
  Triple.intro fun s h => by rw [EST.wp_apply_eq]; exact h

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
  | error e s' => rw [hxs] at hs; dsimp only at hs; rwa [EST.wp_apply_eq] at hs

@[spec]
public theorem Spec.tryCatch_MonadExcept_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExcept.tryCatch x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts := Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.tryCatchThe_EST {ε σ α : Type} (x : EST ε σ α) (h : ε → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (tryCatchThe ε x h)
      (fun s => wp x post (fun e s' => wp (h e) post eposts s') s)
      post eposts := Spec.tryCatch_EST x h post eposts

@[spec]
public theorem Spec.orElse_EST {ε σ α : Type} (x : EST ε σ α) (h : Unit → EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (OrElse.orElse x h)
      (fun s => wp x post (fun _ s' => wp (h ()) post eposts s') s)
      post eposts := Spec.tryCatch_EST x (fun _ => h ()) post eposts

@[spec]
public theorem Spec.hOrElse_EST {ε σ α : Type} (x h : EST ε σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (x <|> h)
      (fun s => wp x post (fun _ s' => wp h post eposts s') s)
      post eposts := Spec.orElse_EST x (fun _ => h) post eposts

@[spec]
public theorem Spec.tryFinally'_EST {ε σ α β : Type} (x : EST ε σ α) (f : Option α → EST ε σ β)
    (post : α × β → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (tryFinally' x f)
      (wp x (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') eposts s')
        (fun e s' => wp (f none) (fun _ s'' => eposts e s'') eposts s')) post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [EST.wp_apply_eq] at hs ⊢; dsimp only [MonadFinally.tryFinally', instMonadFinallyEST]
  cases hxs : x s with
  | ok a s' => rw [hxs] at hs; dsimp only at hs ⊢; rw [EST.wp_apply_eq] at hs; cases hfs : f (some a) s' <;> rw [hfs] at hs <;> exact hs
  | error _ s' => rw [hxs] at hs; dsimp only at hs ⊢; rw [EST.wp_apply_eq] at hs; cases hfs : f none s' <;> rw [hfs] at hs <;> exact hs

@[spec]
public theorem Spec.tryFinally'_ST {σ α β : Type} (x : ST σ α) (f : Option α → ST σ β)
    (post : α × β → WorldToken σ → Prop) (eposts : EStack⟨⟩) :
    Triple (tryFinally' x f)
      (wp x (fun a s' => wp (f (some a)) (fun b s'' => post (a, b) s'') estack⟨⟩ s') estack⟨⟩) post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [ST.wp_apply_eq] at hs ⊢; dsimp only [MonadFinally.tryFinally', instMonadFinallyST]
  cases hxs : x s with
  | mk a s' => rw [hxs] at hs; dsimp only at hs; rw [ST.wp_apply_eq] at hs; cases hfs : f (some a) s' with | mk _ _ => rw [hfs] at hs; exact hs

public theorem Spec.tryFinally_EST {ε σ α β : Type} (x : EST ε σ α) (cleanup : EST ε σ β)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (_root_.tryFinally x cleanup)
      (wp x (fun a s' => wp cleanup (fun _ s'' => post a s'') eposts s')
        (fun e s' => wp cleanup (fun _ s'' => eposts e s'') eposts s'))
      post eposts := by
  refine Triple.intro fun s hs => ?_
  rw [_root_.tryFinally]
  exact WPMonad.map_le_wp_map (fun p => p.1) (tryFinally' x (fun _ => cleanup)) post eposts s
    ((Spec.tryFinally'_EST x (fun _ => cleanup) (fun p => post p.1) eposts).le_wp s hs)

@[spec]
public theorem Spec.ofExcept_EST {ε σ α : Type} (e : Except ε α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadExcept.ofExcept e : EST ε σ α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts err s))
      post eposts :=
  Triple.intro fun s ⟨hok, herr⟩ => by rw [EST.wp_apply_eq]; cases he : e with | ok a => exact hok a he | error err => exact herr err he

@[spec]
public theorem Spec.monadLift_ST_EST {ε σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple (MonadLift.monadLift x : EST ε σ α) (wp x post estack⟨⟩) post eposts := by
  refine Triple.intro fun s h => ?_
  rw [ST.wp_apply_eq] at h; rw [EST.wp_apply_eq]
  change match x s with | .mk a s' => post a s'
  cases hx : x s with | mk a s' => rw [hx] at h; exact h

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
      post eposts :=
  Triple.intro fun s ⟨hok, herr⟩ => by
    rw [EST.wp_apply_eq]
    cases hxs : x s with | ok a s' => exact hok a s' hxs | error e s' => exact herr e s' hxs

@[spec low]
public theorem Spec.call_ST {σ α : Type} (x : ST σ α)
    (post : α → WorldToken σ → Prop) (eposts : EStack⟨⟩) :
    Triple x (fun s => ∀ a s', x s = .mk a s' → post a s') post eposts :=
  Triple.intro fun s h => by
    rw [ST.wp_apply_eq]; cases hxs : x s with | mk a s' => exact h a s' hxs

public theorem Spec.call_ExceptT_EST {ε ε' σ α : Type} (x : ExceptT ε (EST ε' σ) α)
    (post : α → WorldToken σ → Prop) (eposts : (ε → WorldToken σ → Prop) × (ε' → WorldToken σ → Prop)) :
    Triple x
      (fun s => (∀ a s', x.run s = .ok (.ok a) s' → post a s') ∧
        (∀ e s', x.run s = .ok (.error e) s' → eposts.1 e s') ∧
        (∀ e' s', x.run s = .error e' s' → eposts.2 e' s'))
      post eposts := by
  refine Triple.intro fun s ⟨hok, herr, hio⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.pushExceptT, PredTrans.apply_mk]
  cases hxs : x.run s with
  | ok res s' => cases res with | ok a => exact hok a s' hxs | error e => exact herr e s' hxs
  | error e' s' => exact hio e' s' hxs

public theorem Spec.call_OptionT_EST {ε σ α : Type} (x : OptionT (EST ε σ) α)
    (post : α → WorldToken σ → Prop) (eposts : (Unit → WorldToken σ → Prop) × (ε → WorldToken σ → Prop)) :
    Triple x
      (fun s => (∀ a s', x.run s = .ok (some a) s' → post a s') ∧
        (∀ s', x.run s = .ok none s' → eposts.1 () s') ∧
        (∀ e s', x.run s = .error e s' → eposts.2 e s'))
      post eposts := by
  refine Triple.intro fun s ⟨hsome, hnone, hio⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.pushOptionT, PredTrans.apply_mk]
  cases hxs : x.run s with
  | ok res s' => cases res with | some a => exact hsome a s' hxs | none => exact hnone s' hxs
  | error e s' => exact hio e s' hxs

public theorem Spec.call_ReaderT_EST {ρ ε σ α : Type} (x : ReaderT ρ (EST ε σ) α)
    (post : α → ρ → WorldToken σ → Prop) (eposts : ε → WorldToken σ → Prop) :
    Triple x
      (fun r s => (∀ a s', x.run r s = .ok a s' → post a r s') ∧
        (∀ e s', x.run r s = .error e s' → eposts e s'))
      post eposts := by
  refine Triple.intro fun r s ⟨hok, herr⟩ => ?_
  simp only [WP.wp, WP.trans, PredTrans.apply_mk]
  cases hxs : x.run r s with | ok a s' => exact hok a s' hxs | error e s' => exact herr e s' hxs

public theorem Spec.ofExcept_ExceptT_EST {ε ε' σ α : Type} (e : Except ε α)
    (post : α → WorldToken σ → Prop) (eposts : (ε → WorldToken σ → Prop) × (ε' → WorldToken σ → Prop)) :
    Triple (MonadExcept.ofExcept e : ExceptT ε (EST ε' σ) α)
      (fun s => (∀ a, e = .ok a → post a s) ∧ (∀ err, e = .error err → eposts.1 err s)) post eposts :=
  Triple.intro fun s ⟨hok, herr⟩ => (Spec.call_ExceptT_EST _ post eposts).le_wp s (by
    cases e <;> (refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
      change EST.pure _ s = _ at h <;> unfold EST.pure at h <;> simp_all))

/-! ## `Triple` outcome bridges for `EST` and `ST` -/

/-- Backward outcome inversion for an `EST` action returning `.ok a t`. -/
public theorem Triple.of_EST_ok {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (h : x s = .ok a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) (fun _ _ => True)) : P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `EST` action returning `.error e t`. -/
public theorem Triple.of_EST_error {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ} {P : Prop}
    (h : x s = .error e t)
    (ht : Triple x (fun u => u = s) (fun _ _ => True) (fun err u => err = e → u = t → P)) : P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Backward outcome inversion for an `ST` action returning `⟨a, t⟩`. -/
public theorem Triple.of_ST {σ α : Type} {x : ST σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (h : x s = .mk a t)
    (ht : Triple x (fun u => u = s) (fun r u => r = a → u = t → P) estack⟨⟩) : P := by
  have hwp := ht.le_wp s rfl; rw [ST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Forward `ST` verification via `Triple` and `vcgen`. -/
public theorem Triple.ST_of {σ α : Type} {x : ST σ α} {a : α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) estack⟨⟩) : x s = .mk a t := by
  have hwp := ht.le_wp s rfl; rw [ST.wp_apply_eq] at hwp
  cases hxs : x s with | mk r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Forward `.ok` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_ok_of {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun r u => r = a ∧ u = t) (fun _ _ => False)) : x s = .ok a t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl
  | error _ _ => rw [hxs] at hwp; exact False.elim hwp

/-- Forward `.error` existence for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_exists_error_of {ε σ α : Type} {x : EST ε σ α} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun _ u => u = t)) : ∃ e, x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok _ _ => rw [hxs] at hwp; exact False.elim hwp
  | error e u => rw [hxs] at hwp; subst hwp; exact ⟨e, rfl⟩

/-- Forward `.error` verification for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_error_of {ε σ α : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ}
    (ht : Triple x (fun u => u = s) (fun _ _ => False) (fun err u => err = e ∧ u = t)) : x s = .error e t := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok _ _ => rw [hxs] at hwp; exact False.elim hwp
  | error err u => rw [hxs] at hwp; obtain ⟨rfl, rfl⟩ := hwp; rfl

/-- Bidirectional `.ok` characterization for `EST` via `Triple` and `vcgen`. -/
public theorem Triple.EST_iff_ok {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} {P : Prop}
    (ht : Triple x (fun u => u = s) (fun r u => (r = a ∧ u = t) ↔ P) (fun _ _ => ¬P)) :
    x s = .ok a t ↔ P := by
  have hwp := ht.le_wp s rfl; rw [EST.wp_apply_eq] at hwp
  cases hxs : x s with
  | ok r u => rw [hxs] at hwp; simpa [EST.Out.ok.injEq] using hwp
  | error _ _ => rw [hxs] at hwp; exact iff_of_false (by intro h; cases h) hwp

/-- Backward outcome inversion for an `ExceptT` action over `EST` returning `.ok a t`. -/
public theorem Triple.of_ExceptT_run_EST {ε ε' σ α : Type} {x : ExceptT ε (EST ε' σ) α}
    {a : Except ε α} {s t : WorldToken σ} {P : Prop}
    (h : x.run s = .ok a t)
    (ht : Triple x (fun u => u = s)
      (fun r u => .ok r = a → u = t → P)
      (fun err u => .error err = a → u = t → P, fun _ _ => True)) : P := by
  have hwp := (Spec.run_ExceptT x _ _).le_wp s (ht.le_wp s rfl)
  rw [EST.wp_apply_eq, h] at hwp; cases a <;> exact hwp rfl rfl

/-! ## `Returns` and operational bridge lemmas for `EST` and `ST` -/

/-- Outcome predicate for `EST` returning `.ok a t` from state `s`. -/
@[expose] public def EST.Returns {ε σ α : Type} (x : EST ε σ α) (a : α) (s t : WorldToken σ) : Prop := x s = .ok a t

/-- Outcome predicate for `ST` returning `⟨a, t⟩` from state `s`. -/
@[expose] public def ST.Returns {σ α : Type} (x : ST σ α) (a : α) (s t : WorldToken σ) : Prop := x s = .mk a t

/-- Evaluate an `EST` bind after the first action has returned `.ok a t`. -/
public theorem EST.bind_of_ok {ε σ α β : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ}
    (f : α → EST ε σ β) (h : x s = .ok a t) : (x >>= f) s = f a t := by
  change EST.bind x f s = f a t; unfold EST.bind; rw [h]

/-- Evaluate an `EST` bind after the first action has returned `.error e t`. -/
public theorem EST.bind_of_error {ε σ α β : Type} {x : EST ε σ α} {e : ε} {s t : WorldToken σ}
    (f : α → EST ε σ β) (h : x s = .error e t) : (x >>= f) s = .error e t := by
  change EST.bind x f s = .error e t; unfold EST.bind; rw [h]

/-- Evaluate `pure` on `EST`. -/
public theorem EST.pure_eq {ε σ α : Type} (a : α) (s : WorldToken σ) : (pure a : EST ε σ α) s = .ok a s := by change EST.pure a s = _; rfl
/-- Invert a successful `EST` `pure`. -/
public theorem EST.pure_ok {ε σ α : Type} {a b : α} {s t : WorldToken σ} (h : (pure a : EST ε σ α) s = .ok b t) : a = b ∧ s = t := by rw [EST.pure_eq] at h; exact EST.Out.ok.inj h
/-- Characterization of `EST` `pure` returning `.ok b t`. -/
@[grind =] public theorem EST.pure_ok_iff {ε σ α : Type} {a b : α} {s t : WorldToken σ} : (pure a : EST ε σ α) s = .ok b t ↔ a = b ∧ s = t :=
  ⟨EST.pure_ok, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ EST.pure_eq a s⟩
/-- A `pure` action in `EST` cannot return `.error`. -/
public theorem EST.pure_error_absurd {ε σ α : Type} {a : α} {e : ε} {s t : WorldToken σ} (h : (pure a : EST ε σ α) s = .error e t) : False := by rw [EST.pure_eq] at h; cases h
/-- Evaluate `pure` on `ST`. -/
public theorem ST.pure_eq {σ α : Type} (a : α) (s : WorldToken σ) : (pure a : ST σ α) s = .mk a s := by change ST.pure a s = _; rfl
/-- Characterization of `ST` `pure` returning `⟨b, t⟩`. -/
@[grind =] public theorem ST.pure_mk_iff {σ α : Type} {a b : α} {s t : WorldToken σ} : (pure a : ST σ α) s = .mk b t ↔ a = b ∧ s = t := by rw [ST.pure_eq]; simp [ST.Out.mk.injEq]
/-- Evaluate `throw` on `EST`. -/
public theorem EST.throw_eq {ε σ α : Type} (e : ε) (s : WorldToken σ) : (throw e : EST ε σ α) s = .error e s := by change EST.throw e s = _; rfl
/-- A `throw` action in `EST` cannot return `.ok`. -/
public theorem EST.throw_ok_absurd {ε σ α : Type} {e : ε} {a : α} {s t : WorldToken σ} (h : (throw e : EST ε σ α) s = .ok a t) : False := by rw [EST.throw_eq] at h; cases h
/-- Characterization of `EST` `throw` returning `.error e' t`. -/
@[grind =] public theorem EST.throw_error_iff {ε σ α : Type} {e e' : ε} {s t : WorldToken σ} : (throw e : EST ε σ α) s = .error e' t ↔ e = e' ∧ s = t := by rw [EST.throw_eq]; simp [EST.Out.error.injEq]

/-- Full expansion of `EST` bind. -/
public theorem EST.bind_eq {ε σ α β : Type} (x : EST ε σ α) (f : α → EST ε σ β) (s : WorldToken σ) :
    (x >>= f) s = match x s with | .ok a u => f a u | .error e u => .error e u := by
  cases hx : x s with | ok _ _ => exact EST.bind_of_ok f hx | error _ _ => exact EST.bind_of_error f hx

/-- Invert a successful `EST` bind. -/
public theorem EST.bind_ok {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {b : β} {s t : WorldToken σ} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  rw [EST.bind_eq] at h
  cases hx : x s with | ok a u => rw [hx] at h; exact ⟨a, u, rfl, h⟩ | error _ _ => rw [hx] at h; cases h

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
  | error _ _ => rw [hx] at h; dsimp only at h; obtain ⟨rfl, rfl⟩ := EST.Out.error.inj h; exact .inl rfl

/-- Characterization of `EST` bind returning `.error e t`. -/
@[grind =]
public theorem EST.bind_error_iff {ε σ α β : Type} {x : EST ε σ α} {f : α → EST ε σ β}
    {e : ε} {s t : WorldToken σ} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t :=
  ⟨EST.bind_error, fun h => h.elim (EST.bind_of_error f) fun ⟨_, _, hx, hf⟩ => (EST.bind_of_ok f hx).trans hf⟩

/-- Evaluate an `EST` bind starting with `throw e`. -/
public theorem EST.bind_throw_eq {ε σ α β : Type} (e : ε) (f : α → EST ε σ β) (s : WorldToken σ) :
    ((throw e : EST ε σ α) >>= f) s = .error e s := EST.bind_of_error f (EST.throw_eq e s)

/-- Binding after `throw` in `EST` cannot return `.ok`. -/
public theorem EST.throw_bind_ok_absurd {ε σ α β : Type} {e : ε} {f : α → EST ε σ β}
    {b : β} {s t : WorldToken σ} (h : (throw e >>= f) s = .ok b t) : False := by
  obtain ⟨_, _, ht, _⟩ := EST.bind_ok h; exact EST.throw_ok_absurd ht

/-- Evaluate `f <$> x` on `EST` after `x` returns `.ok a t`. -/
public theorem EST.map_of_ok {ε σ α β : Type} (f : α → β) {x : EST ε σ α} {a : α}
    {s t : WorldToken σ} (h : x s = .ok a t) : (f <$> x) s = .ok (f a) t := by
  rw [map_eq_pure_bind, EST.bind_of_ok _ h, EST.pure_eq]

/-- Characterization of `discard x` in `EST` returning `.ok () t`. -/
@[grind =]
public theorem EST.discard_ok_iff {ε σ α : Type} {x : EST ε σ α} {s t : WorldToken σ} :
    (discard x : EST ε σ Unit) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  rw [Functor.discard, LawfulFunctor.map_const]
  change (Function.const α PUnit.unit <$> x) s = .ok () t ↔ _
  rw [map_eq_pure_bind, EST.bind_ok_iff]; simp [EST.pure_ok_iff]

/-- Invert `(discard x : EST ε σ Unit) s = .ok () t`. -/
public theorem EST.discard_ok {ε σ α : Type} {x : EST ε σ α} {s t : WorldToken σ}
    (h : discard x s = .ok () t) : ∃ a, x s = .ok a t := EST.discard_ok_iff.mp h

/-- Invert a successful `tryFinally` in `EST`. -/
public theorem EST.tryFinally_ok {ε σ α : Type} {x : EST ε σ α} {cleanup : EST ε σ Unit}
    {a : α} {s t : WorldToken σ} (h : tryFinally x cleanup s = .ok a t) :
    ∃ u, x s = .ok a u ∧ cleanup u = .ok () t := by
  have hwp := (Spec.tryFinally_EST x cleanup
    (fun r v => r = a → v = t → ∃ u, x s = .ok a u ∧ cleanup u = .ok () t) (fun _ _ => True)).le_wp s (by
    rw [EST.wp_apply_eq]; cases hxs : x s with
    | error _ u => dsimp only; rw [EST.wp_apply_eq]; cases cleanup u <;> trivial
    | ok _ u => dsimp only; rw [EST.wp_apply_eq]; cases hcu : cleanup u with
      | error _ _ => trivial | ok u' _ => cases u'; intro hr hv; subst hr hv; exact ⟨u, rfl, hcu⟩)
  rw [EST.wp_apply_eq, h] at hwp; exact hwp rfl rfl

/-- Construct a successful `tryFinally` in `EST`. -/
public theorem EST.tryFinally_ok_of {ε σ α β : Type} {x : EST ε σ α} {cleanup : EST ε σ β}
    {a : α} {b : β} {s u t : WorldToken σ} (hx : x s = .ok a u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .ok a t := by
  refine Triple.EST_ok_of (Triple.intro fun w hw => ?_); cases hw
  refine (Spec.tryFinally_EST x cleanup (fun r v => r = a ∧ v = t) (fun _ _ => False)).le_wp s ?_
  rw [EST.wp_apply_eq, hx]; dsimp only; rw [EST.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Construct a failing `tryFinally` in `EST` when the main action fails and cleanup succeeds. -/
public theorem EST.tryFinally_error_of {ε σ α β : Type} {x : EST ε σ α} {cleanup : EST ε σ β}
    {e : ε} {b : β} {s u t : WorldToken σ} (hx : x s = .error e u) (hc : cleanup u = .ok b t) :
    tryFinally x cleanup s = .error e t := by
  refine Triple.EST_error_of (Triple.intro fun w hw => ?_); cases hw
  refine (Spec.tryFinally_EST x cleanup (fun _ _ => False) (fun err v => err = e ∧ v = t)).le_wp s ?_
  rw [EST.wp_apply_eq, hx]; dsimp only; rw [EST.wp_apply_eq, hc]; exact ⟨rfl, rfl⟩

/-- Full expansion of `ST` bind. -/
public theorem ST.bind_eq {σ α β : Type} (x : ST σ α) (f : α → ST σ β) (s : WorldToken σ) :
    (x >>= f) s = f (x s).val (x s).state := by
  change ST.bind x f s = f (x s).val (x s).state; unfold ST.bind; cases x s; rfl

/-- Evaluate an `ST` bind after the first action returns `⟨a, t⟩`. -/
public theorem ST.bind_of_mk {σ α β : Type} {x : ST σ α} {a : α} {s t : WorldToken σ}
    (f : α → ST σ β) (h : x s = .mk a t) : (x >>= f) s = f a t := by rw [ST.bind_eq, h]

/-- Characterization of `ST` bind returning `⟨b, t⟩`. -/
@[grind =]
public theorem ST.bind_mk_iff {σ α β : Type} {x : ST σ α} {f : α → ST σ β}
    {b : β} {s t : WorldToken σ} : (x >>= f) s = .mk b t ↔ f (x s).val (x s).state = .mk b t := by rw [ST.bind_eq]

/-- Evaluate `f <$> x` on `ST`. -/
public theorem ST.map_eq {σ α β : Type} (f : α → β) (x : ST σ α) (s : WorldToken σ) :
    (f <$> x) s = .mk (f (x s).val) (x s).state := by rw [map_eq_pure_bind, ST.bind_eq, ST.pure_eq]

@[simp, grind =]
public theorem ST.Returns.pure_iff {σ α : Type} {a b : α} {s t : WorldToken σ} :
    ST.Returns (pure a : ST σ α) b s t ↔ a = b ∧ s = t := ST.pure_mk_iff

@[simp, grind =]
public theorem ST.Returns.bind_iff {σ α β : Type} {x : ST σ α} {f : α → ST σ β}
    {b : β} {s t : WorldToken σ} :
    ST.Returns (x >>= f) b s t ↔ ∃ a u, ST.Returns x a s u ∧ ST.Returns (f a) b u t := by
  constructor
  · intro h; rw [ST.Returns, ST.bind_eq] at h; exact ⟨(x s).val, (x s).state, rfl, h⟩
  · rintro ⟨_, _, hx, hf⟩; rw [ST.Returns, ST.bind_eq, hx]; exact hf

/-! ## Transformer (`OptionT` / `ExceptT` / `ReaderT`) bridge lemmas over `EST` -/

/-- Characterization of `(x >>= k).run s = .ok (some v) t` in `OptionT (EST ε σ)`. -/
@[grind =]
public theorem OptionT.bind_some_iff_EST {ε σ α β : Type} {x : OptionT (EST ε σ) α}
    {k : α → OptionT (EST ε σ) β} {v : β} {s t : WorldToken σ} :
    (x >>= k).run s = .ok (some v) t ↔
      ∃ a m, x.run s = .ok (some a) m ∧ (k a).run m = .ok (some v) t := by
  constructor
  · intro ok; obtain ⟨res, m, hx, hk⟩ := EST.bind_ok ok
    cases res with | none => cases (EST.pure_ok hk).1 | some a => exact ⟨a, m, hx, hk⟩
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | some a => (k a).run | none => pure none) s = .ok (some v) t
    rwa [EST.bind_of_ok _ hx]

/-- Characterization of `(OptionT.lift x).run s = .ok (some a) t` in `EST ε σ`. -/
@[grind =]
public theorem OptionT.lift_some_iff_EST {ε σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} :
    (OptionT.lift x).run s = .ok (some a) t ↔ x s = .ok a t := by
  constructor
  · intro ok; obtain ⟨_, _, hx, hp⟩ := EST.bind_ok ok; obtain ⟨hs, rfl⟩ := EST.pure_ok hp; cases hs; exact hx
  · intro hx; change (x >>= fun a => pure (some a)) s = .ok (some a) t; rw [EST.bind_of_ok _ hx, EST.pure_eq]

/-- Characterization of `(guard p : OptionT (EST ε σ) Unit).run s = .ok (some ()) t`. -/
@[grind =]
public theorem OptionT.guard_some_iff_EST {ε σ : Type} {p : Prop} [Decidable p] {s t : WorldToken σ} :
    (guard p : OptionT (EST ε σ) Unit).run s = .ok (some ()) t ↔ p ∧ s = t := by
  by_cases hp : p <;> simp [guard, hp, pure, OptionT.pure, OptionT.mk, OptionT.run, failure, OptionT.fail, EST.pure]

/-- `failure` in `OptionT (EST ε σ)` cannot return `some`. -/
public theorem OptionT.fail_EST_some_absurd {ε σ α : Type} {x : α} {s t : WorldToken σ}
    (h : (failure : OptionT (EST ε σ) α).run s = .ok (some x) t) : False := by
  cases (EST.pure_ok (h := h)).1

/-- Lifting a `throw` into `OptionT (EST ε σ)` cannot return `some`. -/
public theorem OptionT.lift_throw_EST_some_absurd {ε σ α : Type} {e : ε} {x : α} {s t : WorldToken σ}
    (h : (OptionT.lift (throw e : EST ε σ α)).run s = .ok (some x) t) : False := by
  obtain ⟨_, _, ht, _⟩ := EST.bind_ok h; exact EST.throw_ok_absurd ht

/-- Characterization of `(x >>= k).run s = .ok (.ok b) t` in `ExceptT ε' (EST ε σ)`. -/
@[grind =]
public theorem ExceptT.bind_ok_iff_EST {ε ε' σ α β : Type} {x : ExceptT ε' (EST ε σ) α}
    {k : α → ExceptT ε' (EST ε σ) β} {b : β} {s t : WorldToken σ} :
    (x >>= k).run s = .ok (.ok b) t ↔
      ∃ a m, x.run s = .ok (.ok a) m ∧ (k a).run m = .ok (.ok b) t := by
  constructor
  · intro ok; obtain ⟨res, m, hx, hk⟩ := EST.bind_ok ok
    cases res with | error => cases (EST.pure_ok hk).1 | ok a => exact ⟨a, m, hx, hk⟩
  · rintro ⟨a, m, hx, hk⟩
    change (x.run >>= fun | Except.ok a => (k a).run | Except.error e => pure (.error e)) s = .ok (.ok b) t
    rwa [EST.bind_of_ok _ hx]

/-- Characterization of `(ExceptT.lift x).run s = .ok (.ok a) t` in `EST ε σ`. -/
@[grind =]
public theorem ExceptT.lift_ok_iff_EST {ε ε' σ α : Type} {x : EST ε σ α} {a : α} {s t : WorldToken σ} :
    (ExceptT.lift x : ExceptT ε' (EST ε σ) α).run s = .ok (.ok a) t ↔ x s = .ok a t := by
  constructor
  · intro ok; obtain ⟨_, _, hx, hp⟩ := EST.bind_ok ok; obtain ⟨ho, rfl⟩ := EST.pure_ok hp; cases ho; exact hx
  · intro hx; change (x >>= fun a => pure (Except.ok a)) s = EST.Out.ok (Except.ok a) t
    rw [EST.bind_of_ok _ hx, EST.pure_eq]

/-! ## `mapM`, `mapIdxM`, and `forIn` lemmas over `EST` and `ST` -/

/-- Stateful invariant induction for `List.mapM` over `EST`. -/
public theorem List.mapM_EST_inv {ε σ α β : Type} {f : α → EST ε σ β} {xs : List α} {ys : List β}
    {s t : WorldToken σ} (Inv : List α → List β → WorldToken σ → Prop)
    (hstep : ∀ pref cur suff acc u y v,
      xs = pref ++ cur :: suff → Inv pref acc u → f cur u = .ok y v → Inv (pref ++ [cur]) (acc ++ [y]) v)
    (hinit : Inv [] [] s) (run : xs.mapM f s = .ok ys t) : Inv xs ys t := by
  induction xs generalizing s ys Inv with
  | nil =>
    rw [List.mapM_nil] at run; obtain ⟨hm, rfl⟩ := EST.pure_ok run; cases hm; exact hinit
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y, u, first, rest⟩ := EST.bind_ok run
    obtain ⟨ys', v, tail, done⟩ := EST.bind_ok rest
    obtain ⟨hd, rfl⟩ := EST.pure_ok done; cases hd
    exact ih (fun pref acc w => Inv (x :: pref) (y :: acc) w)
      (fun pref cur suff acc w z v' hxs => hstep (x :: pref) cur suff (y :: acc) w z v' (by simpa using hxs))
      (hstep [] x xs [] s y u rfl hinit first) tail

/-- Relate `List.mapM` over `EST` when each step relates its input/output and preserves state. -/
public theorem List.mapM_EST_ok {ε σ α β : Type} {f : α → EST ε σ β} {xs : List α} {ys : List β}
    {s t : WorldToken σ} (R : α → β → Prop)
    (step : ∀ x y (u v : WorldToken σ), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.length = ys.length ∧ (∀ i (hx : i < xs.length) (hy : i < ys.length), R xs[i] ys[i]) ∧ s = t := by
  exact List.mapM_EST_inv
    (fun pref acc w => pref.length = acc.length ∧
      (∀ i (hx : i < pref.length) (hy : i < acc.length), R pref[i] acc[i]) ∧ s = w)
    (fun pref cur suff acc u y v _ ⟨hlen, hi, hsu⟩ hf => by
      obtain ⟨hR, huv⟩ := step _ _ _ _ hf
      refine ⟨by simp [hlen], fun i hx hy => ?_, hsu.trans huv⟩
      by_cases hlt : i < pref.length
      · simpa [List.getElem_append_left hlt, List.getElem_append_left (by omega : i < acc.length)] using hi i hlt (by omega)
      · have heq : i = pref.length := by simp at hx; omega
        subst heq; simpa [hlen] using hR)
    ⟨rfl, fun _ hx => absurd hx (by simp), rfl⟩ run

/-- Relate `Array.mapM` over `EST` when each step relates its input/output and preserves state. -/
public theorem Array.mapM_EST_ok {ε σ α β : Type} {f : α → EST ε σ β} {xs : Array α} {ys : Array β}
    {s t : WorldToken σ} (R : α → β → Prop)
    (step : ∀ x y (u v : WorldToken σ), f x u = .ok y v → R x y ∧ u = v)
    (run : xs.mapM f s = .ok ys t) :
    xs.size = ys.size ∧ (∀ i (hx : i < xs.size) (hy : i < ys.size), R xs[i] ys[i]) ∧ s = t := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]; exact EST.bind_ok_iff.mpr ⟨ys, t, run, EST.pure_eq _ _⟩
  exact List.mapM_EST_ok R step mapped

/-- Elementwise inversion for `Array.mapIdxM` over `ST`. -/
public theorem Array.mapIdxM_ST_getElem? {σ α β : Type} {xs : Array α} {ys : Array β}
    {f : Nat → α → ST σ β} {s t : WorldToken σ}
    (done : xs.mapIdxM f s = ⟨ys, t⟩) :
    ys.size = xs.size ∧
      ∀ (index : Nat) y, ys[index]? = some y → ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
  have loop (n j : Nat) (h : n + j = xs.size) (acc : Array β) (len : acc.size = j) (u : WorldToken σ)
      (out : Array.mapFinIdxM.map xs (fun i x _ => f i x) n j h acc u = ⟨ys, t⟩) :
      ys.size = xs.size ∧ ∀ (index : Nat) y, ys[index]? = some y →
        acc[index]? = some y ∨ ∃ x a b, xs[index]? = some x ∧ f index x a = ⟨y, b⟩ := by
    induction n generalizing j acc u with
    | zero => rw [Array.mapFinIdxM.map.eq_1, ST.pure_eq] at out; cases out; exact ⟨by omega, fun _ _ => .inl⟩
    | succ n ih =>
      rw [Array.mapFinIdxM.map.eq_2, ST.bind_eq] at out
      obtain ⟨size, entries⟩ := ih (j + 1) (by omega)
        (acc.push (f j xs[j] u).val) (by simp [len]) (f j xs[j] u).state out
      refine ⟨size, fun index y row => (entries index y row).elim (fun first => ?_) .inr⟩
      rw [Array.getElem?_push, len] at first
      split at first
      · cases first; subst index; exact .inr ⟨_, u, _, Array.getElem?_eq_getElem (by omega), rfl⟩
      · exact .inl first
  exact ⟨(loop xs.size 0 rfl _ rfl s done).1,
    fun i y row => ((loop xs.size 0 rfl _ rfl s done).2 i y row).resolve_left (by simp)⟩

/-- Elementwise inversion for `Array.mapM` over `EST`. -/
public theorem Array.mapM_EST_getElem? {ε σ α β : Type} {xs : Array α} {ys : Array β}
    {f : α → EST ε σ β} {s t : WorldToken σ} {index : Nat} {y : β}
    (done : xs.mapM f s = .ok ys t) (row : ys[index]? = some y) :
    ∃ x a b, xs[index]? = some x ∧ f x a = .ok y b := by
  have mapped : xs.toList.mapM f s = .ok ys.toList t := by
    rw [← Array.toList_mapM, ← bind_pure_comp]; exact EST.bind_ok_iff.mpr ⟨ys, t, done, EST.pure_eq _ _⟩
  have inv := List.mapM_EST_inv (f := f) (xs := xs.toList) (ys := ys.toList)
    (fun pref acc _ => acc.length = pref.length ∧
      ∀ (i : Nat) (y' : β), acc[i]? = some y' → ∃ x a b, pref[i]? = some x ∧ f x a = .ok y' b)
    (fun pref cur _ acc u y' v _ ⟨hlen, hacc⟩ hf => ⟨by simp [hlen], fun i z hz => by
      rw [List.getElem?_append] at hz; split at hz
      · obtain ⟨x, a, b, hx, hfx⟩ := hacc i z hz
        have hlt : i < pref.length := by cases Nat.lt_or_ge i pref.length with | inl h => exact h | inr hge => simp [List.getElem?_eq_none hge] at hx
        exact ⟨x, a, b, by rw [List.getElem?_append_left hlt]; exact hx, hfx⟩
      · have hidx : i = pref.length := by
          cases Nat.lt_or_ge (i - acc.length) 1 with | inl _ => omega | inr hgt => simp [List.getElem?_eq_none (by simpa using hgt : [y'].length ≤ i - acc.length)] at hz
        subst hidx; simp only [hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hz; subst hz
        exact ⟨cur, u, v, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, hf⟩⟩)
    ⟨rfl, fun _ _ h => by simp at h⟩ mapped
  obtain ⟨x, a, b, hx, hfx⟩ := inv.2 index y (by simpa using row)
  exact ⟨x, a, b, by simpa using hx, hfx⟩

/-- General `EST.Out` loop-invariant induction for `List.forIn` over `EST`. -/
public theorem List.forIn_EST_inv {ε σ α β : Type}
    (xs : List α) (init : β) (f : α → β → EST ε σ (ForInStep β))
    (inv : β → WorldToken σ → Prop) (doneInv : β → WorldToken σ → Prop)
    (errInv : ε → WorldToken σ → Prop)
    {s : WorldToken σ} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (herror : ∀ x ∈ xs, ∀ acc err u v, inv acc u → f x acc u = .error err v → errInv err v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u) :
    match forIn xs init f s with | .ok val t => doneInv val t | .error err t => errInv err t := by
  induction xs generalizing init s with
  | nil => simp only [List.forIn_nil]; rw [EST.pure_eq]; exact hfinish init s hinit
  | cons x rest ih =>
    simp only [List.forIn_cons]
    cases hstep : f x init s with
    | error err u => rw [EST.bind_of_error _ hstep]; exact herror x List.mem_cons_self init err s u hinit hstep
    | ok step u =>
      rw [EST.bind_of_ok _ hstep]
      cases step with
      | done next => dsimp only; rw [EST.pure_eq]; exact hdone x List.mem_cons_self init next s u hinit hstep
      | yield next =>
        exact ih next (hyield x List.mem_cons_self init next s u hinit hstep)
          (fun y hy => hyield y (List.mem_cons_of_mem x hy))
          (fun y hy => hdone y (List.mem_cons_of_mem x hy))
          (fun y hy => herror y (List.mem_cons_of_mem x hy))

/-- Stateful loop-invariant induction for `List.forIn` over `EST` (success case). -/
public theorem List.forIn_EST_ok_inv {ε σ α β : Type}
    (xs : List α) (init : β) (f : α → β → EST ε σ (ForInStep β))
    (inv : β → WorldToken σ → Prop) (doneInv : β → WorldToken σ → Prop)
    {s t : WorldToken σ} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t := by
  have h := List.forIn_EST_inv xs init f inv doneInv (fun _ _ => True) hinit hyield hdone
    (fun _ _ _ _ _ _ _ _ => trivial) hfinish
  rwa [run] at h

/-- Stateful loop-invariant induction for `Array.forIn` over `EST` (success case). -/
public theorem Array.forIn_EST_ok_inv {ε σ α β : Type}
    (xs : Array α) (init : β) (f : α → β → EST ε σ (ForInStep β))
    (inv : β → WorldToken σ → Prop) (doneInv : β → WorldToken σ → Prop)
    {s t : WorldToken σ} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t := by
  rw [← Array.forIn_toList] at run
  exact List.forIn_EST_ok_inv xs.toList init f inv doneInv hinit
    (fun x hx => hyield x (Array.mem_toList_iff.mp hx))
    (fun x hx => hdone x (Array.mem_toList_iff.mp hx)) hfinish run

/-- Loop invariant for `Array.forIn` over `EST`, preserving `P` across yield and done exits. -/
public theorem Array.forIn_EST_inv {ε σ α β : Type} {xs : Array α} {init out : β}
    {step : α → β → EST ε σ (ForInStep β)} {s t : WorldToken σ}
    (P : β → Prop) (hinit : P init)
    (hstep : ∀ x b u y v, P b → step x b u = .ok y v → P y.value)
    (run : forIn xs init step s = .ok out t) : P out :=
  Array.forIn_EST_ok_inv xs init step (fun b _ => P b) (fun b _ => P b) hinit
    (fun x _ b n u v hb h => hstep x b u (.yield n) v hb h)
    (fun x _ b n u v hb h => hstep x b u (.done n) v hb h)
    (fun _ _ h => h) run

end Hydra.WP
