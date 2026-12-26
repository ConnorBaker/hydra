module

public import HydraFoundationProof.WP.Core

/-! Pure `Except` inversion helpers, `OptionT (ReaderT _ IO)` guard lemmas,
`forIn` / `mapM` invariant lemmas, and the `peel_eio` tactic. Mathlib-free. -/

namespace Hydra.WP

open Std.WP

/-! ## `Except` inversion lemmas -/

/-- Invert `(x >>= k : Except ε β) = .ok b`. -/
public theorem Except.bind_ok {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with | error _ => contradiction | ok a => exact ⟨a, rfl, h⟩

/-- Characterization of `(x >>= k : Except ε β) = .ok b`. -/
@[grind =] public theorem Except.bind_ok_iff {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {b : β} :
    (x >>= k) = .ok b ↔ ∃ a, x = .ok a ∧ k a = .ok b :=
  ⟨Except.bind_ok, fun ⟨_, hx, hk⟩ => by rw [hx]; exact hk⟩

/-- Invert `(f <$> x : Except ε β) = .ok b`. -/
public theorem Except.map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with | error _ => contradiction | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- Characterization of `(f <$> x : Except ε β) = .ok b`. -/
@[grind =] public theorem Except.map_ok_iff {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b :=
  ⟨Except.map_ok, fun ⟨_, hx, hf⟩ => by rw [hx]; simp [Functor.map, Except.map, hf]⟩

/-- Invert `x.mapError f = .ok a`. -/
@[grind =] public theorem Except.mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by cases x <;> simp [Except.mapError]

/-- Characterization of `(x.mapError f >>= k) = .ok b`. -/
@[grind =] public theorem Except.mapError_bind_ok {ε ε' α β : Type} {f : ε → ε'} {x : Except ε α}
    {k : α → Except ε' β} {b : β} :
    (x.mapError f >>= k) = .ok b ↔ ∃ a, x = .ok a ∧ k a = .ok b := by
  rw [Except.bind_ok_iff]; simp only [Except.mapError_ok]

/-! ## `OptionT (ReaderT _ IO)` guard characterization -/

/-- Characterization of `(guard p : OptionT (ReaderT ρ IO) Unit).run.run r s = .ok (some u) t`. -/
@[grind =] public theorem OptionT.readerT_guard_some_iff {ρ : Type} {p : Prop} [Decidable p] {r : ρ}
    {u : Unit} {s t : World} :
    (guard p : OptionT (ReaderT ρ IO) Unit).run.run r s = .ok (some u) t ↔ p ∧ s = t := by
  cases u
  by_cases hp : p
  · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run, ReaderT.pure, ReaderT.run, true_and]
    exact EIO.pure_ok_iff.trans (by simp)
  · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run, ReaderT.run, false_and, iff_false]
    intro h; cases (EIO.pure_ok (h := h)).1

/-! ## `forIn` and `mapM` invariant lemmas -/

/-- Loop-invariant induction for `List.forIn` over `Except`. -/
public theorem List.forIn_except_ok_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → Except ε (ForInStep β)) (inv doneInv : β → Prop)
    (hinit : inv init) (hyield : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.yield next) → inv next)
    (hdone : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.done next) → doneInv next)
    (hfinish : ∀ acc, inv acc → doneInv acc) {out : β} (run : forIn xs init f = .ok out) : doneInv out := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at run; subst out; exact hfinish init hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, Except.bind_ok_iff] at run; obtain ⟨step, hstep, hnext⟩ := run
    cases step with
    | done _ => simp only [pure, Except.pure, Except.ok.injEq] at hnext; subst out; exact hdone x List.mem_cons_self _ _ hinit hstep
    | yield next => exact ih next (hyield x List.mem_cons_self _ _ hinit hstep) (fun y hy => hyield y (List.mem_cons_of_mem x hy)) (fun y hy => hdone y (List.mem_cons_of_mem x hy)) hnext

/-- Loop-invariant induction for `Array.forIn` over `Except`. -/
public theorem Array.forIn_except_ok_inv {ε α β : Type}
    (xs : Array α) (init : β) (f : α → β → Except ε (ForInStep β)) (inv doneInv : β → Prop)
    (hinit : inv init) (hyield : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.yield next) → inv next)
    (hdone : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.done next) → doneInv next)
    (hfinish : ∀ acc, inv acc → doneInv acc) {out : β} (run : forIn xs init f = .ok out) : doneInv out := by
  rw [← Array.forIn_toList] at run
  exact List.forIn_except_ok_inv xs.toList init f inv doneInv hinit
    (fun x hx => hyield x (Array.mem_toList_iff.mp hx)) (fun x hx => hdone x (Array.mem_toList_iff.mp hx)) hfinish run

/-- General `EST.Out` loop-invariant induction for `List.forIn` over `EIO`. -/
public theorem List.forIn_EIO_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop) (errInv : ε → World → Prop)
    {s : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (herror : ∀ x ∈ xs, ∀ acc err u v, inv acc u → f x acc u = .error err v → errInv err v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u) :
    match forIn xs init f s with | .ok val t => doneInv val t | .error err t => errInv err t := by
  induction xs generalizing init s with
  | nil => simp only [List.forIn_nil]; rw [EIO.pure_eq]; exact hfinish init s hinit
  | cons x rest ih =>
    simp only [List.forIn_cons]
    cases hstep : f x init s with
    | error err u => rw [EIO.bind_of_error _ hstep]; exact herror x List.mem_cons_self init err s u hinit hstep
    | ok step u =>
      rw [EIO.bind_of_ok _ hstep]
      cases step with
      | done next => dsimp only; rw [EIO.pure_eq]; exact hdone x List.mem_cons_self init next s u hinit hstep
      | yield next =>
        exact ih next (hyield x List.mem_cons_self init next s u hinit hstep)
          (fun y hy => hyield y (List.mem_cons_of_mem x hy))
          (fun y hy => hdone y (List.mem_cons_of_mem x hy))
          (fun y hy => herror y (List.mem_cons_of_mem x hy))

/-- Stateful loop-invariant induction for `List.forIn` over `EIO` (success case). -/
public theorem List.forIn_EIO_ok_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop)
    {s t : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t :=
  List.forIn_EST_ok_inv xs init f inv doneInv hinit hyield hdone hfinish run

/-- Stateful loop-invariant induction for `Array.forIn` over `EIO` (success case). -/
public theorem Array.forIn_EIO_ok_inv {ε α β : Type}
    (xs : Array α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop)
    {s t : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t :=
  Array.forIn_EST_ok_inv xs init f inv doneInv hinit hyield hdone hfinish run

/-- Every element in `xs.mapM f = .ok ys` (over `Except`) comes from applying `f` successfully. -/
public theorem Array.mapM_except_ok_mem {ε α β : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    xs.size = ys.size ∧ ∀ i (hx : i < xs.size) (hy : i < ys.size), f xs[i] = .ok ys[i] := by
  have hlist : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM, ← bind_pure_comp]; exact Except.bind_ok_iff.mpr ⟨ys, h, rfl⟩
  have go : ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
      as.length = bs.length ∧ ∀ i (ha : i < as.length) (hb : i < bs.length), f as[i] = .ok bs[i] := by
    intro as; induction as with
    | nil =>
      intro bs hm; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst bs
      exact ⟨rfl, fun _ ha => absurd ha (by simp)⟩
    | cons a rest ih =>
      intro bs hm; simp only [List.mapM_cons, Except.bind_ok_iff] at hm
      obtain ⟨b, hb, bs', hbs', heq⟩ := hm
      simp only [pure, Except.pure, Except.ok.injEq] at heq; subst bs
      obtain ⟨hlen, hi⟩ := ih bs' hbs'
      exact ⟨by simp [hlen], fun i ha hbp => by
        cases i with | zero => exact hb | succ j => exact hi j (by simpa using ha) (by simpa using hbp)⟩
  simpa using go xs.toList ys.toList hlist

/-! ## `peel_eio` tactic -/

/-- Unwind nested `EIO`, `IO.ofExcept`, `ExceptT`, `OptionT`, `ReaderT`, and
`Except` monadic success equations (`= .ok ...` / `= .ok (some ...) ...`),
optionally at a tactic location (`at h`). -/
macro "peel_eio" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [
      _root_.Hydra.WP.EIO.bind_ok_iff,
      _root_.Hydra.WP.EIO.pure_ok_iff,
      _root_.Hydra.WP.IO.ofExcept_ok_iff,
      _root_.Hydra.WP.ExceptT.bind_ok_iff,
      _root_.Hydra.WP.ExceptT.lift_ok_iff,
      _root_.Hydra.WP.OptionT.bind_some_iff,
      _root_.Hydra.WP.OptionT.lift_some_iff,
      _root_.Hydra.WP.OptionT.guard_some_iff,
      _root_.Hydra.WP.OptionT.readerT_guard_some_iff,
      _root_.Hydra.WP.OptionT.pure_some_iff,
      _root_.Hydra.WP.ReaderT.bind_ok_iff,
      _root_.Hydra.WP.ReaderT.lift_ok_iff,
      _root_.Hydra.WP.Except.bind_ok_iff,
      _root_.Hydra.WP.Except.map_ok_iff,
      _root_.Hydra.WP.Except.mapError_ok,
      _root_.Hydra.WP.Except.mapError_bind_ok,
      pure_bind] $[$loc]?)

end Hydra.WP
