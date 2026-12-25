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
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- Characterization of `(x >>= k : Except ε β) = .ok b`. -/
@[grind =]
public theorem Except.bind_ok_iff {ε α β : Type} {x : Except ε α} {k : α → Except ε β} {b : β} :
    (x >>= k) = .ok b ↔ ∃ a, x = .ok a ∧ k a = .ok b :=
  ⟨Except.bind_ok, fun ⟨_, hx, hk⟩ => by rw [hx]; exact hk⟩

/-- Invert `(f <$> x : Except ε β) = .ok b`. -/
public theorem Except.map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- Characterization of `(f <$> x : Except ε β) = .ok b`. -/
@[grind =]
public theorem Except.map_ok_iff {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} :
    (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b :=
  ⟨Except.map_ok, fun ⟨_, hx, hf⟩ => by rw [hx]; simp [Functor.map, Except.map, hf]⟩

/-- Invert `x.mapError f = .ok a`. -/
@[grind =]
public theorem Except.mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- Characterization of `(x.mapError f >>= k) = .ok b`. -/
@[grind =]
public theorem Except.mapError_bind_ok {ε ε' α β : Type} {f : ε → ε'} {x : Except ε α}
    {k : α → Except ε' β} {b : β} :
    (x.mapError f >>= k) = .ok b ↔ ∃ a, x = .ok a ∧ k a = .ok b := by
  rw [Except.bind_ok_iff]
  simp only [Except.mapError_ok]

/-! ## `OptionT (ReaderT _ IO)` guard characterization -/

/-- Characterization of `(guard p : OptionT (ReaderT ρ IO) Unit).run.run r s = .ok (some u) t`. -/
@[grind =]
public theorem OptionT.readerT_guard_some_iff {ρ : Type} {p : Prop} [Decidable p] {r : ρ}
    {u : Unit} {s t : World} :
    (guard p : OptionT (ReaderT ρ IO) Unit).run.run r s = .ok (some u) t ↔ p ∧ s = t := by
  constructor
  · intro ok
    by_cases hp : p
    · simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run,
        ReaderT.pure, ReaderT.run] at ok
      exact ⟨hp, (EIO.pure_ok ok).2⟩
    · simp only [guard, hp, ↓reduceIte, failure, OptionT.fail, OptionT.mk, OptionT.run,
        ReaderT.run] at ok
      cases (EIO.pure_ok ok).1
  · rintro ⟨hp, rfl⟩
    simp only [guard, hp, ↓reduceIte, pure, OptionT.pure, OptionT.mk, OptionT.run,
      ReaderT.pure, ReaderT.run]
    cases u
    exact EIO.pure_eq (some ()) s

/-! ## `forIn` and `mapM` invariant lemmas -/

/-- Loop-invariant induction for `List.forIn` over `Except`, supporting early
termination via `ForInStep.done`. -/
public theorem List.forIn_except_ok_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → Except ε (ForInStep β))
    (inv : β → Prop) (doneInv : β → Prop)
    (hinit : inv init)
    (hyield : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.yield next) → inv next)
    (hdone : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.done next) → doneInv next)
    (hfinish : ∀ acc, inv acc → doneInv acc)
    {out : β} (run : forIn xs init f = .ok out) : doneInv out := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at run
    subst out
    exact hfinish init hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, Except.bind_ok_iff] at run
    obtain ⟨step, hstep, hnext⟩ := run
    cases step with
    | done next =>
      simp only [pure, Except.pure, Except.ok.injEq] at hnext
      subst out
      exact hdone x List.mem_cons_self init next hinit hstep
    | yield next =>
      have hinv' := hyield x List.mem_cons_self init next hinit hstep
      exact ih next hinv'
        (fun y hy => hyield y (List.mem_cons_of_mem x hy))
        (fun y hy => hdone y (List.mem_cons_of_mem x hy))
        hnext

/-- Loop-invariant induction for `Array.forIn` over `Except`, supporting early
termination via `ForInStep.done`. -/
public theorem Array.forIn_except_ok_inv {ε α β : Type}
    (xs : Array α) (init : β) (f : α → β → Except ε (ForInStep β))
    (inv : β → Prop) (doneInv : β → Prop)
    (hinit : inv init)
    (hyield : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.yield next) → inv next)
    (hdone : ∀ x ∈ xs, ∀ acc next, inv acc → f x acc = .ok (.done next) → doneInv next)
    (hfinish : ∀ acc, inv acc → doneInv acc)
    {out : β} (run : forIn xs init f = .ok out) : doneInv out := by
  rw [← Array.forIn_toList] at run
  exact List.forIn_except_ok_inv xs.toList init f inv doneInv hinit
    (fun x hx => hyield x (Array.mem_toList_iff.mp hx))
    (fun x hx => hdone x (Array.mem_toList_iff.mp hx))
    hfinish run

/-- General `EST.Out` loop-invariant induction for `List.forIn` over `EIO`,
supporting early termination via `ForInStep.done` and thrown errors via `errInv`. -/
public theorem List.forIn_EIO_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop)
    (errInv : ε → World → Prop)
    {s : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (herror : ∀ x ∈ xs, ∀ acc err u v, inv acc u → f x acc u = .error err v → errInv err v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u) :
    match forIn xs init f s with
    | .ok val t => doneInv val t
    | .error err t => errInv err t := by
  induction xs generalizing init s with
  | nil =>
    simp only [List.forIn_nil]
    rw [show (pure init : EIO ε β) s = .ok init s from EIO.pure_eq init s]
    exact hfinish init s hinit
  | cons x rest ih =>
    simp only [List.forIn_cons]
    cases hstep : f x init s with
    | error err u =>
      rw [EIO.bind_of_error _ hstep]
      exact herror x List.mem_cons_self init err s u hinit hstep
    | ok step u =>
      rw [EIO.bind_of_ok _ hstep]
      cases step with
      | done next =>
        dsimp only
        rw [show (pure next : EIO ε β) u = .ok next u from EIO.pure_eq next u]
        exact hdone x List.mem_cons_self init next s u hinit hstep
      | yield next =>
        exact ih next (hyield x List.mem_cons_self init next s u hinit hstep)
          (fun y hy => hyield y (List.mem_cons_of_mem x hy))
          (fun y hy => hdone y (List.mem_cons_of_mem x hy))
          (fun y hy => herror y (List.mem_cons_of_mem x hy))

/-- Stateful loop-invariant induction for `List.forIn` over `EIO`, supporting
early termination via `ForInStep.done`. -/
public theorem List.forIn_EIO_ok_inv {ε α β : Type}
    (xs : List α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop)
    {s t : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t := by
  have h := List.forIn_EIO_inv xs init f inv doneInv (fun _ _ => True) hinit hyield hdone
    (fun _ _ _ _ _ _ _ _ => trivial) hfinish
  rwa [run] at h

/-- Stateful loop-invariant induction for `Array.forIn` over `EIO`, supporting
early termination via `ForInStep.done`. -/
public theorem Array.forIn_EIO_ok_inv {ε α β : Type}
    (xs : Array α) (init : β) (f : α → β → EIO ε (ForInStep β))
    (inv : β → World → Prop) (doneInv : β → World → Prop)
    {s t : World} (hinit : inv init s)
    (hyield : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.yield next) v → inv next v)
    (hdone : ∀ x ∈ xs, ∀ acc next u v, inv acc u → f x acc u = .ok (.done next) v → doneInv next v)
    (hfinish : ∀ acc u, inv acc u → doneInv acc u)
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t := by
  rw [← Array.forIn_toList] at run
  exact List.forIn_EIO_ok_inv xs.toList init f inv doneInv hinit
    (fun x hx => hyield x (Array.mem_toList_iff.mp hx))
    (fun x hx => hdone x (Array.mem_toList_iff.mp hx))
    hfinish run

/-- Every element in `xs.mapM f = .ok ys` (over `Except`) comes from applying `f`
successfully to the corresponding element of `xs`. -/
public theorem Array.mapM_except_ok_mem {ε α β : Type} {f : α → Except ε β}
    {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) :
    xs.size = ys.size ∧
      ∀ i (hx : i < xs.size) (hy : i < ys.size), f xs[i] = .ok ys[i] := by
  have hlist : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM, ← bind_pure_comp]
    exact Except.bind_ok_iff.mpr ⟨ys, h, rfl⟩
  have go : ∀ (as : List α) (bs : List β), as.mapM f = .ok bs →
      as.length = bs.length ∧
        ∀ i (ha : i < as.length) (hb : i < bs.length), f as[i] = .ok bs[i] := by
    intro as
    induction as with
    | nil =>
      intro bs hmap
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hmap
      subst bs
      exact ⟨rfl, fun _ ha => absurd ha (by simp)⟩
    | cons a rest ih =>
      intro bs hmap
      simp only [List.mapM_cons, Except.bind_ok_iff] at hmap
      obtain ⟨b, hb, bs', hbs', heq⟩ := hmap
      simp only [pure, Except.pure, Except.ok.injEq] at heq
      subst bs
      obtain ⟨hlen, hi⟩ := ih bs' hbs'
      refine ⟨by simp [hlen], fun i ha hbp => ?_⟩
      cases i with
      | zero => exact hb
      | succ j => exact hi j (by simpa using ha) (by simpa using hbp)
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