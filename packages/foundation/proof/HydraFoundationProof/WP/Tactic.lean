module

public import HydraFoundationProof.WP.Core

/-! Pure `Except` inversion helpers, `OptionT (ReaderT _ IO)` guard lemmas,
and `forIn` invariant lemmas. Mathlib-free. -/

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

/-- A pure refusal cannot run its continuation. Recover the test
and the *same* accepted value, without requiring equality on errors. -/
public theorem Except.unless_throw_ok_iff {ε α : Type} {p : Prop} [Decidable p]
    {e : ε} {yes : Except ε α} {k : Unit → Except ε α} {a : α} :
    (if p then yes else throw e >>= k) = .ok a ↔ p ∧ yes = .ok a := by
  split
  · exact ⟨fun h => ⟨by assumption, h⟩, And.right⟩
  · rename_i denied; exact iff_of_false (by intro h; cases h) (fun h => denied h.1)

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

/-- `OptionT.lift` bypasses absence. A raised error still arrives in the
base monad's own postcondition, at the world in which the action failed. -/
public theorem Spec.lift_OptionT {m : Type → Type} {Pred EPosts : Type} [Monad m]
    [Assertion Pred] [Assertion EPosts] [WPMonad m Pred EPosts]
    {α : Type} (x : m α) (post : α → Pred) (eposts : (Unit → Pred) × EPosts) :
    Triple (OptionT.lift x) (wp x post eposts.2) post eposts :=
  Spec.monadLift_OptionT x post eposts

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
    {out : β} (run : forIn xs init f s = .ok out t) : doneInv out t := by
  have h := List.forIn_EIO_inv xs init f inv doneInv (fun _ _ => True) hinit hyield hdone
    (fun _ _ _ _ _ _ _ _ => trivial) hfinish
  rwa [run] at h

/-- Stateful loop-invariant induction for `Array.forIn` over `EIO` (success case). -/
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
    (fun x hx => hdone x (Array.mem_toList_iff.mp hx)) hfinish run

end Hydra.WP
