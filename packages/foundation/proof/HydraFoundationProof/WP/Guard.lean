module

public import HydraFoundationProof.WP

/-! Inversion of early refusal in a `do` block. Success both discharges
the test and recovers the rest of the action at the original IO cut. -/
namespace Hydra.WP

/-- Push a continuation through a branch before inspecting its result. -/
public theorem ite_bind {m : Type u → Type v} [Bind m] {α β : Type u}
    (p : Prop) [Decidable p] (a b : m α) (f : α → m β) :
    ((if p then a else b) >>= f) = if p then a >>= f else b >>= f :=
  apply_ite (· >>= f) p a b

/-- Branches share a starting world. A rejected branch cannot contribute
an intermediate state to the other side. -/
public theorem EIO.ite_ok_iff {ε α : Type} {p : Prop} [Decidable p] {x y : EIO ε α} {a s t} :
    (if p then x else y) s = .ok a t ↔ (p ∧ x s = .ok a t) ∨ (¬p ∧ y s = .ok a t) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, not_true, not_false_eq_true, true_and, false_and, or_false, false_or]

public theorem EIO.if_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε} {f : Unit → EIO ε α}
    {a s t} (ok : (if p then (throw e >>= f) else f ()) s = .ok a t) : ¬p ∧ f () s = .ok a t := by
  simpa only [EIO.ite_ok_iff, EIO.bind_throw_eq, reduceCtorEq, and_false, false_or] using ok

public theorem EIO.unless_throw_ok {ε α : Type} {p : Prop} [Decidable p] {e : ε} {f : Unit → EIO ε α}
    {a s t} (ok : (if p then f () else (throw e >>= f)) s = .ok a t) : p ∧ f () s = .ok a t := by
  simpa only [EIO.ite_ok_iff, EIO.bind_throw_eq, reduceCtorEq, and_false, or_false] using ok

end Hydra.WP
