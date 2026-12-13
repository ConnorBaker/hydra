module

public import Init.System.ST
import all Init.System.ST

/-! State transitions of a single bind. In particular, these rules apply
to IO calls at their actual input, intermediate and output world tokens. -/

namespace Hydra.EST

variable {σ ε α β : Type} {s t : ST.Internal.Void σ} {x : EST ε σ α} {f : α → EST ε σ β}

/-- Evaluate the continuation only on success, threading the resulting state. -/
public theorem bind_apply (x : EST ε σ α) (f : α → EST ε σ β) (s : ST.Internal.Void σ) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  change EST.bind x f s = _
  unfold EST.bind
  cases x s <;> rfl

/-- Rewrite a call after the first action has returned a known value and state. -/
public theorem bind_of_ok {a : α} (f : α → EST ε σ β) (h : x s = .ok a t) :
    (x >>= f) s = f a t := by
  rw [bind_apply, h]

/-- A successful bind has two successive successful calls. -/
public theorem bind_ok {b : β} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  rw [bind_apply]
  cases x s <;> simp [and_assoc]

/-- An error can come from the first action or its continuation. -/
public theorem bind_error {e : ε} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  rw [bind_apply]
  cases x s <;> simp [and_assoc]

end Hydra.EST
