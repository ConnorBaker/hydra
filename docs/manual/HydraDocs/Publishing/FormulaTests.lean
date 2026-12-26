module

meta import HydraDocs.Publishing.FormulaTeX

open Lean Elab HydraDocs.Publishing

-- Elaborate the propositions before catching printer errors. Ill-typed tests must fail.
run_cmd Command.liftTermElabM do
  let check (stx : Term) (expected : Option String) := do
    let ty ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let actual ← try pure (some (← formulaTeX ty)) catch _ => pure none
    unless actual == expected do
      throwErrorAt stx "Expected {expected}, got {actual}"
  check (← `(∀ {p : Prop} {_h : p}, p)) (some "p \\implies p")
  check (← `(∀ p q r : Prop, (p ↔ q) → r)) (some "(p \\iff q) \\implies r")
  check (← `(∀ p q r : Prop, p ↔ (q → r))) (some "p \\iff (q \\implies r)")
  check (← `(∀ (P : Nat → Prop) (q : Prop), (∃ x, P x) ∧ q))
    (some "(\\exists x \\colon \\mathrm{Nat},\\; P(x)) \\land q")
  check (← `(∀ (A : List Nat) (y : Nat), ∃ x, y ∈ A ∧ x = y))
    (some "\\exists x \\colon \\mathrm{Nat},\\; y \\in A \\land x = y")
  check (← `(∀ p q : Prop, ¬ (p = q))) (some "\\neg (p = q)")
  check (← `(∀ x : Nat, x = x ∧ ∃ x : Nat, x = x)) none
  check (← `(∀ x : Fin 0, x = x → False)) (some "x = x \\implies \\mathrm{False}")
  check (← `(∀ (n : Nat) (x : Fin n), x = x)) (some "x = x")
  check (← `(∀ (x : {k : Nat // k = k}), x = x)) (some "x = x")
  check (← `(∀ (α : Type) [LE α] (a b : α), a ≤ b)) (some "a \\le b")
  check (← `(∀ F : {X : Type} → Prop, @F Nat ↔ @F Bool)) none
  check (← `(∀ a b : Nat, a ≤ b)) (some "a \\le b")
  check (← `(∀ a b : Nat, @LE.le Nat ⟨fun _ _ => True⟩ a b)) none
