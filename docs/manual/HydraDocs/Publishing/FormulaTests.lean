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
  check (← `(∀ x : Fin 0, x = x → False))
    (some "\\forall x \\in \\mathrm{Fin}(0),\\; x = x \\implies \\mathrm{False}")
  check (← `(∀ (n : Nat) (x : Fin n), x = x))
    (some "\\forall x \\in \\mathrm{Fin}(n),\\; x = x")
  check (← `(∀ (x : {k : Nat // k = k}), x = x))
    (some "\\forall x \\in \\{k \\colon \\mathrm{Nat} \\mid k = k\\},\\; x = x")
  check (← `(∀ (α : Type) [LE α] (a b : α), a ≤ b)) (some "a \\le b")
  check (← `(∀ [LE (Fin 2)] (a b : Fin 2), a ≤ b))
    (some "\\forall a \\in \\mathrm{Fin}(2),\\; \\forall b \\in \\mathrm{Fin}(2),\\; a \\le b")
  check (← `(∀ F : {X : Type} → Prop, @F Nat ↔ @F Bool)) none
  check (← `(∀ a b : Nat, a ≤ b)) (some "a \\le b")
  check (← `(∀ a b : Nat, @LE.le Nat ⟨fun _ _ => True⟩ a b)) none

-- Also test ClosureOperator / MonoidHom domain quantification in an isolated environment.
run_cmd Command.liftTermElabM do
  let checkDomain (constName : Name) (arity : Nat) (args : Array Expr) (expected : String) := do
    let ty := (List.range arity).foldr (fun _ acc => Expr.forallE `α (Expr.sort 1) acc .default) (Expr.sort 1)
    withoutModifyingEnv do
      Lean.addDecl (Declaration.axiomDecl {
        name := constName, levelParams := [], type := ty, isUnsafe := false
      })
      let dom := mkAppN (mkConst constName) args
      let stmt ← Meta.withLocalDeclD `f dom fun f => do
        Meta.mkForallFVars #[f] (← Meta.mkEq f f)
      let actual ← formulaTeX stmt
      unless actual == expected do
        throwError "Expected {expected}, got {actual}"
  let natTy := mkConst ``Nat
  checkDomain `ClosureOperator 1 #[natTy]
    "\\forall f \\in \\mathrm{ClosureOperator}(\\mathrm{Nat}),\\; f = f"
  checkDomain `MonoidHom 2 #[natTy, natTy]
    "\\forall f \\in \\mathrm{MonoidHom}(\\mathrm{Nat},\\allowbreak \\mathrm{Nat}),\\; f = f"
