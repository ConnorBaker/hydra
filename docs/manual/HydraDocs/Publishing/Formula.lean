import HydraDocs.Publishing.FormulaTeX
import VersoBlueprint.Math

open Lean Verso Doc

namespace HydraDocs.Publishing

/-- Keep the full proposition, including hypotheses. For a definition, ask Lean
for its unfolding theorem but link to the original declaration. -/
private meta def statement (name : Name) : MetaM Expr := do
  let proof ← match ← getConstInfo name with
    | .thmInfo _ => pure name
    | .defnInfo _ => do
      let some eqn ← Meta.getUnfoldEqnFor? name (nonRec := true)
        | throwError "No unfolding theorem for {name}"
      pure eqn
    | _ => throwError "Expected a theorem or definition, got {name}"
  for axiomName in ← collectAxioms proof do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "{proof} depends on {axiomName}"
  return (← getConstInfo proof).type

-- Preserve the declaration alongside Blueprint’s normal KaTeX payload.
private def linkedFormula (name href : String) (math : Verso.Doc.Inline Verso.Genre.Manual) :
    Verso.Doc.Inline Verso.Genre.Manual :=
  match math with
  | .other node contents =>
    let data := node.data.setObjVal! "leanDeclaration" (.str name)
    .link #[.other {node with data} contents] href
  | other => other

private meta def expandFormula (mode : MathMode) : Verso.Doc.Elab.RoleExpanderOf Unit
  | (), inlines => do
    let #[arg] := inlines | throwError "Expected one declaration name in backticks"
    let some { content := code, .. } := Lean.Doc.CodeView.of arg
      | throwErrorAt arg "Expected a declaration name in backticks"
    let name := code.getVersoCode.toName
    let tex ← withRef arg do formulaTeX (← statement name)
    let env ← getEnv
    let some idx := env.getModuleIdxFor? name
      | throwErrorAt arg "Expected an imported declaration, got {name}"
    let some ranges ← findDeclarationRanges? name
      | throwErrorAt arg "No source range for {name}"
    let href := s!"-verso-data/source/{env.header.moduleNames[idx.toNat]!}.html#L{ranges.range.pos.line}"
    let math ← Informal.Math.mkBpMathInlineTermLinted code mode tex
    `(linkedFormula $(quote name.toString) $(quote href) $math)

@[role]
meta def formula := expandFormula .display

@[role]
meta def inlineFormula := expandFormula .inline

end HydraDocs.Publishing
