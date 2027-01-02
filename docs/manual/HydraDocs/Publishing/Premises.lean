import VersoBlueprint.Environment
import Lean.Meta.Tactic.Grind
import Lean.Meta.Check
import Lean.Elab.Command

namespace HydraDocs.Publishing
open Lean Meta

private def parameters : MetaM Grind.Params :=
  Grind.mkOnlyParams {branches := 0, ematch := 0, lookahead := false, ring := false}

-- Ask whether the outer binders alone imply False. Do not unfold the
-- conclusion into extra hypotheses. A stated refutation ending in False
-- is meant to exhibit an impossible combination and is not a positive claim.
private def refuted (params : Grind.Params) (type : Expr) : MetaM Bool :=
  forallTelescope type fun xs conclusion => do
    if xs.isEmpty || conclusion.isFalse then return false
    let goal ← mkFreshExprMVar (mkConst ``False)
    if (← Grind.main goal.mvarId! params).hasFailed then return false
    let proof ← mkLambdaFVars xs (← instantiateMVars goal)
    if proof.hasMVar || proof.hasSorry then throwError "Incomplete contradiction proof"
    checkWithKernel proof
    return true

/-- Screen each theorem attached to a Blueprint claim once. Failure of this
bounded search is *not* a witness. Integration tests must still exercise the
joint premises through the intended successful branch. -/
def checkPremises : MetaM Unit := do
  let citations := (Informal.Environment.informalExt.getState (← getEnv)).leanNameLabels
  let params ← parameters
  let mut checked := 0
  for (name, labels) in citations do
    let decl ← getConstInfo name
    if decl.isTheorem then
      if ← withNewMCtxDepth (refuted params decl.type) then
        throwError "Contradictory premises of {name}, cited by {labels}"
      checked := checked + 1
  if checked == 0 then throwError "No Blueprint theorems to check"

-- Reject a positive claim with contradictory projections. Keep a valid
-- instance and an explicit refutation of incompatible premises.
run_cmd Elab.Command.liftTermElabM do
  let params ← parameters
  let check (stx : Term) (expected : Bool) := do
    let type ← Elab.Term.elabType stx
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    unless (← refuted params (← instantiateMVars type)) == expected do
      throwErrorAt stx "Unexpected premise check"
  check (← `(∀ e : Option Nat, e = some 1 → e = some 1)) false
  check (← `(∀ r : Nat × Option Nat, r.2 = none → r.2 = some 1 → True)) true
  check (← `(∀ e : Option Nat, e = none → e = some 1 → False)) false

end HydraDocs.Publishing
