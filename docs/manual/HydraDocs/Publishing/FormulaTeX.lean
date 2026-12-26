module

public import Lean

public section

namespace HydraDocs.Publishing

open Lean Meta

private def identifier (n : Name) : MetaM String := do
  let .str _ s := n.eraseMacroScopes | throwError "Expected a named formula variable"
  unless s.toList.head?.any Char.isAlpha && s.toList.all Char.isAlphanum do
    throwError "Unsupported formula identifier {n}"
  return if s.length = 1 then s else "\\mathrm{" ++ s ++ "}"

private def typeFamily (ty : Expr) : Bool :=
  ty.getForallBody.isSort && !ty.getForallBody.isProp

private def arguments (fn : Expr) (args : Array Expr) : MetaM (List Expr) := do
  let info ← getFunInfoNArgs fn args.size
  unless info.paramInfo.size == args.size do
    throwError "Cannot determine arguments for {fn}"
  let mut shown := #[]
  for a in args, p in info.paramInfo do
    if p.binderInfo.isExplicit then
      shown := shown.push a
    else if fn.isFVar then throwError "Implicit argument to formula variable {fn}"
    else if p.binderInfo.isInstImplicit then
      unless ← isDefEq a (← synthInstance (← inferType a)) do
        throwError "Nonstandard instance in formula for {fn}"
    else unless typeFamily (← inferType a) do
      throwError "Hidden data argument {a} in formula for {fn}"
  return shown.toList

private def binary? : Name → Option (Nat × String)
  | `Iff => some (1, "\\iff")
  | `Or => some (3, "\\lor")
  | `And => some (4, "\\land")
  | `Eq => some (6, "=")
  | `Ne => some (6, "\\ne")
  | `HasSubset.Subset => some (6, "\\subseteq")
  | `List.IsPrefix => some (6, "\\preceq")
  | `Union.union => some (7, "\\cup")
  | `Inter.inter => some (7, "\\cap")
  | `SDiff.sdiff => some (7, "\\setminus")
  | `HAppend.hAppend => some (7, "\\mathbin{+\\!+}")
  | `HAdd.hAdd => some (7, "+")
  | `Prod => some (7, "\\times")
  | _ => none

private def group (cond : Bool) (body : String) :=
  if cond then "(" ++ body ++ ")" else body

private def checkFresh (n : Name) : MetaM Unit := do
  for decl in ← getLCtx do
    if decl.userName.eraseMacroScopes == n.eraseMacroScopes then
      throwError "Shadowed formula variable {n}"

private def symbol (fn : Expr) : MetaM String := do
  if fn.isFVar then return ← identifier (← fn.fvarId!.getUserName)
  let .const n _ := fn | throwError "Unsupported formula head {fn}"
  if n == `Sum.getLeft? then return "\\mathrm{getLeft?}"
  if n == `Except.error then return "\\mathrm{Except.error}"
  if n == `Subtype.val then return "\\mathrm{val}"
  if n == `Std.ExtTreeMap then return "\\mathrm{ExtTreeMap}"
  if n == `Std.ExtTreeSet then return "\\mathrm{ExtTreeSet}"
  if n == `DFunLike.coe then return ""
  if n == `ClosureOperator then return "\\mathrm{ClosureOperator}"
  if n == `OrderHom then return "\\mathrm{OrderHom}"
  if n == `MonoidHom then return "\\mathrm{MonoidHom}"
  if n == `GaloisConnection then return "\\mathrm{GaloisConnection}"
  if n == `WithTop then return "\\mathrm{WithTop}"
  if n == `WithBot then return "\\mathrm{WithBot}"
  if n == `Fin then return "\\mathrm{Fin}"
  if n == `Subtype then return "\\mathrm{Subtype}"
  if n == `SetRel.image then return "\\mathrm{image}"
  if n == `SetRel.core then return "\\mathrm{core}"
  if n == `Function.FactorsThrough then return "\\mathrm{FactorsThrough}"
  unless [`SetRel.comp, `Hydra.Joint.run, `Hydra.Joint.Frame, `Hydra.Demand, `Hydra.Demand.bind, `Hydra.Demand.residual,
      `Hydra.Evaluation.Discovery.lookup, `Hydra.Evaluation.Discovery.report, `Hydra.Evaluation.Discovery.coverage,
      `Hydra.Evaluation.Outcome.present, `Hydra.Evaluation.Outcome.error, `Hydra.Evaluation.Outcome.unknown,
      `Hydra.Evaluation.Outcome.absent, `Hydra.Publication.published, `Hydra.Capacity.withinCapacity,
      `Hydra.JobsetObservation.Verdict.succeeded, `Hydra.Demand.ofSupports, `Hydra.JobsetObservation.allRequired,
      `Hydra.JobsetObservation.Premise.accounted, `Hydra.JobsetObservation.Premise.satisfied,
      `Hydra.EvaluationCost.cpuTotal, `Hydra.StandingDemand.outstanding, `Hydra.StandingDemand.discharged,
      `Hydra.Semantics.TwoStageLedger.Journal.pending, `Hydra.Semantics.TwoStageLedger.Journal.occurred, `Hydra.Semantics.TwoStageLedger.Journal.acknowledged,
      `Hydra.BackendSubstitution.RefinesBy, `Hydra.BackendSubstitution.contract,
      `Hydra.BackendSubstitution.observations, `Hydra.Service.denotation, `Hydra.Service.Refines,
      `Hydra.Service.prefixes, `Set, `List, `Nat, `Finset, `List.filterMap, `List.length, `Sum, `Option, `Set.range,
      `Set.image, `Stream'.Seq, `Stream'.Seq.take, `Option.some, `Option.none,
      `Except.ok, `True, `False].contains n do
    throwError "Unsupported formula symbol {n}"
  checkFresh (.mkSimple n.getString!)
  return ← identifier n

private def bounded? (op : String) (body x : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (guard, rhs) := (match op, body.consumeMData with
    | "\\forall", .forallE _ p b _ => if b.hasLooseBVars then none else some (p, b)
    | "\\exists", b => if b.isAppOfArity `And 2 then some (b.appFn!.appArg!, b.appArg!) else none
    | _, _ => none) | return none
  let mem := guard.consumeMData
  unless mem.isAppOf `Membership.mem do return none
  let [s, y] ← arguments mem.getAppFn mem.getAppArgs | return none
  unless x == y && !s.containsFVar x.fvarId! do return none
  return some (s, rhs)

private partial def render (expr : Expr) (outer : Nat := 0) : MetaM String := do
  let e := expr.consumeMData
  let infixTeX (p : Nat) (op : String) (a b : Expr) := do
    return group (outer > p) ((← render a (p + 1)) ++ " " ++ op ++ " " ++ (← render b (p + 1)))
  let binder (n : Name) (ty body : Expr) (op : String) := do
    checkFresh n
    withLocalDeclD n ty fun x => do
      let var ← identifier n
      let value := body.instantiate1 x
      if let some (s, rest) ← bounded? op value x then
        let bound := var ++ " \\in " ++ (← render s 7)
        return group (outer > 0) (op ++ " " ++ bound ++ ",\\; " ++ (← render rest))
      let rhs ← render value
      if op == "set" then return "\\{" ++ var ++ " \\mid " ++ rhs ++ "\\}"
      return group (outer > 0) (op ++ " " ++ var ++ " \\colon " ++ (← render ty) ++ ",\\; " ++ rhs)
  if let .forallE n ty body _ := e then
    if ← isProp ty then
      if body.hasLooseBVars then throwError "Dependent proof in formula {e}"
      return ← infixTeX 1 "\\implies" ty body
    if e.isArrow && !(← isProp e) then return ← infixTeX 1 "\\to" ty body
    return ← binder n ty body "\\forall"
  if e.isProp then return "\\mathrm{Prop}"
  let fn := e.getAppFn
  let n := fn.constName?.getD .anonymous
  let args ← arguments fn e.getAppArgs
  match n, args with
  | `Membership.mem, [s, x] => infixTeX 6 "\\in" x s
  | `OfNat.ofNat, [lit] =>
    if let some k := lit.rawNatLit? then return toString k
    throwError "Unsupported numeric literal {e}"
  | `Max.max, [a,b] | `Min.min, [a,b] =>
    unless [`Set, `Finset].contains ((← inferType a).getAppFn.constName?.getD .anonymous) do
      throwError "Expected a set operation in {e}"
    infixTeX 7 (if n == `Max.max then "\\cup" else "\\cap") a b
  | `LE.le, [a,b] =>
    let set := [`Set, `Finset].contains ((← inferType a).getAppFn.constName?.getD .anonymous)
    infixTeX 6 (if set then "\\subseteq" else "\\le") a b
  | `Not, [a] => return group (outer > 5) ("\\neg " ++ (← render a 7))
  | `Prod.mk, [a,b] => return "(" ++ (← render a) ++ ", " ++ (← render b) ++ ")"
  | `Exists, [.lam x ty body _] => binder x ty body "\\exists"
  | `Set.ofPred, [.lam x ty body _] => binder x ty body "set"
  | `Subtype, [.lam x ty body _] =>
    checkFresh x
    withLocalDeclD x ty fun h => do
      let var ← identifier x
      return "\\{" ++ var ++ " \\colon " ++ (← render ty) ++ " \\mid " ++ (← render (body.instantiate1 h)) ++ "\\}"
  | `DFunLike.coe, f :: xs =>
    let fTeX ← render f 9
    if xs.isEmpty then return fTeX
    return fTeX ++ "(" ++ String.intercalate ",\\allowbreak " (← xs.mapM fun a => render a) ++ ")"
  | `WithTop, [a] => return (← render a 9) ++ "^\\top"
  | `WithBot, [a] => return (← render a 9) ++ "_\\bot"
  | `Finset.sum, [s, .lam x ty body _] =>
    checkFresh x
    withLocalDeclD x ty fun h => do
      let index := (← identifier x) ++ " \\in " ++ (← render s)
      return group (outer > 8) ("\\sum_{" ++ index ++ "} " ++ (← render (body.instantiate1 h) 8))
  | _, _ =>
    if let some (p, op) := binary? n then
      let [a,b] := args | throwError "Expected two arguments for {n}"
      return ← infixTeX p op a b
    let head ← symbol fn
    if args.isEmpty then return head
    return head ++ "(" ++ String.intercalate ",\\allowbreak " (← args.mapM fun a => render a) ++ ")"

private def allowedClasses : List Name :=
  [`DecidableEq, `AddCommMonoid, `CommMonoid, `Monoid, `Group, `AddCommGroup,
   `Semiring, `CommSemiring, `Ring, `CommRing, `LE, `LT, `Preorder, `PartialOrder,
   `LinearOrder, `SemilatticeSup, `SemilatticeInf, `Lattice, `CompleteLattice,
   `OrderTop, `OrderBot, `Ord, `BEq, `LawfulBEq, `Hashable, `LawfulHashable,
   `TransCmp, `LawfulEqCmp, `MonoidHomClass, `OrderHomClass, `FunLike, `DFunLike]

private def restrictedType? (ty : Expr) : Bool :=
  ty.isAppOf `Subtype || ty.isAppOf `Fin ||
  ty.isAppOf `ClosureOperator || ty.isAppOf `GaloisConnection ||
  ty.isAppOf `MonoidHom || ty.isAppOf `OrderHom

/-- Render the proposition of a checked declaration, treating leading data and
type parameters as fixed in context. Every proof premise stays visible, and
restricted or dependent non-typeclass binders retain explicit domain hypotheses. -/
partial def formulaTeX (type : Expr) : MetaM String := do
  unless ← isProp type do throwError "Expected a proposition for a formula"
  let rec statement (e : Expr) : MetaM String := do
    let .forallE n ty body bi := e.consumeMData | return ← render e
    if ← isProp ty then return ← render e
    if bi.isInstImplicit then
      let head := ty.getAppFn.constName?.getD .anonymous
      unless (← Lean.Meta.isClass? ty).isSome && allowedClasses.contains head do
        throwError "Unsupported formula instance {ty}"
    let hasDepNonType := (← getLCtx).any fun d => ty.containsFVar d.fvarId && !typeFamily d.type
    if !bi.isInstImplicit && (restrictedType? ty || hasDepNonType) then
      checkFresh n
      let var ← identifier n
      let dom ← render ty 7
      let rest ← withLocalDecl n bi ty fun x => statement (body.instantiate1 x)
      return "\\forall " ++ var ++ " \\in " ++ dom ++ ",\\; " ++ rest
    unless body.hasLooseBVar 0 do throwError "Unused formula parameter {n}"
    if !bi.isInstImplicit then checkFresh n
    withLocalDecl n bi ty fun x => statement (body.instantiate1 x)
  statement type

end HydraDocs.Publishing
