module

public import Lean.Meta

namespace HydraDocs.SessionDiagramData

open Lean Meta

/-- A message constructor and the phase constructors at its source and target indices. -/
public structure Transition where
  /-- The message constructor. -/
  label : Name
  /-- The constructor at the source phase index. -/
  source : Name
  /-- The constructor at the target phase index. -/
  target : Name
  deriving Repr, DecidableEq

/-- Value-level finite transition table for parametric session diagrams,
avoiding the need for bespoke GADT `Phase`/`Message` inductives per RPC. -/
public structure TransitionTable where
  states : Array String
  edges : Array (String × String × String)
  deriving Repr, DecidableEq

/-- Validate a value-level finite transition table before rendering. -/
public def fromTable (table : TransitionTable) : Except String (Array String × Array (String × Nat × Nat)) := do
  if table.states.isEmpty then throw "session diagram: empty state table"
  let mut seen : Array String := #[]
  for st in table.states do
    if st.isEmpty then throw "session diagram: empty state name"
    if seen.contains st then throw s!"session diagram: duplicate state '{st}'"
    seen := seen.push st
  let edges ← table.edges.mapM fun (src, dst, label) => do
    if label.isEmpty then throw "session diagram: empty edge label"
    let some s := table.states.idxOf? src
      | throw s!"session diagram: unknown source state '{src}'"
    let some t := table.states.idxOf? dst
      | throw s!"session diagram: unknown target state '{dst}'"
    pure (label, s, t)
  pure (table.states, edges)

private def phaseOf (states : Array Name) (messageCtor : Name) (index : Expr) : MetaM Name := do
  let index ← whnf index
  if let some head := index.getAppFn.constName? then
    if states.contains head then return head
  throwError "session diagram: {messageCtor} has an index that does not reduce to a phase constructor: {index}"

/-- Read the constructor-level graph from a phase type and a message family indexed
by source and target, optionally with a middle event index. Use the constructor
name to distinguish moves even when they have the same event. The graph omits
events, payloads and proof arguments. A repeated phase variable gives a loop
on each phase constructor before checking guards. Other endpoints must reduce
to phase constructors. -/
public def extract (phase message : Name) : MetaM (Array Name × Array Transition) := do
  let phaseInfo ← getConstInfoInduct phase
  let messageInfo ← getConstInfoInduct message
  unless phaseInfo.numIndices == 0 && (messageInfo.numIndices == 2 || messageInfo.numIndices == 3) do
    throwError "session diagram: expected an unindexed phase and a message indexed by source, optional event and target"
  let arity := messageInfo.numParams + messageInfo.numIndices
  let sourceIndex := messageInfo.numParams
  let targetIndex := arity - 1
  forallTelescopeReducing messageInfo.type fun binders _ => do
    for index in [sourceIndex, targetIndex] do
      let indexType ← whnf (← inferType binders[index]!)
      unless indexType.isAppOfArity phase phaseInfo.numParams do
        throwError "session diagram: {message} has an index of type {indexType}, expected {phase}"
  let states := phaseInfo.ctors.toArray
  let edges ← messageInfo.ctors.toArray.flatMapM fun ctor => do
    let info ← getConstInfoCtor ctor
    forallTelescopeReducing info.type fun _ result => do
      unless result.isAppOfArity message arity do
        throwError "session diagram: {ctor} does not return a fully applied {message}"
      let args := result.getAppArgs
      let source := args[sourceIndex]!
      let target := args[targetIndex]!
      if source.isFVar && source == target then
        return states.map fun phase => { label := ctor, source := phase, target := phase }
      let source ← phaseOf states ctor source
      let target ← phaseOf states ctor target
      return #[{ label := ctor, source, target }]
  return (states, edges)

end HydraDocs.SessionDiagramData
