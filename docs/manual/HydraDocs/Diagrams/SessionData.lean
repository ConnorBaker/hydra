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

private def phaseOf (states : Array Name) (messageCtor : Name) (index : Expr) : MetaM Name := do
  let index ← whnf index
  if let some head := index.getAppFn.constName? then
    if states.contains head then return head
  throwError "session diagram: {messageCtor} has an index that does not reduce to a phase constructor: {index}"

/-- Read the constructor-level graph from a phase type and a message family indexed
by its source and target phases. Payload arguments stay in their declaration types.
Reject a message constructor with an index that cannot be represented by a single node. -/
public def extract (phase message : Name) : MetaM (Array Name × Array Transition) := do
  let phaseInfo ← getConstInfoInduct phase
  let messageInfo ← getConstInfoInduct message
  unless phaseInfo.numIndices == 0 && messageInfo.numIndices == 2 do
    throwError "session diagram: expected an unindexed phase type and a message type with two indices"
  forallTelescopeReducing messageInfo.type fun binders _ => do
    for offset in [0, 1] do
      let indexType ← whnf (← inferType binders[messageInfo.numParams + offset]!)
      unless indexType.isAppOfArity phase phaseInfo.numParams do
        throwError "session diagram: {message} has an index of type {indexType}, expected {phase}"
  let states := phaseInfo.ctors.toArray
  let edges ← messageInfo.ctors.toArray.mapM fun ctor => do
    let info ← getConstInfoCtor ctor
    forallTelescopeReducing info.type fun _ result => do
      unless result.isAppOfArity message (messageInfo.numParams + 2) do
        throwError "session diagram: {ctor} does not return {message} applied to two phase indices"
      let args := result.getAppArgs
      let source ← phaseOf states ctor args[messageInfo.numParams]!
      let target ← phaseOf states ctor args[messageInfo.numParams + 1]!
      return { label := ctor, source, target }
  return (states, edges)

end HydraDocs.SessionDiagramData
