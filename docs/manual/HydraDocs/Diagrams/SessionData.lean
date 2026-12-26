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

/-- Shared unary authority-call transition table (submit, cut, retry, reply). -/
public def authorityCallTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "answered"]
  edges := #[
    ("ready", "awaiting", "request"),
    ("awaiting", "uncertain", "transportCut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "answered", "response")
  ]
}

/-- Shared request–reply transition table (placement advice or single range read). -/
public def requestReplyTable : TransitionTable := {
  states := #["ready", "awaiting", "accepted", "failed"]
  edges := #[
    ("ready", "awaiting", "request"),
    ("awaiting", "accepted", "response"),
    ("awaiting", "failed", "failure")
  ]
}

/-- Jobset gateway command session table. -/
public def jobsetGatewayTable : TransitionTable := {
  states := #["ready", "awaiting", "done", "refused"]
  edges := #[
    ("ready", "awaiting", "submit"),
    ("awaiting", "done", "reply"),
    ("awaiting", "refused", "reject")
  ]
}

/-- Synchronous evaluator Start session table. -/
public def evaluationStartTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "admitted", "existing", "refused"]
  edges := #[
    ("ready", "awaiting", "request"),
    ("awaiting", "uncertain", "cut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "admitted", "admitted"),
    ("awaiting", "existing", "existing"),
    ("awaiting", "refused", "refused")
  ]
}

/-- Asynchronous correlated evaluator Start transport table. -/
public def asyncEvaluationStartTable : TransitionTable := {
  states := #["ready", "pending", "uncertain", "complete", "refused"]
  edges := #[
    ("ready", "pending", "submit"),
    ("pending", "uncertain", "cut"),
    ("uncertain", "pending", "retry"),
    ("pending", "complete", "confirm"),
    ("pending", "refused", "refuse"),
    ("ready", "ready", "discard"),
    ("pending", "pending", "discard"),
    ("uncertain", "uncertain", "discard"),
    ("complete", "complete", "discard"),
    ("refused", "refused", "discard")
  ]
}

/-- Evaluator prelaunch bind-and-seal caller session table. -/
public def evaluationPrelaunchTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "excluded", "occupied", "conflict"]
  edges := #[
    ("ready", "awaiting", "submit"),
    ("awaiting", "uncertain", "cut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "excluded", "created"),
    ("awaiting", "excluded", "replayed"),
    ("awaiting", "occupied", "occupied"),
    ("awaiting", "conflict", "conflict")
  ]
}

/-- Evaluator recovery session table. -/
public def evaluationRecoveryTable : TransitionTable := {
  states := #["ready", "planning", "awaiting", "uncertain", "recovered"]
  edges := #[
    ("ready", "planning", "plan"),
    ("planning", "awaiting", "submit"),
    ("awaiting", "uncertain", "cut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "recovered", "confirm")
  ]
}

/-- Evaluation shard session table. -/
public def evaluationShardTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "answered"]
  edges := #[
    ("ready", "awaiting", "submit"),
    ("awaiting", "uncertain", "cut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "answered", "reply")
  ]
}

/-- Remote report-page reader session table. -/
public def evaluationPagesTable : TransitionTable := {
  states := #["ready", "polling", "accepted", "sealed", "refused"]
  edges := #[
    ("ready", "polling", "poll"),
    ("polling", "accepted", "page"),
    ("accepted", "polling", "next"),
    ("polling", "sealed", "seal"),
    ("polling", "refused", "refuse")
  ]
}

/-- Report registration session table. -/
public def reportMaterializationTable : TransitionTable := {
  states := #["ready", "reading", "registering", "checkpointed", "stopped"]
  edges := #[
    ("ready", "reading", "poll"),
    ("reading", "registering", "admit"),
    ("registering", "checkpointed", "checkpoint"),
    ("checkpointed", "reading", "next"),
    ("reading", "stopped", "stop"),
    ("registering", "stopped", "stop")
  ]
}

/-- Ordered report-registration pass table. -/
public def reportMaterializationOrderedTable : TransitionTable := {
  states := #["idle", "scanning", "registered", "done"]
  edges := #[
    ("idle", "scanning", "begin"),
    ("scanning", "registered", "register"),
    ("registered", "scanning", "advance"),
    ("scanning", "done", "finish")
  ]
}

/-- Placement snapshot upload session table. -/
public def placementUploadTable : TransitionTable := {
  states := #["ready", "open", "reading", "finished", "released"]
  edges := #[
    ("ready", "open", "begin"),
    ("open", "open", "append"),
    ("open", "reading", "finish"),
    ("reading", "reading", "read"),
    ("reading", "finished", "complete"),
    ("open", "released", "release"),
    ("reading", "released", "release")
  ]
}

/-- Planner reservation and grant session table. -/
public def reservationGrantTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "refused", "answered"]
  edges := #[
    ("ready", "awaiting", "request"),
    ("awaiting", "uncertain", "transportCut"),
    ("uncertain", "awaiting", "retryUncertain"),
    ("awaiting", "refused", "refused"),
    ("refused", "awaiting", "retryReservation"),
    ("awaiting", "answered", "reply")
  ]
}

/-- Worker completion session table. -/
public def completionSessionTable : TransitionTable := {
  states := #["ready", "awaiting", "uncertain", "resolved"]
  edges := #[
    ("ready", "awaiting", "submit"),
    ("awaiting", "uncertain", "cut"),
    ("uncertain", "awaiting", "retry"),
    ("awaiting", "resolved", "reply")
  ]
}

/-- Dispatch reconciliation cycle table. -/
public def reconciliationTable : TransitionTable := {
  states := #["idle", "checking", "granting", "resolving", "done"]
  edges := #[
    ("idle", "checking", "scan"),
    ("checking", "granting", "propose"),
    ("granting", "resolving", "granted"),
    ("resolving", "done", "resolved"),
    ("checking", "done", "skip")
  ]
}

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
