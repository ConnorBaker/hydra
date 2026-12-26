import HydraWorkerSession.Protocol.WorkerControl
import HydraDocs.Diagrams.ChoreographyData
import HydraDocs.Diagrams.SessionData
import VersoBlueprint.Commands.SerializedExtension
import VersoBlueprint.Lib.ExtensionDecode
import VersoBlueprint.Lib.HtmlId
import VersoManual

namespace HydraDocs.SessionDiagram

open Lean Verso Doc Elab Genre Manual

structure Edge where
  label : String
  source : Nat
  target : Nat
  deriving FromJson, ToJson

inductive Layout where
  | session
  | sequence
  deriving FromJson, ToJson

structure Diagram where
  layout : Layout
  caption : String
  states : Array String
  edges : Array Edge
  deriving FromJson, ToJson

private def label : Name → String
  | .str _ last => last
  | other => other.toString

private def renderText (diagram : Diagram) (edge : Edge) : String :=
  s!"{diagram.states[edge.source]!} to {diagram.states[edge.target]!} ({edge.label})"

private def svgText (x y : Nat) (content : String) : Html :=
  .element "text" #[
    ("x", toString x), ("y", toString y), ("text-anchor", "middle"),
    ("fill", "currentColor"), ("font-family", "monospace"), ("font-size", "15")
  ] (.text content)

private def renderSvg (width height : Nat) (arrow : String) (elements : Array Html) : Html :=
  let marker := Html.element "defs" #[] <| .element "marker" #[
    ("id", arrow), ("viewBox", "0 0 10 10"), ("refX", "9"), ("refY", "5"),
    ("markerWidth", "6"), ("markerHeight", "6"), ("orient", "auto")
  ] (.element "path" #[("d", "M 0 0 L 10 5 L 0 10 z"), ("fill", "currentColor")] .empty)
  .element "svg" #[
    ("xmlns", "http://www.w3.org/2000/svg"), ("aria-hidden", "true"),
    ("viewBox", s!"0 0 {width} {height}"),
    ("width", toString width), ("height", toString height),
    ("style", "display:block;max-width:none")
  ] (.seq (#[marker] ++ elements))

private def drawArrow (marker shape : String) : Html :=
  .element "path" #[
    ("d", shape), ("fill", "none"), ("stroke", "currentColor"), ("stroke-width", "1.5"),
    ("marker-end", s!"url(#{marker})")
  ] .empty

private def renderSession (diagram : Diagram) (arrow : String) : Html := Id.run do
  let widestState := diagram.states.foldl (fun width state => max width state.length) 0
  let widestEdge := diagram.edges.foldl (fun width edge => max width edge.label.length) 0
  let nodeWidth := max 100 (widestState * 9 + 28)
  let gap := max 84 (widestEdge * 9 + 24)
  let startX := fun row => 16 + row * (nodeWidth + gap)
  let centerX := fun row => startX row + nodeWidth / 2
  let adjacent := fun edge =>
    edge.source + 1 == edge.target &&
      (diagram.edges.filter fun other => other.source == edge.source && other.target == edge.target).size == 1
  let straight := diagram.edges.filter adjacent
  let routed := diagram.edges.filter (!adjacent ·)
  let width := startX (diagram.states.size - 1) + nodeWidth + 16
  let height := 88 + routed.size * 42
  let nodes := diagram.states.zipIdx.map fun (state, i) =>
    Html.seq #[
      .element "rect" #[
        ("x", toString (startX i)), ("y", "28"), ("width", toString nodeWidth),
        ("height", "42"), ("rx", "7"), ("fill", "none"), ("stroke", "currentColor")
      ] .empty,
      svgText (centerX i) 54 state
    ]
  let directEdges := straight.map fun edge =>
    let fromX := startX edge.source + nodeWidth
    let toX := startX edge.target
    Html.seq #[
      drawArrow arrow s!"M {fromX} 49 H {toX}",
      svgText ((fromX + toX) / 2) 39 edge.label
    ]
  let routedEdges := routed.zipIdx.map fun (edge, i) =>
    let sourceX := centerX edge.source + nodeWidth / 4
    let targetX := centerX edge.target - nodeWidth / 4
    let y := 95 + i * 42
    -- A longer route can cross a centred label at the middle node. In that
    -- case put the label in the adjacent gap, sized for the widest label.
    let middle := (edge.source + edge.target) / 2
    let crosses := edge.source != edge.target && (edge.source + edge.target) % 2 == 0 &&
      edge.label.length * 9 + 12 > nodeWidth / 2 &&
      (routed.drop (i + 1)).any (fun later => later.source == middle || later.target == middle)
    let labelX := if crosses then startX middle - gap / 2 else (sourceX + targetX) / 2
    Html.seq #[
      drawArrow arrow s!"M {sourceX} 70 V {y} H {targetX} V 70",
      svgText labelX (y + 18) edge.label
    ]
  return renderSvg width height arrow (nodes ++ directEdges ++ routedEdges)

private def renderSequence (diagram : Diagram) (arrow : String) : Html := Id.run do
  let longestRole := diagram.states.foldl (fun width role => max width role.length) 0
  let longestLabel := diagram.edges.foldl (fun width edge => max width edge.label.length) 0
  let interval := max 148 (max (longestRole * 9 + 40) (longestLabel * 9 + 36))
  let x := fun i => i * interval + interval / 2
  let width := max 1 diagram.states.size * interval
  let height := 79 + diagram.edges.size * 51
  let lifelines := diagram.states.zipIdx.map fun (role, i) =>
    Html.seq #[
      svgText (x i) 23 role,
      .element "path" #[
        ("d", s!"M {x i} 35 V {height - 10}"), ("fill", "none"),
        ("stroke", "currentColor"), ("stroke-dasharray", "3 5"), ("opacity", "0.45")
      ] .empty
    ]
  let messages := diagram.edges.zipIdx.map fun (message, i) =>
    let fromX := x message.source
    let toX := x message.target
    let y := i * 51 + 65
    let path := if fromX == toX then
      s!"M {fromX} {y} h 26 v 15 H {toX}"
    else
      s!"M {fromX} {y} H {toX}"
    Html.seq #[
      drawArrow arrow path,
      svgText ((fromX + toX) / 2) (y - 8) message.label
    ]
  return renderSvg width height arrow (lifelines ++ messages)

private def renderHtml (diagram : Diagram) (id : Multi.InternalId) : Html :=
  let arrow := Informal.HtmlId.prefixed "hydra-protocol-arrow" (toString id)
  let caption := Informal.HtmlId.prefixed "hydra-protocol-caption" (toString id)
  let (className, svg, detailTitle) := match diagram.layout with
    | .session => ("hydra-session-diagram", renderSession diagram arrow, "Transitions")
    | .sequence => ("hydra-sequence-diagram", renderSequence diagram arrow, "Messages in order")
  .element "figure" #[("class", className)] (.seq #[
    .element "div" #[
      ("style", "overflow-x:auto"), ("tabindex", "0"), ("role", "region"),
      ("aria-labelledby", caption)
    ] svg,
    .element "figcaption" #[("id", caption)] (.text diagram.caption),
    .element "details" #[] (.seq #[
      .element "summary" #[] (.text detailTitle),
      .element "ul" #[] (.seq (diagram.edges.map fun edge =>
        .element "li" #[] (.text (renderText diagram edge))))
    ])
  ])

inductive Payload where
  | diagram (value : Diagram)
  | invalid (message : String)
  deriving FromJson, ToJson

private def decode {m : Type → Type} [Monad m] [Verso.MonadBuildLog m]
    (value : Json) : m (Option Diagram) := do
  match ← Informal.ExtensionDecode.decode? (α := Payload) value id with
  | some (.diagram diagram) => pure (some diagram)
  | some (.invalid message) =>
    Verso.reportError message
    pure none
  | Option.none => pure none

block_extension Block.sessionDiagram (payload : Payload) where
  data := toJson payload
  traverse _ _ _ := pure none
  toHtml := some fun _ _ blockId data _ => do
    match ← decode data with
    | some diagram => pure (renderHtml diagram blockId)
    | Option.none => pure .empty
  toTeX := some fun _ _ _ data _ => do
    match ← decode data with
    | some diagram =>
      pure (.text (String.intercalate ". " (diagram.caption :: (diagram.edges.map (renderText diagram)).toList)))
    | Option.none => pure .empty

structure Config where
  phase : Name
  message : Name
  caption : String

instance : Verso.ArgParse.FromArgs Config DocElabM where
  fromArgs :=
    Config.mk <$> .positional' `phase <*> .positional' `message <*> .positional' `caption

/-- Draw phase transitions from message or move constructors, omitting any middle event index. -/
@[block_command]
meta def _root_.session_fsm : BlockCommandOf Config := fun cfg => do
  let (states, transitions) ← liftM (SessionDiagramData.extract cfg.phase cfg.message)
  let edges ← transitions.mapM fun transition => do
    let some source := states.idxOf? transition.source
      | throwError "session diagram: missing source phase {transition.source}"
    let some target := states.idxOf? transition.target
      | throwError "session diagram: missing target phase {transition.target}"
    pure ({ label := label transition.label, source, target } : Edge)
  Informal.Commands.serializedBlockTerm `HydraDocs.SessionDiagram.Block.sessionDiagram
    (Payload.diagram { layout := .session, caption := cfg.caption, states := states.map label, edges })

structure TableConfig where
  table : Name
  caption : String

instance : Verso.ArgParse.FromArgs TableConfig DocElabM where
  fromArgs := TableConfig.mk <$> .positional' `table <*> .positional' `caption

/-- Render a validated value-level `SessionDiagramData.TransitionTable` block. -/
def tableBlock (table : SessionDiagramData.TransitionTable)
    (caption : String) : Doc.Block Manual :=
  let payload := match SessionDiagramData.fromTable table with
    | .ok (states, rawEdges) =>
      let edges := rawEdges.map fun (label, source, target) => ({ label, source, target } : Edge)
      Payload.diagram { layout := .session, caption, states, edges }
    | .error cause => Payload.invalid cause
  .other { name := `HydraDocs.SessionDiagram.Block.sessionDiagram, data := toJson payload } #[]

/-- Draw phase transitions from a value-level `SessionDiagramData.TransitionTable`. -/
@[block_command]
meta def _root_.session_table : BlockCommandOf TableConfig := fun cfg => do
  ``(tableBlock $(mkIdent cfg.table) $(quote cfg.caption))

section WorkerControl

open Hydra.Protocol.WorkerControl (Step)
open Hydra.WorkerExecution

deriving instance ToExpr for Phase

private def workerPhases : List Phase := [.held, .pending, .active, .stopping, .quiescent, .settled]

private structure WorkerTransition where
  source : Phase
  command : Hydra.Protocol.WorkerControl.Command
  target : Phase
  needsConfirmation : Bool
  step : Step (needsConfirmation = true) source command target

private def WorkerTransition.ofStep (needsConfirmation : Bool) {source command target}
    (step : Step (needsConfirmation = true) source command target) : WorkerTransition :=
  ⟨source, command, target, needsConfirmation, step⟩

private def workerTransitions : List WorkerTransition :=
  [.ofStep false .bound] ++
    workerPhases.flatMap (fun phase => [
      .ofStep false (.started phase), .ofStep false (.revoked phase),
      .ofStep true (.confirmed phase rfl)
    ]) ++ [.ofStep true (.pendingConfirmed rfl), .ofStep false (.released .quiescent rfl)]

/-- Changes to the typed session must still cover every phase-changing step. -/
private theorem workerTransitions_cover {confirmed source command target}
    (step : Step confirmed source command target) (changed : source ≠ target) :
    workerTransitions.any (fun row =>
      row.source == source && row.command == command && row.target == target) = true := by
  cases step with
  | bound | pendingConfirmed => decide
  | started | revoked | confirmed => cases source <;> decide
  | observed | waiting | retained | rebound | preflightRefused | revokeDeferred
  | pendingRevokeDeferred => exact (changed rfl).elim
  | completed => exact (changed (Phase.completion_keeps_phase source _).symm).elim
  | released => subst source; decide

private def workerCommandLabel : Hydra.Protocol.WorkerControl.Command → String
  | .bind => "bind"
  | .start => "start"
  | .observe => "observe"
  | .revoke => "revoke"
  | .confirmQuiescence => "confirm quiescence"
  | .complete _ => "complete"
  | .settle => "settle"

private def workerControlDiagram (caption : String) : Except String Diagram := do
  let phases := workerPhases.toArray
  let edges ← (workerTransitions.filter fun step => step.source != step.target).toArray.mapM fun step => do
    let some source := phases.idxOf? step.source
      | throw "worker control diagram: missing source phase"
    let some target := phases.idxOf? step.target
      | throw "worker control diagram: missing target phase"
    let command := workerCommandLabel step.command
    let label := if step.needsConfirmation then command ++ " [verified]" else command
    pure ({ label, source, target } : Edge)
  let states := phases.map fun phase => label (toExpr phase).getAppFn.constName!
  return { layout := .session, caption, states, edges }

structure WorkerControlConfig where
  caption : String

instance : Verso.ArgParse.FromArgs WorkerControlConfig DocElabM where
  fromArgs := WorkerControlConfig.mk <$> .positional' `caption

/-- Draw the phase-changing worker commands from witnesses of their typed steps. -/
@[block_command]
meta def _root_.worker_control_fsm : BlockCommandOf WorkerControlConfig := fun cfg => do
  let diagram ← match workerControlDiagram cfg.caption with
    | .ok diagram => pure diagram
    | .error cause => throwError cause
  Informal.Commands.serializedBlockTerm `HydraDocs.SessionDiagram.Block.sessionDiagram
    (.diagram diagram : Payload)

end WorkerControl

structure SequenceConfig where
  messages : Name
  caption : String

instance : Verso.ArgParse.FromArgs SequenceConfig DocElabM where
  fromArgs := SequenceConfig.mk <$> .positional' `messages <*> .positional' `caption

private def sequenceData (messages : List ChoreographyDiagramData.Arrow)
    (caption : String) : Except String Diagram := do
  let roles := messages.foldl (fun roles (sender, receiver, _) =>
    let roles := if roles.contains sender then roles else roles.push sender
    if roles.contains receiver then roles else roles.push receiver) #[]
  let edges ← messages.toArray.mapM fun (sender, receiver, label) => do
    let some source := roles.idxOf? sender | throw s!"choreography diagram: unknown sender {sender}"
    let some target := roles.idxOf? receiver | throw s!"choreography diagram: unknown receiver {receiver}"
    pure ({ label, source, target } : Edge)
  return { layout := .sequence, caption, states := roles, edges }

def sequenceBlock (messages : Except String (List ChoreographyDiagramData.Arrow))
    (caption : String) : Doc.Block Manual :=
  let payload := match messages >>= (sequenceData · caption) with
    | .ok diagram => Payload.diagram diagram
    | .error cause => Payload.invalid cause
  .other { name := `HydraDocs.SessionDiagram.Block.sessionDiagram, data := toJson payload } #[]

/-- Draw the ordered messages extracted from a checked choreography definition. -/
@[block_command]
meta def _root_.choreography_sequence : BlockCommandOf SequenceConfig := fun cfg => do
  ``(sequenceBlock $(mkIdent cfg.messages) $(quote cfg.caption))

/-- Draw the ordered caller observations extracted from an indexed session trace. -/
@[block_command]
meta def _root_.session_sequence : BlockCommandOf SequenceConfig :=
  choreography_sequence

end HydraDocs.SessionDiagram
