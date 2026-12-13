import VersoBlueprint.RenderingResolution
import VersoBlueprint.LabelNameParsing
import VersoBlueprint.Lib.ExtensionDecode
import VersoBlueprint.Lib.HtmlId
import VersoManual

namespace HydraDocs.Flow

open Lean Verso Doc Elab Genre Manual

inductive Side where
  | top | bottom | left | right
  deriving ToJson, FromJson, Inhabited

/-- Node center and width in diagram units. Every box is 40 units high. -/
structure Box where
  title : String
  label : String
  x : Nat
  y : Nat
  width : Nat
  deriving ToJson, FromJson, Inhabited

/-- Label center, endpoint sides and intermediate bends. Signed offsets
move a port right on a horizontal side or down on a vertical side. -/
structure Route where
  title : String
  x : Nat
  y : Nat
  start : Side
  finish : Side
  via : List (Nat × Nat) := []
  startOffset : Int := 0
  finishOffset : Int := 0
  deriving ToJson, FromJson, Inhabited

structure Graph where
  width : Nat
  height : Nat
  nodes : Array Box
  edges : Array (Nat × Nat × Route)
  deriving ToJson, FromJson

def graph {Node Edge : Type} [DecidableEq Node] (width height : Nat)
    (nodes : List Node) (edges : List Edge) (node : Node → Box) (edge : Edge → Node × Node × Route) :
    Graph :=
  ⟨width, height, (nodes.map node).toArray, edges.toArray.map fun e =>
    let (s, t, route) := edge e
    (nodes.idxOf s, nodes.idxOf t, route)⟩

private def port (b : Box) (side : Side) (offset : Int) : Int × Int :=
  let x : Int := b.x
  let y : Int := b.y
  match side with
  | .top => (x + offset, y - 20)
  | .bottom => (x + offset, y + 20)
  | .left => (x - b.width / 2, y + offset)
  | .right => (x + (b.width + 1) / 2, y + offset)

private def validOffset (box : Box) (side : Side) (d : Int) : Bool :=
  match side with
  | .left | .right => d.natAbs < 20
  | .top | .bottom => 2 * d.natAbs < box.width

-- Keep the first and last segments perpendicular to their sides. In
-- particular, swapping endpoints must not leave the old arrowhead in place.
private def faces (side : Side) (atPort next : Int × Int) : Bool :=
  match side with
  | .left => next.2 == atPort.2 && next.1 < atPort.1
  | .right => next.2 == atPort.2 && next.1 > atPort.1
  | .top => next.1 == atPort.1 && next.2 < atPort.2
  | .bottom => next.1 == atPort.1 && next.2 > atPort.2

private def bends (route : Route) : List (Int × Int) :=
  route.via.map fun (x, y) => (Int.ofNat x, Int.ofNat y)

def Graph.validate (g : Graph) : Except String Unit := do
  if g.edges.isEmpty then throw "Empty flow diagram"
  for (b, idx) in g.nodes.zipIdx do
    unless g.edges.any (fun (i, j, _) => i == idx || j == idx) do
      throw s!"Isolated flow node '{b.title}'"
    if b.title.trimAscii.isEmpty || b.label.trimAscii.isEmpty ||
        b.x < b.width / 2 || b.x + (b.width + 1) / 2 > g.width ||
        b.y < 20 || b.y + 20 > g.height || b.width == 0 then
      throw s!"Invalid flow node '{b.title}'"
    if (g.nodes.filter (·.title == b.title)).size != 1 then
      throw s!"Duplicate flow node '{b.title}'"
  for (i, j, route) in g.edges do
    if i >= g.nodes.size || j >= g.nodes.size || route.title.trimAscii.isEmpty then
      throw s!"Invalid flow edge '{route.title}'"
    unless validOffset g.nodes[i]! route.start route.startOffset &&
        validOffset g.nodes[j]! route.finish route.finishOffset do
      throw s!"Invalid port for '{route.title}'"
    let a := port g.nodes[i]! route.start route.startOffset
    let b := port g.nodes[j]! route.finish route.finishOffset
    unless faces route.start a ((bends route).headD b) &&
        faces route.finish b ((bends route).getLast?.getD a) do
      throw s!"Misdirected flow edge '{route.title}'"
    if (g.edges.filter fun (a, b, r) => i == a && j == b && route.title == r.title).size != 1 then
      throw s!"Duplicate flow edge '{route.title}'"
    for (x, y) in (route.x, route.y) :: route.via do
      if x > g.width || y > g.height then throw s!"Out of bounds: {route.title}"

private def textAt (x y : Nat) (title : String) : Html :=
  .element "text" #[("x", toString x), ("y", toString y), ("text-anchor", "middle"),
    ("dominant-baseline", "central")] (.text title)

private def coordinates (ps : List (Int × Int)) : String :=
  String.intercalate " " (ps.map fun (x, y) => s!"{x},{y}")

private def arrow (g : Graph) (i j : Nat) (r : Route) : Html :=
  let source := port g.nodes[i]! r.start r.startOffset
  let tip := port g.nodes[j]! r.finish r.finishOffset
  let (dx, dy) : Int × Int := match r.finish with
    | .top => (0, -1) | .bottom => (0, 1) | .left => (-1, 0) | .right => (1, 0)
  let wing := fun n => (tip.1 + 9 * dx + n * dy, tip.2 + 9 * dy - n * dx)
  .element "g" #[("class", "flow-edge"), ("data-source", toString i),
    ("data-target", toString j), ("aria-hidden", "true")] (.seq #[
    .element "polyline" #[("points", coordinates (source :: bends r ++ [tip])),
      ("stroke", "currentColor"), ("fill", "none")] .empty,
    .element "polygon" #[("points", coordinates [tip, wing 4, wing (-4)]),
      ("fill", "currentColor")] .empty,
    textAt r.x r.y r.title
  ])

def Graph.html (g : Graph) (caption id : String)
    (href : String → Except String String) (name : String := "") : Except String Html := do
  if caption.trimAscii.isEmpty then throw "Expected a flow diagram caption"
  g.validate
  let links ← g.nodes.mapM fun node => href node.label
  let nodes := g.nodes.zipIdx.map fun (b, i) =>
    Html.element "a" #[("data-node", toString i), ("href", links[i]!)] (.seq #[
      .element "rect" #[("x", toString (b.x - b.width / 2)), ("y", toString (b.y - 20)),
        ("width", toString b.width), ("height", "40"), ("rx", "6")] .empty,
      textAt b.x b.y b.title
    ])
  let svg := Html.element "svg" #[("xmlns", "http://www.w3.org/2000/svg"),
    ("viewBox", s!"0 0 {g.width} {g.height}"), ("width", toString g.width),
    ("height", toString g.height), ("aria-labelledby", id)]
    (.seq ((g.edges.map fun (i, j, route) => arrow g i j route) ++ nodes))
  let link := fun i => Html.element "a" #[("href", links[i]!)] (.text g.nodes[i]!.title)
  let rows := g.edges.map fun (i, j, route) =>
    Html.element "li" #[] (.seq #[link i, .text s!" → {route.title} → ", link j])
  return .element "figure" #[("class", "flow-chart"), ("data-flow", name)] (.seq #[
    .element "figcaption" #[("id", id)] (.text caption),
    .element "div" #[("tabindex", "0"), ("role", "region"), ("aria-labelledby", id)] svg,
    .element "details" #[] (.seq #[
      .element "summary" #[] (.text "Connections in text"),
      .element "ul" #[] (.seq rows)
    ])
  ])

private def resolve (state : TraverseState) (label : String) : Except String String := do
  let ref ← Informal.RenderingResolution.reference state (Informal.LabelNameParsing.parse label)
  let some url := ref.href | throw s!"No rendered target for '{label}'"
  return url

block_extension Block.flowChart (payload : Graph × String × String) where
  data := toJson payload
  traverse _ _ _ := pure none
  toHtml := some fun _ _ blockId data _ => do
    let some (g, caption, name) ← Informal.ExtensionDecode.decode? (α := Graph × String × String) data id
      | return .empty
    let label := Informal.HtmlId.prefixed "hydra-flow" (toString blockId)
    let state ← Verso.Doc.Html.HtmlT.state
    let some figure ← Informal.ExtensionDecode.report? (g.html caption label (resolve state) name)
      | return .empty
    return figure
  toTeX := some fun _ _ _ data _ => do
    let some (g, caption, _) ← Informal.ExtensionDecode.decode? (α := Graph × String × String) data id
      | return .empty
    let some _ ← Informal.ExtensionDecode.report? g.validate | return .empty
    let rows := g.edges.map fun (i, j, r) => s!"{g.nodes[i]!.title} → {r.title} → {g.nodes[j]!.title}"
    return .text (String.intercalate ". " (caption :: rows.toList))

structure Config where
  diagram : Name
  caption : String

instance : Verso.ArgParse.FromArgs Config DocElabM where
  fromArgs := Config.mk <$> .positional' `diagram <*> .positional' `caption

/-- Draw a directed diagram and its linked text equivalent from one graph. -/
@[block_command]
meta def _root_.flow_chart : BlockCommandOf Config := fun cfg => do
  ``(Verso.Doc.Block.other (Block.flowChart ($(mkIdent cfg.diagram), $(quote cfg.caption), $(quote cfg.diagram.toString))) #[])

end HydraDocs.Flow
