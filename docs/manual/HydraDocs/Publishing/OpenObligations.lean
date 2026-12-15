import VersoBlueprint.Lib.ExtensionDecode
import VersoBlueprint.TraversalIndex

namespace HydraDocs.Publishing

open Lean Verso Doc Elab Genre Manual

/-- Read open claims from the render model of this manual. -/
private def openLabels (state : TraverseState) : Except String (Array Name) := do
  let entries ← (Informal.TraversalIndex.Nodes.allEntries state).mapM fun entry =>
    entry.mapError fun err => s!"Malformed Blueprint node '{err.canonicalName}': {err.message}"
  return (entries.filterMap fun entry =>
    if entry.data.tags.contains "open-obligation" then some entry.data.label else none).qsort
      (fun left right => left.toString false < right.toString false)

block_extension Block.openObligations where
  traverse _ _ _ := pure none
  toHtml := some fun _ _ _ _ _ => do
    let state ← Doc.Html.HtmlT.state
    let some labels ← Informal.ExtensionDecode.report? (openLabels state)
      | return .empty
    if labels.isEmpty then
      return .element "p" #[("class", "hydra-open-obligations")] (.text "No open Blueprint obligations.")
    let rows : Array Verso.Output.Html ← labels.mapM fun label => do
      let text := label.toString false
      let some href := Informal.TraversalIndex.Nodes.href? state label
        | Verso.reportError s!"Missing rendered target for open obligation '{text}'"; return .empty
      return .element "li" #[] (.element "a" #[("href", href)] (.text text))
    return .element "ul" #[("class", "hydra-open-obligations")] (.seq rows)
  toTeX := some fun _ _ _ _ _ =>
    pure (.text "The open Blueprint obligations are listed in the HTML output.")

/-- List every claim tagged as an open obligation, without copying labels or statements. -/
@[block_command]
meta def _root_.open_obligations : BlockCommandOf Unit := fun () => do
  ``(Verso.Doc.Block.other Block.openObligations #[])

end HydraDocs.Publishing
