import HydraDocs
import HydraDocs.Publishing.Metadata
import VersoBlueprint.PreviewManifest
import VersoManual

open Verso Doc
open Verso.Genre Manual

private def graphAssets : IO System.FilePath := do
  let some path ← IO.getEnv "HYDRA_GRAPH_ASSETS"
    | throw (IO.userError "Use the Hydra Lean shell and run hydra-prepare-lean")
  let assets := System.FilePath.mk path
  for file in ["d3.min.js", "d3-graphviz.min.js", "LICENSES.txt"] do
    unless ← (assets / file).pathExists do
      throw (IO.userError s!"Missing graph asset {file}")
  return assets

private def pageDepth := 3

-- Keep page numbers in navigation. Deeper headings share the containing
-- page’s sequence of Blueprint statements.
private def numberSections (depth : Nat) (part : Part Manual) : Part Manual :=
  let metadata := if depth ≤ pageDepth then part.metadata else
    some { part.metadata.getD {} with number := false }
  { part with metadata, subParts := part.subParts.attach.map fun child => numberSections (depth + 1) child.val }
termination_by sizeOf part
decreasing_by
  obtain ⟨_, _, _, _, children⟩ := part
  have h := Array.sizeOf_lt_of_mem child.property
  change sizeOf child.val < sizeOf children at h
  simp only [Lean.Doc.Part.mk.sizeOf_spec]
  omega

-- Verso embeds xref.json on the redirect page. Lookup uses the link targets.
-- The public xref.json retains the complete assessments.
private def findIndex (xref : Lean.Json) : Except String Lean.Json := do
  let key := Informal.TraversalIndex.Nodes.domainName.toString
  let domain ← xref.getObjVal? key
  let items ← (← domain.getObjVal? "contents").getObj?
  let rows ← items.toList.mapM fun (name, entries) => do
    let targets ← (← entries.getArr?).mapM fun entry => do
      let data ← (← entry.getObjVal? "data").getObj?
      return entry.setObjVal! "data" (.obj (data.erase "assessment"))
    return (name, Lean.Json.arr targets)
  return xref.setObjVal! key (domain.setObjVal! "contents" (.mkObj rows))

private def compactFind (root : System.FilePath) : IO Unit := do
  let page := root / "find" / "index.html"
  let xref ← IO.FS.readFile (root / "xref.json")
  let marker := "<script>window.xref = "
  let head :: first :: rest := (← IO.FS.readFile page).splitOn marker
    | throw (IO.userError "Unexpected Verso find page")
  let some script := (String.intercalate marker (first :: rest)).dropPrefix? xref
    | throw (IO.userError "Embedded cross-references differ from xref.json")
  let index ← IO.ofExcept (Lean.Json.parse xref >>= findIndex)
  -- A literal closing script tag in a JSON string would end the HTML element.
  IO.FS.writeFile page <| head ++ marker ++ index.compress.replace "<" "\\u003c" ++ script.copy

private def publishFind : Informal.PreviewManifest.BlueprintExtraStep := fun prepared => do
  if let .multi := prepared.mode then
    liftM <| compactFind (prepared.config.destination / "html-multi")

-- Capture the imported registry once with a budget scoped to that declaration.
set_option maxHeartbeats 1000000 in
private def renderModel : Informal.RenderModel := blueprint_render_model%

def main (args : List String) : IO UInt32 := do
  let assets ← graphAssets
  let buildMetadata? ← HydraDocs.Publishing.Metadata.packaged?
  -- Read on each render so CSS edits take effect without recompiling Lean.
  let style ← IO.FS.readFile "docs/manual/HydraDocs/Publishing/Manual.css"
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (numberSections 0 (%doc HydraDocs)) args (extensionImpls := extension_impls%)
    (config := {
      htmlDepth := pageDepth
      extraCss := {CSS.mk style}
      extraFilesHtml := [(assets, "graph-libs")]
    })
    (extraSteps := [HydraDocs.Publishing.SourcePages.publish, publishFind])
    (model := renderModel)
    (buildMetadata? := buildMetadata?)
