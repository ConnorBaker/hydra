import HydraDocs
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

-- Elaboration of the Blueprint render model visits every chapter and declaration.
set_option maxHeartbeats 500000 in
def main (args : List String) : IO UInt32 := do
  let assets ← graphAssets
  -- Read on each render so CSS edits take effect without recompiling Lean.
  let style ← IO.FS.readFile "docs/manual/HydraDocs/Publishing/Manual.css"
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (numberSections 0 (%doc HydraDocs)) args (extensionImpls := extension_impls%)
    (config := {
      htmlDepth := pageDepth
      extraCss := {CSS.mk style}
      extraFilesHtml := [(assets, "graph-libs")]
    })
    (extraSteps := [HydraDocs.Publishing.SourcePages.publish])
