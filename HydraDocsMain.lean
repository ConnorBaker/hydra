import HydraDocs
import HydraDocs.Publishing.Style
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

-- Elaboration of the Blueprint render model visits every chapter and declaration.
set_option maxHeartbeats 500000 in
def main (args : List String) : IO UInt32 := do
  let assets ← graphAssets
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc HydraDocs) args (extensionImpls := extension_impls%)
    (config := {
      htmlDepth := 3
      extraCss := {HydraDocs.Publishing.manualStyle}
      extraFilesHtml := [(assets, "graph-libs")]
    })
    (extraSteps := [HydraDocs.Publishing.SourcePages.publish])
