import HydraDocs
import VersoBlueprint.PreviewManifest
import VersoManual

open Verso Doc
open Verso.Genre Manual

-- Elaboration of the Blueprint render model visits every chapter and declaration.
set_option maxHeartbeats 500000 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc HydraDocs) args (extensionImpls := extension_impls%)
    (extraSteps := [HydraDocs.Publishing.SourcePages.publish])
