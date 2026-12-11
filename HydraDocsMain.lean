import HydraDocs
import VersoBlueprint.PreviewManifest
import VersoManual

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc HydraDocs) args (extensionImpls := extension_impls%)
    (extraSteps := [HydraDocs.Publishing.SourcePages.publish])
