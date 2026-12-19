import HydraDocs
import HydraDocs.Publishing.Generator
import VersoBlueprint.PreviewManifest

open Verso.Genre.Manual

set_option maxHeartbeats 2500000 in
private def renderModel : Informal.RenderModel := blueprint_render_model%

def main (args : List String) : IO UInt32 :=
  HydraDocs.Publishing.Generator.run (%doc HydraDocs) renderModel args
