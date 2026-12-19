module

/-! Pure worker control commands and evidence types. -/

namespace Hydra.Protocol.WorkerControl

/-- The checked result of one named output at the selected store. -/
public structure Evidence where
  /-- The selected derivation path. -/
  derivationPath : String
  /-- The output selected from that derivation. -/
  outputName : String
  /-- The path reported for the selected output. -/
  outputPath : String
  deriving DecidableEq, Repr

/-- Commands affecting one bound dispatch. -/
public inductive Command where
  /-- Bind one exact dispatch to the live worker. -/
  | bind
  /-- Start work or observe an existing start. -/
  | start
  /-- Read the worker phase and local result. -/
  | observe
  /-- Disable future starts under the bound identity. -/
  | revoke
  /-- Consult the whole-attempt quiescence observation. -/
  | confirmQuiescence
  /-- Propose success with the exact reported evidence. -/
  | complete (evidence : Evidence)
  /-- Release a hold after quiescence. -/
  | settle
  deriving DecidableEq, Repr


end Hydra.Protocol.WorkerControl
