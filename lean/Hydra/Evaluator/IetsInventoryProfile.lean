module

public import Hydra.Evaluator.IetsInventoryLive

/-! The direct mixed collector mode of an attributed evaluator profile.
The configured descriptor fixes the partition and journal namespace before
either Start or a retained grant can interpret the journal. -/

namespace Hydra.Evaluator.IetsInventoryProfile

open Lean
open ShardPlanner (Geometry)

/-- The configuration encoded by a versioned attributed profile. -/
public structure Mode where
  private mk ::
  /-- Stable authority serving the exact producer journal. -/
  authority : String
  /-- The partition interpreted by the pinned collector. -/
  geometry : Geometry
  /-- The collector's assigned slice. -/
  chunk : Fin geometry.count
  /-- Maximum physical rows retained from a newly started producer. -/
  rowLimit : Nat

/-- An absent inventory marker keeps the ordinary report encoding. An
explicit marker requires the attributed profile's exact geometry. -/
public def ofDescriptor (descriptor : Option Json) : Except String (Option Mode) := do
  let some descriptor := descriptor | return none
  let .ok mode := descriptor.getObjVal? "branchInventory" | return none
  unless (← mode.getObjValAs? Nat "version") == 1 && (← descriptor.getObjValAs? Nat "version") == 2 do
    throw "unsupported Iets branch inventory profile version"
  if (descriptor.getObjVal? "managedExecution").isOk then
    throw "Iets branch inventory requires a direct profile"
  let authority ← descriptor.getObjValAs? String "authority"
  let context ← descriptor.getObjValAs? (Array Nat) "context"
  unless !authority.trimAscii.isEmpty && !context.isEmpty && context.all (· < 256) do
    throw "Iets branch inventory needs a bound authority and evaluation context"
  let count ← descriptor.getObjValAs? Nat "count"
  let index ← descriptor.getObjValAs? Nat "chunk"
  let depth ← descriptor.getObjValAs? Nat "depth"
  unless depth < UInt32.size do throw "Iets branch inventory depth exceeds UInt32"
  let geometry ← ShardPlanner.geometry count count depth.toUInt32
  let rowLimit ← mode.getObjValAs? Nat "rowLimit"
  if bound : index < geometry.count then return some ⟨authority, geometry, ⟨index, bound⟩, rowLimit⟩
  else throw "Iets branch inventory chunk is outside its geometry"

/-- Read the mode from the exact bytes of a retained base profile. Legacy
opaque bindings and profiles without this field use ordinary reports. -/
public def ofBinding (binding : String) : Except String (Option Mode) := do
  let .ok profile := Json.parse binding | return none
  ofDescriptor (profile.getObjVal? "bindingDescriptor").toOption

/-- Bind the collector's slice to the exact attributed journal attempt. -/
public def Mode.invocation (mode : Mode) (attempt : Journal.Attempt) (source : ByteArray) :
    IetsInventoryJournal.Invocation mode.geometry :=
  ⟨⟨mode.authority, attempt, source⟩, mode.chunk⟩

/-- Check mixed rows without projecting them out of the physical sequence.
The exact grant observer compares the returned page's attempt and source.
Direct mixed capture supplies only unmanaged terminal observations. -/
public def Mode.executionReader (mode : Mode) (attempt : Journal.Attempt) (source : ByteArray)
    (raw : Journal.Reader ByteArray ByteArray ByteArray) :
    Journal.Reader ByteArray ByteArray IetsJournal.ObservedTerminal :=
  IetsJournal.readWith raw (fun bytes => do
    discard <| IetsInventoryJournal.decode (mode.invocation attempt source) bytes
    return bytes) (fun _ _ bytes => do
      return ⟨← IetsJournal.decodeTerminal bytes, none⟩) (·.outcome)

end Hydra.Evaluator.IetsInventoryProfile
