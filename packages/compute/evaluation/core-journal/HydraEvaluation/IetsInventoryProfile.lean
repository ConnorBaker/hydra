module

public import HydraEvaluation.IetsInventoryProfile.Binding
public import HydraEvaluation.IetsInventoryJournal.Reader

/-! The direct mixed collector mode of an attributed evaluator profile.
The configured descriptor fixes the partition and journal namespace before
either Start or a retained grant can interpret the journal. -/

namespace Hydra.Evaluator.IetsInventoryProfile

/-- Bind the collector's slice to the exact attributed journal attempt. -/
public def Mode.invocation (mode : Mode) (attempt : Journal.Attempt) (source : ByteArray) :
    IetsInventoryJournal.Invocation mode.geometry :=
  ⟨⟨mode.authority, attempt, source⟩, mode.chunk⟩

/-- Check mixed rows without projecting them out of the physical sequence.
The exact grant observer compares the returned page's attempt and source.
Direct mixed capture supplies only unmanaged terminal observations. -/
public def Mode.executionDecoder (mode : Mode) (attempt : Journal.Attempt) (source : ByteArray) :
    Remote.PayloadDecoder ByteArray ByteArray IetsJournal.ObservedTerminal :=
  IetsJournal.payloadDecoder (fun bytes => do
    discard <| IetsInventoryJournal.decode (mode.invocation attempt source) bytes
    return bytes) (fun _ _ bytes => do
      return ⟨← IetsJournal.decodeTerminal bytes, none⟩) (·.outcome)

/-- Interpret the selected mixed journal without changing physical ordinals. -/
public def Mode.executionReader (mode : Mode) (attempt : Journal.Attempt) (source : ByteArray)
    (raw : Journal.Reader ByteArray ByteArray ByteArray) :
    Journal.Reader ByteArray ByteArray IetsJournal.ObservedTerminal :=
  (mode.executionDecoder attempt source).reader raw

/-- Select the typed payloads of the retained profile. The admission layer
only needs the terminal observation, so the report type can vary by mode. -/
public def executionDecoder (binding : String) (attempt : Journal.Attempt) (source : ByteArray) :
    Except String ((Event : Type) × Remote.PayloadDecoder ByteArray Event IetsJournal.ObservedTerminal) :=
  match ofBinding binding with
  | .error cause => .error cause
  | .ok none => .ok ⟨_, IetsJournal.payloadDecoder IetsJournal.decodeReport
      IetsJournal.decodeObservedTerminal (·.outcome)⟩
  | .ok (some mode) => .ok ⟨_, mode.executionDecoder attempt source⟩

end Hydra.Evaluator.IetsInventoryProfile
