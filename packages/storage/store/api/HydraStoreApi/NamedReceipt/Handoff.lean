module

public import HydraStoreApi.NamedReceipt
import all HydraStoreApi.NamedReceipt

namespace Hydra.Store.NamedReceipt.Handoff

open PublicationEvidence

/-- Exact receiving report shape for the selected worker evidence. -/
public def matchesReport (claim : Claim) (json : Lean.Json) (reference tag : String) : Bool :=
  !tag.isEmpty && json == report reference tag #[claim.root] claim.table

/-- A saved reply fixes the next observation's reference. This is
historical correlation only. It confers no current retention guarantee. -/
public structure Bound (claim : Claim) (directory destination : String) (json : Lean.Json) where
  private mk ::
  /-- Original receiving reference. -/
  reference : String
  /-- Earlier observation tag. -/
  tag : String
  /-- Decoded receiving operation. -/
  handle : Retention.Handle
  /-- The whole report matches the selected closure. -/
  wire : matchesReport claim json reference tag
  /-- The supplied reference is canonical. -/
  canonical : handle.reference = reference.toUTF8
  /-- The original operation and caller-selected registry agree. -/
  bound : handle.key = claim.key ∧ handle.destination = claim.destination ∧
    handle.directory = directory ∧ destination = claim.destination

/-- Validate a saved receiver report without querying a store. -/
public def checkBound (claim : Claim) (directory destination : String) (json : Lean.Json) :
    Except String (Bound claim directory destination json) := do
  let reference ← json.getObjValAs? String "reference"
  let tag ← json.getObjValAs? String "tag"
  let handle ← Retention.Handle.decodeReference reference.toUTF8
  if h : handle.reference = reference.toUTF8 ∧ handle.key = claim.key ∧
      handle.destination = claim.destination ∧ handle.directory = directory ∧
      destination = claim.destination then
    if wire : matchesReport claim json reference tag then
      return ⟨reference, tag, handle, wire, h.1, h.2⟩
    else throw "saved retention report mismatch"
  else throw "destination retention reference mismatch"


end Hydra.Store.NamedReceipt.Handoff
