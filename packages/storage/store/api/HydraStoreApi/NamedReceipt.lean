module

public import HydraStoreApi.PublicationEvidence
public import HydraStoreApi.Retention.Handle
public import Lean.Data.Json.FromToJson.Basic
import HydraFoundation.Config

/-!
The caller authenticates the whole result of the worker's named retention
command and separately selects its source reference. The reference is a
registry locator, not a signature over the closure. A cache can supply the
transfer independently of the worker. Preserve the receiving registry, its
local store and the association with the named worker's history on retries.
-/

namespace Hydra.Store.NamedReceipt

open Lean PublicationEvidence

@[expose] public def report (reference tag : String) (roots : Array Artifact) (table : Table) : Json :=
  let selected := roots.map fun root => Json.mkObj [
    ("path", toJson root.path), ("narHash", toJson root.narHash), ("narSize", toJson root.narSize)]
  let closure := Json.mkObj (table.toList.map fun (path, metadata) => (path, toJson metadata))
  Json.mkObj [("reference", toJson reference), ("tag", toJson tag),
    ("roots", toJson selected), ("closure", closure)]

/-- The selected artifact and exact closure from the trusted worker receipt. -/
public structure Claim where
  private mk ::
  /-- The canonical source registry reference selected by the caller. -/
  reference : String
  /-- The operation in the source registry. -/
  source : Retention.Handle
  /-- The worker's single selected path and NAR identity. -/
  root : Artifact
  /-- The worker's verified NAR metadata and immediate references. -/
  table : Table
  /-- The source reference is the selected handle's canonical encoding. -/
  canonical : source.reference = reference.toUTF8
  /-- The supplied metadata resolves the selected artifact and all references. -/
  checked : checkClosure table #[root] = true

/-- One destination operation per named worker operation. -/
public def Claim.key (claim : Claim) : String := "received-" ++ claim.source.key

/-- Bind the receiving operation to the exact worker registry identity. -/
public def Claim.destination (claim : Claim) : String := "received:" ++ claim.reference

private def namedKey (key : String) : Bool := Id.run do
  let ["named", history, request, generation] := key.splitOn "-" | return false
  let canonical := fun (text : String) =>
    text.toNat?.any fun n => n < UInt64.size && toString n == text
  return history.length == 64 && history.toList.all (fun c => "0123456789abcdef".contains c) &&
    canonical request && canonical generation

/-- Decode a trusted worker receipt. Reject a different source reference,
a changed root, open references and extra fields. -/
public def decode (json : Json) (reference : String) : Except String Claim := do
  let (refField, tag, roots, closureObj) ← Hydra.Config.decodeObj json fun obj =>
    (fun r t rts cls => (r, t, rts, cls)) <$>
      Hydra.Config.field (α := String) obj "reference" <*>
      Hydra.Config.field (α := String) obj "tag" <*>
      Hydra.Config.field (α := Array Json) obj "roots" <*>
      Hydra.Config.fieldWith obj "closure" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
  unless refField == reference do
    throw "worker retention reference mismatch"
  let source ← Retention.Handle.decodeReference reference.toUTF8
  unless source.destination == "local" && namedKey source.key do
    throw "expected a named local worker reference"
  let #[selected] := roots
    | throw "expected one selected worker output"
  let mut table : Table := {}
  for (address, row) in closureObj do
    table := table.insert address (← fromJson? row)
  let selectedPath ← Hydra.Config.decodeObj selected (Hydra.Config.field (α := String) · "path")
  let some root := resolve table selectedPath
    | throw "worker retention closure mismatch"
  unless !tag.isEmpty && json == report reference tag #[root] table do
    throw "worker retention closure mismatch"
  if canonical : source.reference = reference.toUTF8 then
    if checked : checkClosure table #[root] = true then
      return ⟨reference, source, root, table, canonical, checked⟩
    else throw "worker retention closure mismatch"
  else throw "worker retention reference mismatch"


end Hydra.Store.NamedReceipt
