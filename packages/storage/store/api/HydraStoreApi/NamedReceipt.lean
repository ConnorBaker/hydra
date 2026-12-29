module

public import HydraStoreApi.PublicationEvidence
public import HydraStoreApi.Retention.Handle
public import Lean.Data.Json.FromToJson.Basic
import HydraFoundation.Config
import HydraFoundation.Hex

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

/-- A nonempty selection of artifacts and exact closure from a trusted worker receipt. -/
public structure ClaimRoots where
  private mk ::
  /-- The canonical source registry reference selected by the caller. -/
  reference : String
  /-- The operation in the source registry. -/
  source : Retention.Handle
  /-- The worker's selected paths and NAR identities (nonempty). -/
  roots : Array Artifact
  /-- The worker's verified NAR metadata and immediate references. -/
  table : Table
  /-- The source reference is the selected handle's canonical encoding. -/
  canonical : source.reference = reference.toUTF8
  /-- The supplied metadata resolves every selected artifact and all references. -/
  checked : checkClosure table roots = true

/-- One destination operation per named worker operation. -/
public def ClaimRoots.key (claim : ClaimRoots) : String := "received-" ++ claim.source.key

/-- Bind the receiving operation to the exact worker registry identity. -/
public def ClaimRoots.destination (claim : ClaimRoots) : String := "received:" ++ claim.reference

/-- Nonemptiness is already part of checking the closure. -/
public theorem ClaimRoots.nonempty (claim : ClaimRoots) : !claim.roots.isEmpty = true :=
  ((checkClosure_iff ..).mp claim.checked).1

/-- A named order selects exactly one occurrence, even when several
positions in a worker report resolve to the same artifact. -/
public structure Claim extends toRoots : ClaimRoots where
  private mk ::
  single : roots.size = 1

public instance : Coe Claim ClaimRoots := ⟨Claim.toRoots⟩

/-- The only selected path and NAR identity. -/
@[expose] public def Claim.root (claim : Claim) : Artifact :=
  claim.roots[0]'(by rw [claim.single]; decide)

@[simp] public theorem Claim.toRoots_roots (claim : Claim) : claim.toRoots.roots = #[claim.root] := by
  obtain ⟨root, h⟩ := Array.size_eq_one_iff.mp claim.single
  unfold Claim.root
  simp only [h, Array.getElem_singleton]

-- The remaining projection laws hold by inheritance; no rewriting needed.
public theorem Claim.toRoots_reference (claim : Claim) : claim.toRoots.reference = claim.reference := rfl
public theorem Claim.toRoots_source (claim : Claim) : claim.toRoots.source = claim.source := rfl
public theorem Claim.toRoots_table (claim : Claim) : claim.toRoots.table = claim.table := rfl
public theorem Claim.toRoots_key (claim : Claim) : claim.toRoots.key = claim.key := rfl
public theorem Claim.toRoots_destination (claim : Claim) : claim.toRoots.destination = claim.destination := rfl

private def namedKey (key : String) : Bool := Id.run do
  let ["named", history, request, generation] := key.splitOn "-" | return false
  let canonical := fun (text : String) =>
    text.toNat?.any fun n => n < UInt64.size && toString n == text
  return history.length == 64 && history.toList.all Hydra.Hex.isLowerHexDigit &&
    canonical request && canonical generation

/-- Decode a trusted multi-root worker receipt. Reject a different source
reference, empty or changed roots, open references, and extra fields. -/
public def decodeRoots (json : Json) (reference : String) : Except String ClaimRoots := do
  let (refField, tag, rawRoots, closureObj) ← Hydra.Config.decodeObj json fun obj =>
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
  unless !rawRoots.isEmpty do
    throw "expected at least one selected worker output"
  let mut table : Table := {}
  for (address, row) in closureObj do
    table := table.insert address (← fromJson? row)
  let roots ← rawRoots.mapM fun selected => do
    let selectedPath ← Hydra.Config.decodeObj selected (Hydra.Config.field (α := String) · "path")
    let some root := resolve table selectedPath
      | throw "worker retention closure mismatch"
    return root
  unless !tag.isEmpty && json == report reference tag roots table do
    throw "worker retention closure mismatch"
  if canonical : source.reference = reference.toUTF8 then
    if checked : checkClosure table roots = true then
      return ⟨reference, source, roots, table, canonical, checked⟩
    else throw "worker retention closure mismatch"
  else throw "worker retention reference mismatch"

/-- Check the whole worker report before enforcing the single-output policy. -/
public def decode (json : Json) (reference : String) : Except String Claim := do
  let claim ← decodeRoots json reference
  if h : claim.roots.size = 1 then return ⟨claim, h⟩
  else throw "expected one selected worker output"

end Hydra.Store.NamedReceipt
