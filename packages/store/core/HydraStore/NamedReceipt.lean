module

public import HydraStore.Retention
import Lean.Data.Json.FromToJson.Basic

/-!
The caller authenticates the whole result of the worker's named retention
command and separately selects its source reference. The reference is a
registry locator, not a signature over the closure. A cache can supply the
transfer independently of the worker. Preserve the receiving registry, its
local store and the association with the named worker's history on retries.
-/

namespace Hydra.Store.NamedReceipt

open Lean PublicationEvidence

private def report (reference tag : String) (roots : Array Artifact) (table : Table) : Json :=
  let selected := roots.map fun root => Json.mkObj [
    ("path", toJson root.path), ("narHash", toJson root.narHash), ("narSize", toJson root.narSize)]
  let closure := Json.mkObj (table.toList.map fun (path, metadata) => (path, toJson metadata))
  Json.mkObj [("reference", toJson reference), ("tag", toJson tag),
    ("roots", toJson selected), ("closure", closure)]

/-- Emit a live retention observation in the worker receipt format. -/
public def encode (retained : Retention.Retained) : Except String Json := do
  let some reference := String.fromUTF8? retained.handle.reference
    | throw "invalid retention reference encoding"
  let observed := retained.observation
  return report reference observed.scope.observation observed.roots observed.table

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
  unless (← json.getObjValAs? String "reference") == reference do
    throw "worker retention reference mismatch"
  let source ← Retention.Handle.decodeReference reference.toUTF8
  unless source.destination == "local" && namedKey source.key do
    throw "expected a named local worker reference"
  let tag ← json.getObjValAs? String "tag"
  let #[selected] ← json.getObjValAs? (Array Json) "roots"
    | throw "expected one selected worker output"
  let mut table : Table := {}
  for (address, row) in (← (← json.getObjVal? "closure").getObj?) do
    table := table.insert address (← fromJson? row)
  let some root := resolve table (← selected.getObjValAs? String "path")
    | throw "worker retention closure mismatch"
  unless !tag.isEmpty && json == report reference tag #[root] table do
    throw "worker retention closure mismatch"
  if canonical : source.reference = reference.toUTF8 then
    if checked : checkClosure table #[root] = true then
      return ⟨reference, source, root, table, canonical, checked⟩
    else throw "worker retention closure mismatch"
  else throw "worker retention reference mismatch"

/-- Live evidence at the independent registry for the named worker's exact closure. -/
public structure Confirmed (claim : Claim) where
  private mk ::
  /-- The receiving registry's fresh observation. -/
  retained : Retention.Retained
  /-- The operation is the one selected by the source key. -/
  key : retained.handle.key = claim.key
  /-- The logical destination records the source handle. -/
  destination : retained.handle.destination = claim.destination
  /-- The selected output retains its path and NAR identity. -/
  roots : retained.observation.roots = #[claim.root]
  /-- Every captured NAR and reference agrees with the worker receipt. -/
  exactMetadata : sameMetadata claim.table retained.observation.table = true

/-- The destination reports the worker's metadata at every address. -/
public theorem Confirmed.metadata_eq {claim : Claim} (result : Confirmed claim) (address : String) :
    claim.table[address]? = result.retained.observation.table[address]? :=
  sameMetadata_lookup result.exactMetadata

private def confirm (claim : Claim) (retained : Retention.Retained) : IO (Confirmed claim) := do
  if h : retained.handle.key = claim.key ∧ retained.handle.destination = claim.destination ∧
      retained.observation.roots = #[claim.root] ∧
      sameMetadata claim.table retained.observation.table = true then
    return ⟨retained, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else throw (IO.userError "worker retention closure mismatch")

private def freshTag : IO String := do
  return (toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress

-- The worker scope encoded in the logical destination can be shared by
-- several physical receiving registries. Also bind the final reply to this
-- local directory and, for observation, to the caller's exact reference.
private def checked {claim : Claim} (registry : Retention.Registry)
    (expected : Option ByteArray) (action : IO (Confirmed claim)) : IO (Confirmed claim) := do
  let result ← action
  let handle := result.retained.handle
  if handle.directory = registry.directory.toString ∧
      expected.all (· == handle.reference) = true then
    return result
  else throw (IO.userError "destination retention reference mismatch")

/-- Check the original receiving reference and live registration locally.
This does not contact the transfer source or reinstall any missing root. -/
public def observe (claim : Claim) (registry : Retention.Registry) (reference : String) :
    IO (Confirmed claim) := checked registry (some reference.toUTF8) do
  unless registry.destination == claim.destination &&
      (← registry.matchesReference claim.key reference.toUTF8 #[claim.root]) do
    throw (IO.userError "destination retention reference mismatch")
  let .retained current ← registry.observeReference reference.toUTF8 (← freshTag)
    | throw (IO.userError "destination retention is not active")
  confirm claim current

/-- Provisioned action for the selected root and its complete worker
table. The receiver supplies the source observation scope. The action
returns no evidence or retention authority. Its IO access is trusted. -/
public abbrev Transfer := Scope → Artifact → Table → IO Unit

/-- Verify the cache advertisement before asking Nix to copy missing paths. -/
public def cacheTransfer (nix : System.FilePath) (origin destination : Nix.Client) :
    Transfer := fun scope root expected => do
  checkAdvertisement nix origin scope #[root] expected
  origin.copyTo nix destination root.path

-- Only a fresh receiver-side capture can supply evidence for retention.
private def stage (claim : Claim) (registry : Retention.Registry) (transfer : Transfer)
    (tag : String) : IO PublicationEvidence.Receipt := do
  transfer ⟨claim.reference, tag, registry.storeDir⟩ claim.root claim.table
  capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
    #[claim.root] (some claim.table)

/-- The caller authenticates the complete worker claim. A new or pending
binding checks the cache advertisement and verifies the entire receiving
closure before preparing retention. Success does not attest freshness or
readability of remote archives. A failed attempt may leave unrooted paths.
An active binding can be recovered without the transfer source. -/
public def receive (claim : Claim) (registry : Retention.Registry) (origin : Nix.Client) :
    IO (Confirmed claim) := checked registry none do
  unless registry.destination == claim.destination do
    throw (IO.userError "destination retention reference mismatch")
  let tag ← freshTag
  if let some reference ← registry.lookupReference claim.key then
    match ← registry.observeReference reference tag with
    | .retained current => return ← confirm claim current
    | .pending => pure ()
    | .missing | .released => throw (IO.userError "destination retention is not active")
  let received ← stage claim registry (cacheTransfer registry.nix origin registry.client) tag
  confirm claim (← registry.ensure claim.key received)

end Hydra.Store.NamedReceipt
