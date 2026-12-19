module

public import HydraStore.Retention
public import HydraStoreApi.NamedReceipt
import Lean.Data.Json.FromToJson.Basic

namespace Hydra.Store.NamedReceipt

open Lean PublicationEvidence

/-- Emit a live retention observation in the worker receipt format. -/
public def encode (retained : Retention.Retained) : Except String Json := do
  let some reference := String.fromUTF8? retained.handle.reference
    | throw "invalid retention reference encoding"
  let observed := retained.observation
  return report reference observed.scope.observation observed.roots observed.table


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

public def confirm (claim : Claim) (retained : Retention.Retained) : IO (Confirmed claim) := do
  if h : retained.handle.key = claim.key ∧ retained.handle.destination = claim.destination ∧
      retained.observation.roots = #[claim.root] ∧
      sameMetadata claim.table retained.observation.table = true then
    return ⟨retained, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else throw (IO.userError "worker retention closure mismatch")

public def freshTag : IO String := do
  return (toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress

-- The worker scope encoded in the logical destination can be shared by
-- several physical receiving registries. Also bind the final reply to this
-- local directory and, for observation, to the caller's exact reference.
@[expose] public def checked {claim : Claim} (registry : Retention.Registry)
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
public def stage (claim : Claim) (registry : Retention.Registry) (transfer : Transfer)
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
