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
public structure ConfirmedRoots (claim : ClaimRoots) where
  private mk ::
  /-- The receiving registry's fresh observation. -/
  retained : Retention.Retained
  /-- The operation is the one selected by the source key. -/
  key : retained.handle.key = claim.key
  /-- The logical destination records the source handle. -/
  destination : retained.handle.destination = claim.destination
  /-- The selected outputs retain their paths and NAR identities. -/
  roots : retained.observation.roots = claim.roots
  /-- Every captured NAR and reference agrees with the worker receipt. -/
  exactMetadata : sameMetadata claim.table retained.observation.table = true

/-- Confirm a retained observation against a multi-output worker claim. -/
public def confirmRoots (claim : ClaimRoots) (retained : Retention.Retained) :
    IO (ConfirmedRoots claim) := do
  if h : retained.handle.key = claim.key ∧ retained.handle.destination = claim.destination ∧
      retained.observation.roots = claim.roots ∧
      sameMetadata claim.table retained.observation.table = true then
    return ⟨retained, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else throw (IO.userError "worker retention closure mismatch")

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

/-- View a single-output confirmation as a multi-output confirmation. -/
public def Confirmed.toRoots {claim : Claim} (result : Confirmed claim) :
    ConfirmedRoots claim.toRoots :=
  ⟨result.retained, by simpa using result.key, by simpa using result.destination,
    by simpa using result.roots, by simpa using result.exactMetadata⟩

/-- Recover a single-output confirmation from its multi-output counterpart. -/
public def Confirmed.ofRoots {claim : Claim} (result : ConfirmedRoots claim.toRoots) :
    Confirmed claim :=
  ⟨result.retained, by simpa using result.key, by simpa using result.destination,
    by simpa using result.roots, by simpa using result.exactMetadata⟩

/-- Direct form of `confirmRoots` for single-output claims (kept unfolded for `vcgen` callers). -/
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
@[expose] public def checkedRoots {claim : ClaimRoots} (registry : Retention.Registry)
    (expected : Option ByteArray) (action : IO (ConfirmedRoots claim)) :
    IO (ConfirmedRoots claim) := do
  let result ← action
  let handle := result.retained.handle
  if handle.directory = registry.directory.toString ∧
      expected.all (· == handle.reference) = true then
    return result
  else throw (IO.userError "destination retention reference mismatch")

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
public def observeRoots (claim : ClaimRoots) (registry : Retention.Registry) (reference : String) :
    IO (ConfirmedRoots claim) := checkedRoots registry (some reference.toUTF8) do
  unless registry.destination == claim.destination &&
      (← registry.matchesReference claim.key reference.toUTF8 claim.roots) do
    throw (IO.userError "destination retention reference mismatch")
  let .retained current ← registry.observeReference reference.toUTF8 (← freshTag)
    | throw (IO.userError "destination retention is not active")
  confirmRoots claim current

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

/-- Provisioned action for the selected roots and their complete worker
table. The receiver supplies the source observation scope. The action
returns no evidence or retention authority. Its IO access is trusted. -/
public abbrev TransferRoots := Scope → Array Artifact → Table → IO Unit

/-- Provisioned action for the selected root and its complete worker
table. The receiver supplies the source observation scope. The action
returns no evidence or retention authority. Its IO access is trusted. -/
public abbrev Transfer := Scope → Artifact → Table → IO Unit

/-- Verify the cache advertisement before asking Nix to copy missing paths. -/
public def cacheTransferRoots (nix : System.FilePath) (origin destination : Nix.Client) :
    TransferRoots := fun scope roots expected => do
  checkAdvertisement nix origin scope roots expected
  for root in roots do
    origin.copyTo nix destination root.path

/-- Verify the cache advertisement before asking Nix to copy missing paths. -/
public def cacheTransfer (nix : System.FilePath) (origin destination : Nix.Client) :
    Transfer := fun scope root expected =>
  cacheTransferRoots nix origin destination scope #[root] expected

-- Only a fresh receiver-side capture can supply evidence for retention.
public def stageRoots (claim : ClaimRoots) (registry : Retention.Registry)
    (transfer : TransferRoots) (tag : String) : IO PublicationEvidence.Receipt := do
  transfer ⟨claim.reference, tag, registry.storeDir⟩ claim.roots claim.table
  capture registry.nix registry.client ⟨registry.destination, tag, registry.storeDir⟩
    claim.roots (some claim.table)

-- Only a fresh receiver-side capture can supply evidence for retention.
public def stage (claim : Claim) (registry : Retention.Registry) (transfer : Transfer)
    (tag : String) : IO PublicationEvidence.Receipt :=
  stageRoots claim.toRoots registry
    (fun scope _ expected => transfer scope claim.root expected)
    tag

/-- The caller authenticates the complete worker claim. A new or pending
binding checks the cache advertisement and verifies the entire receiving
closure before preparing retention. Success does not attest freshness or
readability of remote archives. A failed attempt may leave unrooted paths.
An active binding can be recovered without the transfer source. -/
public def receiveRoots (claim : ClaimRoots) (registry : Retention.Registry)
    (origin : Nix.Client) : IO (ConfirmedRoots claim) := checkedRoots registry none do
  unless registry.destination == claim.destination do
    throw (IO.userError "destination retention reference mismatch")
  let tag ← freshTag
  if let some reference ← registry.lookupReference claim.key then
    match ← registry.observeReference reference tag with
    | .retained current => return ← confirmRoots claim current
    | .pending => pure ()
    | .missing | .released => throw (IO.userError "destination retention is not active")
  let received ← stageRoots claim registry (cacheTransferRoots registry.nix origin registry.client) tag
  confirmRoots claim (← registry.ensure claim.key received)

/-- The caller authenticates the complete worker claim. A new or pending
binding checks the cache advertisement and verifies the entire receiving
closure before preparing retention. Success does not attest freshness or
readability of remote archives. A failed attempt may leave unrooted paths.
An active binding can be recovered without the transfer source. -/
public def receive (claim : Claim) (registry : Retention.Registry) (origin : Nix.Client) :
    IO (Confirmed claim) :=
  Confirmed.ofRoots <$> receiveRoots claim.toRoots registry origin

end Hydra.Store.NamedReceipt
