module

public import Hydra.Store.PublicationEvidence
public import Hydra.Store.Realization

/-! Transfer one selected output and check its exact closure at the receiving
store. The deployment supplies a coherent interpretation of the observations
and any lifetime guarantee beyond those observations. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

/-- The two checked views of one exact artifact after a copy. -/
public structure ArtifactReceipt (root : Artifact) where
  private mk ::
  /-- Checked source metadata, obtained before the copy. -/
  origin : PublicationEvidence.Receipt
  /-- Checked receiving metadata, obtained after the copy. -/
  destination : PublicationEvidence.Receipt
  /-- The source observed the expected exact artifact. -/
  originRoots : origin.roots = #[root]
  /-- The recipient observed the expected exact artifact. -/
  destinationRoots : destination.roots = #[root]
  /-- Each reported prerequisite and direct reference agrees. -/
  exactMetadata : sameMetadata origin.table destination.table = true

/-- A confirmed transfer names the selected output and records the verified
origin and destination metadata for its exact closure. -/
public structure Receipt (bundle : Realization.Bundle) (name : String) (root : Artifact) where
  private mk ::
  /-- The bundle names this artifact's path as the selected output. -/
  reported : bundle.output? name = some root.path
  /-- The origin observation obtained before the copy. -/
  origin : PublicationEvidence.Receipt
  /-- The destination observation obtained after the copy. -/
  destination : PublicationEvidence.Receipt
  /-- The verified origin checked the same exact artifact. -/
  originRoots : origin.roots = #[root]
  /-- The verified destination checked the same exact artifact. -/
  destinationRoots : destination.roots = #[root]
  /-- Every captured artifact and direct reference agrees with the origin. -/
  exactMetadata : sameMetadata origin.table destination.table = true

/-- The completed transfer preserves the origin metadata binding at every
address in the confirmed destination table. -/
public theorem Receipt.metadata_eq {bundle : Realization.Bundle} {name : String}
    {root : Artifact} (receipt : Receipt bundle name root) (address : String) :
    receipt.origin.table[address]? = receipt.destination.table[address]? :=
  sameMetadata_lookup receipt.exactMetadata

/-- The named output has a usable exact closure in a destination view that
coherently interprets the post-transfer observation. Retention adds a
separate guarantee at later observations. -/
public theorem Receipt.confirms {bundle : Realization.Bundle} {name : String}
    {root : Artifact} (receipt : Receipt bundle name root)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact} (coherent : Coherent receipt.destination.table declared resolution accepted) :
    bundle.output? name = some root.path ∧
      AddressedClosure.usable declared resolution accepted {root} := by
  refine ⟨receipt.reported, ?_⟩
  have sameRoots : {artifact | artifact ∈ receipt.destination.roots} = ({root} : Set Artifact) := by
    apply Set.ext
    intro artifact
    change artifact ∈ receipt.destination.roots ↔ artifact ∈ ({root} : Set Artifact)
    simp only [receipt.destinationRoots, Array.mem_singleton, Set.mem_singleton_iff]
  exact sameRoots ▸ receipt.destination.usable coherent

private def transferCaptured (root : Artifact) (nix : System.FilePath)
    (origin : PublicationEvidence.Receipt) (destination : Nix.Client)
    (destinationScope : Scope) (transfer : IO Unit) : IO (ArtifactReceipt root) := do
  transfer
  let received ← PublicationEvidence.capture nix destination destinationScope #[root] (some origin.table)
  if checked : origin.roots = #[root] ∧ received.roots = #[root] ∧
      sameMetadata origin.table received.table = true then
    return ⟨origin, received, checked.1, checked.2.1, checked.2.2⟩
  else
    throw (IO.userError "verified transfer receipts differ from the requested exact closure")

private def copyCaptured (bundle : Realization.Bundle) (name : String) (root : Artifact)
    (reported : bundle.output? name = some root.path) (nix : System.FilePath)
    (origin : PublicationEvidence.Receipt) (destination : Nix.Client)
    (destinationScope : Scope) : IO (Receipt bundle name root) := do
  let received ← transferCaptured root nix origin destination destinationScope (bundle.copyTo nix destination name)
  return ⟨reported, received.origin, received.destination, received.originRoots,
    received.destinationRoots, received.exactMetadata⟩

/-- Copy an independently attested exact artifact. The supplied source may
be a gateway-accessible route to the worker store. Capture its current
closure before copying and verify the same closure at the destination. -/
public def copyArtifact (nix : System.FilePath) (origin : Nix.Client) (originScope : Scope)
    (destination : Nix.Client) (destinationScope : Scope) (root : Artifact) :
    IO (ArtifactReceipt root) := do
  unless originScope.storeDir == destinationScope.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  let captured ← PublicationEvidence.capture nix origin originScope #[root]
  transferCaptured root nix captured destination destinationScope (origin.copyTo nix destination root.path)

/-- Verify the expected artifact of an admitted realization bundle, copy its
closure, and check the destination against the captured exact origin closure.
The caller supplies the artifact identity from its accepted realization
evidence. Nix can reuse registered paths or leave partial effects on failure,
so confirmation requires the destination check. Coherence of each live store
observation and later retention depend on deployment guarantees. -/
public def copy (bundle : Realization.Bundle) (name : String) (root : Artifact)
    (nix : System.FilePath) (originScope : Scope) (destination : Nix.Client)
    (destinationScope : Scope) : IO (Receipt bundle name root) := do
  unless originScope.storeDir == bundle.storeDir && destinationScope.storeDir == bundle.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  if reported : bundle.output? name = some root.path then
    let origin ← PublicationEvidence.capture nix bundle.client originScope #[root]
    copyCaptured bundle name root reported nix origin destination destinationScope
  else
    throw (IO.userError "the expected artifact path differs from the selected build output")

/-- Use a configured worker's verified registration for the accepted bundle's
selected output to identify the artifact, then verify its exact receiving
closure. The deployment's worker contract attributes the registration to the
accepted realization. A caller with an independently known artifact identity
can supply that identity through `copy`. -/
public def copyObserved (bundle : Realization.Bundle) (name : String) (nix : System.FilePath)
    (originScope : Scope) (destination : Nix.Client) (destinationScope : Scope) :
    IO ((root : Artifact) × Receipt bundle name root) := do
  unless originScope.storeDir == bundle.storeDir && destinationScope.storeDir == bundle.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  let some path := bundle.output? name
    | throw (IO.userError "the selected output is absent from the accepted realization")
  let (root, origin) ← PublicationEvidence.captureAt nix bundle.client originScope path
  if reported : bundle.output? name = some root.path then
    return ⟨root, ← copyCaptured bundle name root reported nix origin destination destinationScope⟩
  else
    throw (IO.userError "the observed artifact path differs from the selected build output")

end Hydra.Store.VerifiedTransfer
