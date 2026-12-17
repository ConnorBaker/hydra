module

public import HydraStore.PublicationEvidence

/-! Check both store observations against an independently supplied artifact.
The caller supplies the artifact identity and any required retention. -/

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

/-- Every address has the same metadata in both observations. -/
public theorem ArtifactReceipt.metadata_eq {root : Artifact} (receipt : ArtifactReceipt root)
    (address : String) :
    receipt.origin.table[address]? = receipt.destination.table[address]? :=
  sameMetadata_lookup receipt.exactMetadata

/-- A coherent interpretation of the receiving observation makes the exact
artifact usable there. Later use requires a separate lifetime guarantee. -/
public theorem ArtifactReceipt.usable {root : Artifact} (receipt : ArtifactReceipt root)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact} (coherent : Coherent receipt.destination.table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {root} := by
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

/-- Copy an independently attested exact artifact. The supplied source may
be a gateway-accessible route to the worker store. Capture its current
closure against any supplied worker evidence before copying. Require the
same closure at the destination. -/
public def copyArtifact (nix : System.FilePath) (origin : Nix.Client) (originScope : Scope)
    (destination : Nix.Client) (destinationScope : Scope) (root : Artifact)
    (expectedSha256 : Option String := none) : IO (ArtifactReceipt root) := do
  unless originScope.storeDir == destinationScope.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  let captured ← PublicationEvidence.capture nix origin originScope #[root]
  unless expectedSha256.all (· == closureSha256 captured.table) do
    throw (IO.userError "source closure differs from the worker receipt")
  transferCaptured root nix captured destination destinationScope (origin.copyTo nix destination root.path)

end Hydra.Store.VerifiedTransfer
