module

public import HydraStore.PublicationEvidence

/-! Check both store observations against an independently supplied artifact.
The caller supplies the artifact identity and any required retention. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

/-- The two checked views of an exact root selection after copying all roots. -/
public structure ArtifactsReceipt (roots : Array Artifact) where
  private mk ::
  /-- Checked source metadata, obtained before the copy. -/
  origin : PublicationEvidence.Receipt
  /-- Checked receiving metadata, obtained after the copy. -/
  destination : PublicationEvidence.Receipt
  /-- The source observed the expected exact artifacts. -/
  originRoots : origin.roots = roots
  /-- The recipient observed the expected exact artifacts. -/
  destinationRoots : destination.roots = roots
  /-- Each reported prerequisite and direct reference agrees. -/
  exactMetadata : sameMetadata origin.table destination.table = true

/-- The two checked views of one exact artifact after a copy. -/
public abbrev ArtifactReceipt (root : Artifact) := ArtifactsReceipt #[root]

private def transferCapturedMany (roots : Array Artifact) (nix : System.FilePath)
    (origin : PublicationEvidence.Receipt) (destination : Nix.Client)
    (destinationScope : Scope) (transfer : IO Unit) : IO (ArtifactsReceipt roots) := do
  transfer
  let received ← PublicationEvidence.capture nix destination destinationScope roots (some origin.table)
  if checked : origin.roots = roots ∧ received.roots = roots ∧
      sameMetadata origin.table received.table = true then
    return ⟨origin, received, checked.1, checked.2.1, checked.2.2⟩
  else
    throw (IO.userError "verified transfer receipts differ from the requested exact closure")

/-- Copy an independently attested nonempty selection of exact artifacts.
Capture the source closure against any supplied worker evidence before copying,
then copy every root and require the same closure at the destination. -/
public def copyArtifacts (nix : System.FilePath) (origin : Nix.Client) (originScope : Scope)
    (destination : Nix.Client) (destinationScope : Scope) (roots : Array Artifact)
    (expectedSha256 : Option String := none) : IO (ArtifactsReceipt roots) := do
  unless originScope.storeDir == destinationScope.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  unless !roots.isEmpty do
    throw (IO.userError "verified transfer requires at least one root artifact")
  let captured ← PublicationEvidence.capture nix origin originScope roots
  unless expectedSha256.all (· == closureSha256 captured.table) do
    throw (IO.userError "source closure differs from the worker receipt")
  transferCapturedMany roots nix captured destination destinationScope
    (for root in roots do origin.copyTo nix destination root.path)

/-- Copy an independently attested exact artifact. The supplied source may
be a gateway-accessible route to the worker store. Capture its current
closure against any supplied worker evidence before copying. Require the
same closure at the destination. -/
public def copyArtifact (nix : System.FilePath) (origin : Nix.Client) (originScope : Scope)
    (destination : Nix.Client) (destinationScope : Scope) (root : Artifact)
    (expectedSha256 : Option String := none) : IO (ArtifactReceipt root) :=
  copyArtifacts nix origin originScope destination destinationScope #[root] expectedSha256

end Hydra.Store.VerifiedTransfer
