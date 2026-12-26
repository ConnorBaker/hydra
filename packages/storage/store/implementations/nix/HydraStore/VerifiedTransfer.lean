module

public import HydraStore.ArtifactTransfer
public import HydraNix.Realization
import all HydraStore.ArtifactTransfer

/-! Transfer one selected output and check its exact closure at the receiving
store. The deployment supplies a coherent interpretation of the observations
and any lifetime guarantee beyond those observations. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

/-- A confirmed transfer names the selected outputs and records the verified
origin and destination metadata for their exact joint closure. -/
public structure SelectionReceipt (bundle : Realization.Bundle)
    (outputs : Array (String × Artifact)) where
  private mk ::
  /-- Each selected output names its artifact's path in the bundle. -/
  reportedAll : ∀ p ∈ outputs, bundle.output? p.1 = some p.2.path
  /-- The verified origin and destination receipts for the joint closure. -/
  transfer : ArtifactsReceipt (outputs.map Prod.snd)

/-- The origin observation obtained before the copy. -/
@[expose] public def SelectionReceipt.origin {bundle : Realization.Bundle}
    {outputs : Array (String × Artifact)} (r : SelectionReceipt bundle outputs) :
    PublicationEvidence.Receipt :=
  r.transfer.origin

/-- The destination observation obtained after the copy. -/
@[expose] public def SelectionReceipt.destination {bundle : Realization.Bundle}
    {outputs : Array (String × Artifact)} (r : SelectionReceipt bundle outputs) :
    PublicationEvidence.Receipt :=
  r.transfer.destination

/-- The verified origin checked the same exact artifacts. -/
public theorem SelectionReceipt.originRoots {bundle : Realization.Bundle}
    {outputs : Array (String × Artifact)} (r : SelectionReceipt bundle outputs) :
    r.origin.roots = outputs.map Prod.snd :=
  r.transfer.originRoots

/-- The verified destination checked the same exact artifacts. -/
public theorem SelectionReceipt.destinationRoots {bundle : Realization.Bundle}
    {outputs : Array (String × Artifact)} (r : SelectionReceipt bundle outputs) :
    r.destination.roots = outputs.map Prod.snd :=
  r.transfer.destinationRoots

/-- Every captured artifact and direct reference agrees with the origin. -/
public theorem SelectionReceipt.exactMetadata {bundle : Realization.Bundle}
    {outputs : Array (String × Artifact)} (r : SelectionReceipt bundle outputs) :
    sameMetadata r.origin.table r.destination.table = true :=
  r.transfer.exactMetadata

/-- A confirmed single-output transfer names the selected output and records
the verified origin and destination metadata for its exact closure. -/
public abbrev Receipt (bundle : Realization.Bundle) (name : String) (root : Artifact) :=
  SelectionReceipt bundle #[(name, root)]

/-- The bundle names this artifact's path as the selected output. -/
public theorem Receipt.reported {bundle : Realization.Bundle} {name : String} {root : Artifact}
    (r : Receipt bundle name root) : bundle.output? name = some root.path :=
  r.reportedAll (name, root) (by simp)

private def copyCaptured (bundle : Realization.Bundle) (name : String) (root : Artifact)
    (reported : bundle.output? name = some root.path) (nix : System.FilePath)
    (origin : PublicationEvidence.Receipt) (destination : Nix.Client)
    (destinationScope : Scope) : IO (Receipt bundle name root) := do
  let received ← transferCapturedMany #[root] nix origin destination destinationScope
    (bundle.copyTo nix destination name)
  return ⟨fun p hp => by
    simp only [Array.mem_singleton] at hp; subst hp; exact reported,
    by simpa only [Array.map_singleton] using received⟩

/-- Verify the expected outputs of an admitted realization bundle, copy their
joint closure, and check the destination against the captured exact origin closure. -/
public def copyOutputs (bundle : Realization.Bundle) (outputs : Array (String × Artifact))
    (nix : System.FilePath) (originScope : Scope) (destination : Nix.Client)
    (destinationScope : Scope) : IO (SelectionReceipt bundle outputs) := do
  unless originScope.storeDir == bundle.storeDir && destinationScope.storeDir == bundle.storeDir do
    throw (IO.userError "verified transfer requires a shared Nix store namespace")
  unless !outputs.isEmpty do
    throw (IO.userError "verified transfer requires at least one selected output")
  if reported : outputs.all (fun p => bundle.output? p.1 == some p.2.path) = true then
    let roots := outputs.map Prod.snd
    let origin ← PublicationEvidence.capture nix bundle.client originScope roots
    let received ← transferCapturedMany roots nix origin destination destinationScope
      (for (name, _) in outputs do bundle.copyTo nix destination name)
    have reportedAll : ∀ p ∈ outputs, bundle.output? p.1 = some p.2.path := by
      intro p hp
      exact beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp reported p hp)
    return ⟨reportedAll, received⟩
  else
    throw (IO.userError "an expected artifact path differs from the selected build output")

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
