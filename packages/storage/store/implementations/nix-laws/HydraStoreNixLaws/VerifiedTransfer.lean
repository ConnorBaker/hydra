module

public import HydraStore.VerifiedTransfer
public import HydraStoreNixLaws.ArtifactTransfer
import all HydraStore.ArtifactTransfer

/-! Laws for verified output transfers. -/

namespace Hydra.Store.VerifiedTransfer

open PublicationEvidence

private def Receipt.artifact {bundle : Realization.Bundle} {name : String} {root : Artifact}
    (receipt : Receipt bundle name root) : ArtifactReceipt root :=
  ⟨receipt.origin, receipt.destination, receipt.originRoots, receipt.destinationRoots, receipt.exactMetadata⟩

/-- The completed transfer preserves the origin metadata binding at every
address in the confirmed destination table. -/
public theorem Receipt.metadata_eq {bundle : Realization.Bundle} {name : String}
    {root : Artifact} (receipt : Receipt bundle name root) (address : String) :
    receipt.origin.table[address]? = receipt.destination.table[address]? :=
  receipt.artifact.metadata_eq address

/-- The named output has a usable exact closure in a destination view that
coherently interprets the post-transfer observation. Retention adds a
separate guarantee at later observations. -/
public theorem Receipt.confirms {bundle : Realization.Bundle} {name : String}
    {root : Artifact} (receipt : Receipt bundle name root)
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact} (coherent : Coherent receipt.destination.table declared resolution accepted) :
    bundle.output? name = some root.path ∧
      AddressedClosure.usable declared resolution accepted {root} :=
  ⟨receipt.reported, receipt.artifact.usable coherent⟩
