module

public import HydraStore.Retention

/-! Laws for retained store closures. -/

namespace Hydra.Store.Retention

open PublicationEvidence

/-- Looking up any address in the verified observation gives the metadata
originally recorded for the retention operation. -/
public theorem Retained.metadata_eq (retained : Retained) (address : String) :
    retained.original[address]? = retained.observation.table[address]? :=
  sameMetadata_lookup retained.exactMetadata

/-- The current receipt justifies usability under a coherent view. Keeping
the root live and preserving store contents through an interval are separate
deployment premises. -/
public theorem Retained.usable (retained : Retained) {declared : Artifact → Set String}
    {resolution : String → Option Artifact} {accepted : Set Artifact}
    (coherent : Coherent retained.observation.table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted
      {root | root ∈ retained.observation.roots} :=
  retained.observation.usable coherent
