module

public import HydraStore.NamedReceipt

/-! Laws for confirmed named-receipt observations. -/

namespace Hydra.Store.NamedReceipt

open PublicationEvidence

/-- The destination reports the worker's metadata at every address. -/
public theorem Confirmed.metadata_eq {claim : Claim} (result : Confirmed claim) (address : String) :
    claim.table[address]? = result.retained.observation.table[address]? :=
  sameMetadata_lookup result.exactMetadata
