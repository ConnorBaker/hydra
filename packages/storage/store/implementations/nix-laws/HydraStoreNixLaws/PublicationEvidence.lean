module

public import HydraStore.PublicationEvidence
import all HydraStore.PublicationEvidence

/-! Digest invariance laws for Nix publication evidence. -/

namespace Hydra.Store.PublicationEvidence

/-- Changing only the order or repetition of edges preserves the digest.
The converse needs collision freedom on the two encoded observations. -/
public theorem closureSha256_eq {first second : Table} (same : sameObservation first second = true) :
    closureSha256 first = closureSha256 second := by
  unfold sameObservation sameMetadata at same
  unfold closureSha256
  rw [of_decide_eq_true same]
