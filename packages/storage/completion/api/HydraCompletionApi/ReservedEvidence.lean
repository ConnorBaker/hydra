module

public import HydraCompletionApi.Reserved

namespace Hydra.Completion

/-- Reserve capacity and assignment in one authority whose success records
retain the exact accepted evidence. Resolving a request leaves all holds
unchanged. An exact settlement separately releases the physical attempt's hold,
including after a successor takes over. An I/O failure may hide either commit.
Callers validate the evidence and establish physical quiescence for settlement. -/
public abbrev ReservedEvidenceStore (OperationId Claimant Descriptor Reference : Type) :=
  ReservedStore OperationId Claimant Descriptor (Evidenced.Decision Reference)
    (Evidenced.Observation Reference)

/-- Observe legacy status without gaining permission to commit an unreferenced success. -/
public def ReservedEvidenceStore.readStatus
    (store : ReservedEvidenceStore OperationId Claimant Descriptor Reference) (key : Key) :
    IO Observation :=
  Evidenced.Observation.status <$> store.read key

end Hydra.Completion
