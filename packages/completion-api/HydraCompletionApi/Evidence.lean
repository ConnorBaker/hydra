module

public import HydraCompletionApi.EvidencedCompletion
public import Init.System.IO

namespace Hydra.Completion

/-- Opt-in completion operations over an immutable success reference. The
caller supplies a trusted claimant identity and checks that the referenced
observation establishes its acceptance policy. Each committed success binds
its reference and outcome together. If the evidence is stored separately, the
service must preserve access to the referenced record under the same recovery contract.
An I/O failure can leave the guarded operation's effect uncertain.

Reading a success recovers the accepted historical reference. A caller seeking
current availability, retention, or authority at a mutable destination must
obtain evidence for that promise. -/
public structure EvidenceStore (OperationId Claimant Descriptor Reference : Type) where
  /-- Reserve an evidenced request generation. -/
  reserve : Key → IO Unit
  /-- Make or replay a grant of assignment authority. -/
  grant : Key → OperationId → GrantRecovery.Request Claimant Descriptor → IO GrantRecovery.Result
  /-- Read the pending dispatch for a known generation. -/
  dispatch : Key → IO (Option (GrantRecovery.Dispatch OperationId Claimant Descriptor))
  /-- Check authority and commit or replay the full decision. -/
  resolve : Key → Claimant → Authorized.Assignment → Evidenced.Decision Reference → IO Authorized.ResolveResult
  /-- Read the committed decision and its success reference. -/
  read : Key → IO (Evidenced.Observation Reference)

/-- Read the outcome for clients that only observe completion status. -/
public def EvidenceStore.readStatus (store : EvidenceStore OperationId Claimant Descriptor Reference)
    (key : Key) : IO Observation :=
  Evidenced.Observation.status <$> store.read key

end Hydra.Completion
