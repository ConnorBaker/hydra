module

public import HydraWorker.ExecutionAuthority.Completion
public import HydraNixExecution.NativeResult
public import HydraStore.PublicationEvidence

/-! The native completion adapter either reads a matching historical
receipt or captures evidence from a new observation. Only the latter
branch calls the worker's resolution authority. -/

namespace Hydra.Agent.Grpc.Completion

open Hydra.Agent.ExecutionAuthority Hydra.Completion

open Hydra.Agent.Control (DispatchHandle Evidence)

/-- Worker-side durable publication hook executed on the freshly captured
local closure before committing terminal success to the reservation store. -/
public abbrev PublicationGate (mode : NativeResult.DescriptorMode) :=
  (handle : DispatchHandle) → Store.Realization.Bundle →
    NativeResult.Receipt handle mode → Store.PublicationEvidence.Receipt → IO Unit

/-- Capture the exact local closure once, run any configured
durable publication gate on it, and only then return the evidenced success
decision for the reservation guard. -/
public def classify (mode : NativeResult.DescriptorMode) (nix : System.FilePath)
    (publish : Option (PublicationGate mode)) (handle : DispatchHandle) (echo : Evidence)
    (reply : Except IO.Error Store.Realization.Bundle) :
    IO (Option (Evidenced.Decision ByteArray)) := do
  let .ok bundle := reply | return none
  let some (receipt, captured) ← NativeResult.captureWithClosureIn mode nix handle echo bundle
    | return none
  if let some gate := publish then gate handle bundle receipt captured
  return some (.succeeded receipt.encode)

end Hydra.Agent.Grpc.Completion
