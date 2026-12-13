module

public import HydraQueue.NamedRealizationConsumer
public import HydraStore.Retention
public import HydraWorker.Protocol.WorkerControl
public import HydraWorker.ExecutionAuthority.Core
public import HydraNix.Realization
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraNixExecution.NativeResult
import HydraNixExecution.NixExecutionBoundary.OutputRoot

/-!
Worker-local retention for a successful managed named realization.
The authority and its launch journal keep historical evidence after capacity
release. The trusted execution boundary recovers only checked joined results.
With protected Nix execution, the operator supplies the original boundary
directory and protection setting. The local Nix store protects the selected
path from ordinary GC starting at provisional registration. The first NAR
observation here cannot detect earlier replacement of bytes. Unprotected
outputs can also be collected before this call. The operator preserves the
ledger, execution boundary, store and one fixed registry together and
reserves this key namespace for this adapter.
-/

namespace Hydra.Controller.NamedRetention

open Hydra.Completion Hydra.Agent Hydra.Controller.NamedRealizationConsumer
open Hydra.Store Hydra.Agent.ExecutionAuthority

private def joined {id : Identity} (ledger : Ledger id)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Recovery.ExecutionIdentity × Authorized.Assignment × Realization.Bundle) := do
  ledger.verify
  let store := ledger.store.authority
  let .terminal assignment .succeeded ← store.authority call.key
    | throw (IO.userError "expected a successful named realization")
  let .granted grant ← WorkerDispatch.recover store call
    | throw (IO.userError "missing exact named grant")
  let handle := grant.handle
  unless handle.dispatch.assignment == assignment do
    throw (IO.userError "named grant did not win the terminal assignment")
  unless (← ledger.journal.read handle.key handle.dispatch) == .retiredClaimed do
    throw (IO.userError "expected a retired managed launch claim")
  let some journal := ledger.journal.managed
    | throw (IO.userError "expected a managed launch journal")
  let some claim ← journal.read handle.key handle.dispatch
    | throw (IO.userError "missing managed launch claim")
  unless claim.identity == boundary.identity handle && claim.quiescence.isSome do
    throw (IO.userError "expected a quiescent claim at the original boundary")
  let some recover := boundary.recoverResult
    | throw (IO.userError "managed boundary cannot recover results")
  boundary.pinLedger store.lineage
  let some bundle ← recover claim.identity handle
    | throw (IO.userError "missing checked joined output")
  return (claim.identity, assignment, bundle)

/-- Recover the winning assignment and exact checked output at the original
managed boundary, including after settlement. This lookup does not acquire
a hold or create, repair or release any store root. -/
public def selection {id : Identity} (ledger : Ledger id)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence) := do
  unless id.domain == "hydra_resource_reserved" && id.history.length == 64 do
    throw (IO.userError "expected a named SQLite reservation history")
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret call.request.descriptor)
  let (identity, assignment, bundle) ← joined ledger boundary call
  let some output := NativeResult.evidenceOf bundle
    | throw (IO.userError "expected a single selected output")
  unless work.derivationPath == output.derivationPath && work.outputName == output.outputName &&
      work.outputPath.all (· == output.outputPath) && work.originStore.isSome &&
      work.targetStore == some bundle.client.store && work.storeDir == some bundle.storeDir.toString &&
      registry.client.store == bundle.client.store && registry.storeDir == bundle.storeDir do
    throw (IO.userError "joined output or local registry does not match the named selection")
  return (identity, assignment, output)

/-- A named generation has exactly one immutable terminal assignment. -/
public def retentionKey (id : Identity) (key : Key) : String :=
  s!"named-{id.history}-{key.request}-{key.generation}"

/-- Verify the live selected closure and register a recoverable indirect root.
Retry the exact call after an uncertain reply. Supply the original reference
when known to require that same binding, including across process restarts.
For a boundary configured to require protected transcripts, supply its
directory to hand over the provisional build root. Once absent, only an
already active exact retention can satisfy that retry. The returned
observation is separate from the historical completion. This
operation neither releases registry roots nor changes execution or grant state. -/
public def retain {id : Identity} (ledger : Ledger id)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (reference : Option ByteArray := none) (handover : Option System.FilePath := none) :
    IO Retention.Retained := do
  let (identity, _, output) ← selection ledger boundary registry call
  let key := retentionKey id call.key
  let tag := Lean.Json.compress (Lean.toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat))
  let (root, evidence) ← PublicationEvidence.captureAt registry.nix registry.client
    ⟨registry.destination, tag, registry.storeDir⟩ output.outputPath
  ledger.verify
  if let some directory := handover then
    unless ← NixExecutionBoundary.OutputRoot.present directory identity output.outputName
        output.outputPath registry.client do
      -- Another handoff may have finished before our check. A manifest
      -- alone cannot explain the loss of the provisional root.
      let some bytes ← registry.lookupReference key
        | throw (IO.userError "missing provisional root before retention")
      unless reference.all (· == bytes) && (← registry.matchesReference key bytes #[root]) do
        throw (IO.userError "retention reference does not match the named result")
      let .retained current ← registry.observeReference bytes tag
        | throw (IO.userError "missing active retention after provisional root removal")
      ledger.verify
      return current
  let retained ← match reference with
    | none => registry.ensure key evidence
    | some bytes => do
      unless ← registry.matchesReference key bytes #[root] do
        throw (IO.userError "retention reference does not match the named result")
      let .retained live ← registry.resumeReference bytes tag (some #[root])
        | throw (IO.userError "named retention binding is missing or released")
      pure live
  if let some directory := handover then
    registry.withRetained key retained do
      ledger.verify
      NixExecutionBoundary.OutputRoot.release directory identity output.outputName
        output.outputPath registry.client
  ledger.verify
  return retained

end Hydra.Controller.NamedRetention
