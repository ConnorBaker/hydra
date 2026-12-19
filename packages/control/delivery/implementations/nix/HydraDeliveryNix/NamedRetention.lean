module

public import HydraQueue.NamedRealizationConsumer
public import HydraStore.Retention
public import HydraWorkerApi.Protocol.WorkerControl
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

/-- The independently expected winner. Keep the predecessor comparison in
the proposal even though the execution handle omits it. -/
public structure Target where
  /-- Pinned reservation family, history and worker activation. -/
  reservation : Identity
  /-- The entire proposal whose original receipt must match. -/
  proposal : Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- The successful terminal assignment in this generation. -/
  assignment : Authorized.Assignment
  deriving DecidableEq

/-- Project a target to the exact binding used by the execution boundary. -/
public def Target.handle (target : Target) : Control.DispatchHandle :=
  let call := target.proposal
  ⟨call.key, call.operation, call.request.claimant, target.assignment, call.request.descriptor⟩

/-- Data from a successful authority read. This record is not self-authenticating.
An adapter must preserve the complete reply and authenticate its origin. -/
public structure Retired where
  /-- The exact grant recovered from the original history. -/
  target : Target
  /-- The durable drain observation for this managed occurrence. -/
  quiet : Recovery.Quiescence

/-- Read the successful grant and its retired managed claim without invoking
the executor. No direct permission observation supplies a managed claim. -/
public def readRetired {id : Identity} (ledger : Ledger id)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) : IO Retired := do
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
  let some evidence := claim.quiescence
    | throw (IO.userError "expected a quiescent claim at the original boundary")
  return ⟨⟨id, call, assignment⟩, claim.identity, evidence⟩

/-- A correlated observation for one independently expected grant and
executor. Equality alone does not authenticate the authority read. -/
public abbrev Checked (target : Target)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle) :=
  { r : Retired // r.target = target ∧ r.quiet.identity = boundary.identity target.handle }

/-- Reject a different proposal, assignment, activation, boundary or
occurrence before touching the execution ledger or looking up a result. -/
public def checkRetired (target : Target)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle) (r : Retired) :
    Option (Checked target boundary) :=
  if h : r.target = target ∧ r.quiet.identity = boundary.identity target.handle then
    some ⟨r, h⟩
  else none

private def recoverChecked (target : Target)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (lineage : Option LedgerLineage) (checked : Checked target boundary) :
    IO Realization.Bundle := do
  unless origin lineage == some (target.reservation.domain, target.reservation.history) do
    throw (IO.userError "named recovery ledger differs from the winning history")
  let some recover := boundary.recoverResult
    | throw (IO.userError "managed boundary cannot recover results")
  boundary.pinLedger lineage
  let some bundle ← recover checked.val.quiet.identity target.handle
    | throw (IO.userError "missing checked joined output")
  return bundle

private def joined {id : Identity} (ledger : Ledger id)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Recovery.ExecutionIdentity × Authorized.Assignment × Realization.Bundle) := do
  let receipt ← readRetired ledger call
  let target : Target := ⟨id, call, receipt.target.assignment⟩
  let some checked := checkRetired target boundary receipt
    | throw (IO.userError "expected a quiescent claim at the original boundary")
  let bundle ← recoverChecked target boundary ledger.store.authority.lineage checked
  return (receipt.quiet.identity, target.assignment, bundle)

private def selectionVia (id : Identity) (registry : Retention.Registry)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (fetch : IO (Recovery.ExecutionIdentity × Authorized.Assignment × Realization.Bundle)) :
    IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence) := do
  unless id.domain == "hydra_resource_reserved" && id.history.length == 64 do
    throw (IO.userError "expected a named reservation wire history")
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret call.request.descriptor)
  let (identity, assignment, bundle) ← fetch
  let some output := NativeResult.evidenceOf bundle
    | throw (IO.userError "expected a single selected output")
  unless work.derivationPath == output.derivationPath && work.outputName == output.outputName &&
      work.outputPath.all (· == output.outputPath) && work.originStore.isSome &&
      work.targetStore == some bundle.client.store && work.storeDir == some bundle.storeDir.toString &&
      registry.client.store == bundle.client.store && registry.storeDir == bundle.storeDir do
    throw (IO.userError "joined output or local registry does not match the named selection")
  return (identity, assignment, output)

/-- Recover the winning assignment and exact checked output at the original
managed boundary, including after settlement. This lookup does not acquire
a hold or create, repair or release any store root. -/
public def selection {id : Identity} (ledger : Ledger id)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence) :=
  selectionVia id registry call (joined ledger boundary call)

/-- A named generation has exactly one immutable terminal assignment. -/
public def retentionKey (id : Identity) (key : Key) : String :=
  s!"named-{id.history}-{key.request}-{key.generation}"

private def retainVia (id : Identity) (registry : Retention.Registry)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (reference : Option ByteArray) (handover : Option System.FilePath) (verify : IO Unit)
    (fetch : IO (Recovery.ExecutionIdentity × Authorized.Assignment × Protocol.WorkerControl.Evidence))
    (expected : Option PublicationEvidence.Artifact := none) : IO Retention.Retained := do
  let (identity, _, output) ← fetch
  let key := retentionKey id call.key
  let tag := Lean.Json.compress (Lean.toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat))
  let (root, evidence) ← PublicationEvidence.captureAt registry.nix registry.client
    ⟨registry.destination, tag, registry.storeDir⟩ output.outputPath
  unless expected.all (· == root) do throw (IO.userError "named source differs from terminal artifact")
  verify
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
      verify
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
      verify
      NixExecutionBoundary.OutputRoot.release directory identity output.outputName
        output.outputPath registry.client
  verify
  return retained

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
    IO Retention.Retained :=
  retainVia id registry call reference handover ledger.verify (selection ledger boundary registry call)

/-- A trusted remote authority must return the exact retired winner. Check
its boundary against the local journal before opening the retained result.
Require the same protected root handover on every retry. -/
public def retainRemote (target : Target) (receipt : Retired) (lineage : LedgerLineage)
    (boundary : ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (directory : System.FilePath) (reference : Option ByteArray) :
    IO Retention.Retained := do
  let some checked := checkRetired target boundary receipt
    | throw (IO.userError "retired grant or managed execution identity changed")
  let fetch := do
    let bundle ← recoverChecked target boundary (some lineage) checked
    pure (receipt.quiet.identity, target.assignment, bundle)
  retainVia target.reservation registry target.proposal reference (some directory) lineage.verify
    (selectionVia target.reservation registry target.proposal fetch)

/-- For a trusted retired assignment, accept only the original joined
result and protect its terminal NAR before releasing the provisional root.
The reader must check the retained ledger and exact execution identity. -/
public def retainOriginal (target : Target) (quiet : Recovery.Quiescence)
    (recover : Recovery.ExecutionIdentity → Control.DispatchHandle → IO (Option Realization.Bundle))
    (verify : IO Unit) (registry : Retention.Registry) (directory : System.FilePath)
    (expected : PublicationEvidence.Artifact) : IO Retention.Retained := do
  let reference ← registry.lookupReference (retentionKey target.reservation target.proposal.key)
  let fetch := do
    let some bundle ← recover quiet.identity target.handle
      | throw (IO.userError "missing original managed output")
    pure (quiet.identity, target.assignment, bundle)
  retainVia target.reservation registry target.proposal reference (some directory) verify
    (selectionVia target.reservation registry target.proposal fetch) (some expected)

end Hydra.Controller.NamedRetention
