module

public import HydraNixExecution.NativeResult
public import HydraCompletionApi.ReservedEvidence
public import HydraDelivery.RetainedPublication.Nix
public import HydraWorker.WorkerDispatch
import HydraStore.ArtifactTransfer

/-! Publish an already completed native realization while preserving its
historical result. Current artifact retention requires a separate check. -/

namespace Hydra.Controller.NativePublication

open Lean Hydra.Agent Hydra.Completion Hydra.Store
open Hydra.Completion.GrantRecovery (Dispatch)

-- A private constructor by itself is accessible to the constructor tactic.
-- Keep creation of these capabilities local to this module and its adapters.
private structure Box (α : Type) where
  carrier : Type
  wrap : α → carrier
  get : carrier → α
  get_wrap : ∀ x, get (wrap x) = x

private opaque box (α : Type) : Box α := ⟨α, id, id, fun _ => rfl⟩

private structure Success where
  lineage : Option LedgerLineage
  handle : NativeResult.Dispatch
  receipt : NativeResult.Receipt handle

/-- A native result read from the terminal assignment and exact original grant.
This observation alone cannot authorize retention in another ledger. -/
public def Completed := (box Success).carrier

/-- The original launch accepted by the reservation authority. -/
public def Completed.handle (completed : Completed) : NativeResult.Dispatch :=
  ((box Success).get completed).handle

/-- The receipt the authority committed for this launch. -/
public def Completed.receipt (completed : Completed) : NativeResult.Receipt completed.handle :=
  ((box Success).get completed).receipt

/-- Recover an exact historical success before performing any destination work.
Only the assignment from the original proposal can supply the receipt. -/
public def readCompleted (store : ReservedEvidenceStore UInt64 UInt64 String ByteArray)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) : IO (Completion.Observation × Option Completed) := do
  let authority ← store.authority call.key
  let status := authority.observe
  let .terminal assignment .succeeded := authority | return (status, none)
  let .terminal (.succeeded bytes) ← store.read call.key | return (status, none)
  let .granted grant ← WorkerDispatch.recover store call | return (status, none)
  unless grant.handle.dispatch.assignment == assignment do return (status, none)
  let some receipt := NativeResult.read grant.handle bytes | return (status, none)
  return (status, some ((box Success).wrap ⟨store.lineage, grant.handle, receipt⟩))

private structure Adapter where
  lineage : LedgerLineage
  read : Completed → IO (Option ByteArray)
  commit : Completed → ByteArray → IO Bool
  destinationBinding : Option String

/-- An adapter to the same protected history as the original reservation.
Only a verified publication may submit a reference for commitment. -/
public def Journal := (box Adapter).carrier

private def Journal.openAdapter (lineage : LedgerLineage) (read : Completed → IO (Option ByteArray))
    (commit : Completed → ByteArray → IO Bool) (destinationBinding : Option String := none) : Journal :=
  (box Adapter).wrap ⟨lineage, read, commit, destinationBinding⟩

/-- Observe a committed reference only after confirming the exact original
terminal receipt and grant in this ledger. Missing history is an error.
Only an existing terminal success without a publication returns none. -/
public def Journal.read (journal : Journal) (result : Completed) : IO (Option ByteArray) := do
  let adapter := (box Adapter).get journal
  let some original := ((box Success).get result).lineage
    | throw (IO.userError "native publication requires a pinned completion ledger")
  unless original.domain == adapter.lineage.domain && original.identity == adapter.lineage.identity do
    throw (IO.userError "native publication belongs to another completion ledger")
  adapter.read result

/-- Deployment-selected origin route and colocated retaining store. -/
public structure Config where
  /-- The gateway-accessible route to the selected worker's realized artifacts. -/
  sourceStore : String
  /-- Logical identity reported for the receiving store. -/
  destination : String
  /-- The retaining Nix store selector. -/
  store : String
  /-- Persistent directory for the destination's indirect roots and bindings. -/
  rootDirectory : System.FilePath
  /-- Unique namespace among native publication authorities using this directory. -/
  authority : Nat
  deriving FromJson, ToJson

private structure Receiving where
  config : Config
  registry : Retention.Registry

/-- Supply verified transfer and retention, without release authority. -/
public def Destination := (box Receiving).carrier

private def Destination.data (destination : Destination) : Receiving :=
  (box Receiving).get destination

/-- Open the configured retaining destination. The source selector must
reach the worker's result store or a trusted replica of its exact artifacts. -/
public def openDestination (nix nixStore storeDir : System.FilePath) (config : Config) : IO Destination := do
  unless !config.sourceStore.trimAscii.isEmpty && config.authority < UInt64.size do
    throw (IO.userError "native publication requires an origin route and a uint64 authority namespace")
  let (registry, _) ← Retention.openLocal nix ⟨nixStore, config.store⟩ config.rootDirectory
    config.destination storeDir
  let config := { config with rootDirectory := registry.directory }
  return (box Receiving).wrap ⟨config, registry⟩

/-- The identifier an observer sees for the receiving store. -/
public def Destination.name (destination : Destination) : String := destination.data.config.destination

/-- Bind this policy before handing out native publication operations. -/
public def Destination.binding (destination : Destination) : String := (toJson destination.data.config).compress

private def Journal.checkDestination (journal : Journal) (destination : Destination) : IO Unit := do
  if let some binding := ((box Adapter).get journal).destinationBinding then
    unless binding == destination.binding do
      throw (IO.userError "native publication journal belongs to another destination policy")

private def Destination.operationKey (destination : Destination) (result : Completed) : String :=
  s!"native-{RetainedPublication.nixKey destination.data.config.authority.toUInt64
    result.handle.key result.handle.dispatch.operation}"

private def observation : IO String := do
  return (toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress

private structure Checked (destination : Destination) (result : Completed) where
  retained : Retention.Retained
  exactRoot : retained.observation.roots = #[result.receipt.result.artifact]
  exactClosure : result.receipt.closureSha256?.all
    (· == PublicationEvidence.closureSha256 retained.observation.table) = true

/-- A live retained observation for this destination and completed result.
Another dispatch may have produced the same artifact without retaining it. -/
public def Current (destination : Destination) (result : Completed) :=
  (box (Checked destination result)).carrier

/-- The read of the original retained binding at this destination. -/
public def Current.retained {destination : Destination} {result : Completed}
    (current : Current destination result) : Retention.Retained :=
  ((box (Checked destination result)).get current).retained

/-- The observation checked the exact root path, NAR hash and size. -/
public theorem Current.exactRoot {destination : Destination} {result : Completed}
    (current : Current destination result) :
    current.retained.observation.roots = #[result.receipt.result.artifact] :=
  ((box (Checked destination result)).get current).exactRoot

/-- For a version 2 worker receipt the live observation has the committed
closure digest. Identifying tables requires collision freedom on this pair. -/
public theorem Current.closure_digest {destination : Destination} {result : Completed}
    (current : Current destination result) {digest : String}
    (recorded : result.receipt.closureSha256? = some digest) :
    digest = PublicationEvidence.closureSha256 current.retained.observation.table := by
  have matched := ((box (Checked destination result)).get current).exactClosure
  rw [recorded, Option.all_some, beq_iff_eq] at matched
  exact matched

private def Destination.checkNamespace (destination : Destination) (result : Completed) : IO Unit := do
  unless result.receipt.result.storeDir == destination.data.registry.storeDir.toString do
    throw (IO.userError "native result uses a different store directory")

private def Destination.observeReference (destination : Destination) (result : Completed)
    (reference : ByteArray) : IO (Option (Current destination result)) := do
  let handle ← IO.ofExcept (Retention.Handle.decodeReference reference)
  unless handle.reference == reference && handle.key == destination.operationKey result do
    throw (IO.userError "publication reference belongs to a different native dispatch")
  let .retained retained ← destination.data.registry.observe handle (← observation) | return none
  if checked : retained.observation.roots = #[result.receipt.result.artifact] ∧
      result.receipt.closureSha256?.all (· == PublicationEvidence.closureSha256 retained.observation.table) = true then
    return some ((box (Checked destination result)).wrap ⟨retained, checked.1, checked.2⟩)
  throw (IO.userError "retained closure differs from the native result")

private def Destination.transfer (destination : Destination) (result : Completed) : IO PublicationEvidence.Receipt := do
  let historical := result.receipt.result
  let registry := destination.data.registry
  let tag ← observation
  let origin : PublicationEvidence.Scope := ⟨historical.targetStore, tag, registry.storeDir⟩
  let receiving : PublicationEvidence.Scope := ⟨destination.name, tag, registry.storeDir⟩
  let copied ← VerifiedTransfer.copyArtifact registry.nix
    ⟨registry.client.executable, destination.data.config.sourceStore⟩ origin registry.client receiving
    historical.artifact result.receipt.closureSha256?
  return copied.destination

private def Destination.proposal (destination : Destination) (result : Completed) :
    IO (Option (Evidenced.Decision ByteArray)) := do
  let key := destination.operationKey result
  let retention : RetainedPublication.Retention (Dispatch UInt64 UInt64 String)
      PublicationEvidence.Receipt ByteArray (Current destination result) := {
    prepared := fun _ _ => do
      let some reference ← destination.data.registry.lookupReference key | return none
      unless ← destination.data.registry.matchesReferenceWithClosure key reference
          #[result.receipt.result.artifact] result.receipt.closureSha256? do
        throw (IO.userError "prepared closure differs from the native result")
      let _ ← destination.data.registry.resumeReference reference (← observation) (some #[result.receipt.result.artifact])
      return some reference
    prepare := fun _ _ publication => do
      let retained ← destination.data.registry.ensure key publication
      return retained.handle.reference
    observe := destination.observeReference result }
  RetainedPublication.propose retention result.handle.key result.handle.dispatch (some <$> destination.transfer result)

/-- Finish a publication or replay its previously committed link. A lost reply
may leave a prepared root or the committed link. Replaying after a committed
link checks its immutable binding and receiving store policy without requiring
a live GC root, reaching the source store, or installing a replacement root. -/
public def publish (journal : Journal) (destination : Destination) (result : Completed) : IO Bool := do
  journal.checkDestination destination
  destination.checkNamespace result
  let key := destination.operationKey result
  if let some committed ← journal.read result then
    unless ← destination.data.registry.matchesReferenceWithClosure key committed
        #[result.receipt.result.artifact] result.receipt.closureSha256? do
      throw (IO.userError "native publication differs from the historical retention binding")
    return true
  let some (.succeeded reference) ← destination.proposal result
    | return false
  ((box Adapter).get journal).commit result reference

/-- Read-only check for current retention. An unavailable destination or
unregistered indirect root leaves the first native result intact. -/
public def observe (journal : Journal) (destination : Destination) (result : Completed) :
    IO (Option (Current destination result)) := do
  journal.checkDestination destination
  destination.checkNamespace result
  let some reference ← journal.read result | return none
  destination.observeReference result reference

/-- A current observation together with its exact winning result. Keep
the handle and NAR identity until the complete selection is checked. -/
public structure Member where
  /-- The receiving policy used for this row. -/
  destination : Destination
  /-- The winner whose journal supplied the reference. -/
  result : Completed
  /-- The original live observation for this winner. -/
  current : Current destination result

/-- Confirm every retained handle under the same registry lock. Check
roots in handle order, including aliases, and compare the earlier rows
with the merged table up to ordering and repetition of direct edges.
The caller must authenticate the complete selection and supply a stable
physical store and trust policy during the receiving commands. -/
public def Destination.observeFamily (destination : Destination) (members : Array Member) :
    IO (Option PublicationEvidence.Receipt) := do
  let registry := destination.data.registry
  unless members.all (fun m => m.destination.binding == destination.binding &&
      m.current.retained.handle.key == destination.operationKey m.result) do return none
  let handles := members.map (·.current.retained.handle)
  let some (receipt, _) ← registry.observeSelectedWithAttachments handles (← observation)
    | return none
  unless receipt.roots = members.map (·.result.receipt.result.artifact) do return none
  unless members.all (fun m => m.current.retained.original.toList.all fun (path, row) =>
      receipt.table[path]?.map PublicationEvidence.Metadata.normalized == some row.normalized) do
    return none
  return some receipt

end Hydra.Controller.NativePublication
