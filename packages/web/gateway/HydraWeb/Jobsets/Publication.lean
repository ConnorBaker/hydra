module

public import HydraWebLocal.Jobsets
public import HydraDelivery.PublicationDispatch
public import HydraDelivery.RetainedPublication.Nix
public import HydraAdmission.SharedRealization
public import HydraCompletionSQLite.Evidence
import HydraDelivery.ManagedPublication
import HydraStore.VerifiedTransfer

/-! The SQLite jobset gateway can require a verified receiving closure and
persist its retention reference with the success decision. -/

namespace Hydra.Web.Jobsets.Publication

open Lean Hydra.Completion Hydra.Controller
open Hydra.Store
open Hydra.Completion.GrantRecovery (Dispatch)

/-- Operator configuration for the colocated publication destination. -/
public structure Config where
  destination : String
  store : String
  rootDirectory : System.FilePath
  authority : Nat
  deriving FromJson, ToJson

private abbrev Work := Dispatch UInt64 UInt64 String
private abbrev Retainer := RetainedPublication.Retention Work PublicationEvidence.Receipt ByteArray Retention.Retained

/-- Transfer and retention preparation for one configured destination.
The gateway receives no authority to release the registered roots. -/
public structure Destination where
  private mk ::
  private config : Config
  private tools : Tools
  private registry : Retention.Registry
  private retention : Retainer
  /-- Stable destination binding persisted by the work registry. -/
  binding : ByteArray

/-- The unreserved gateway's evidence history and publication destination. -/
public structure Gateway where
  private mk ::
  private destination : Destination
  private completion : SQLiteEvidence.FreshStore

private def observation : IO String := do
  return (toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat)).compress

private def Config.client (config : Config) (tools : Tools) : Nix.Client :=
  ⟨tools.nixStore, config.store⟩

/-- Open the designated local publication store.
The registry policy persists `binding` before accepting work. Each registry
uses a different authority namespace if it shares the root directory. -/
public def openDestination (tools : Tools) (config : Config) : IO Destination := do
  unless config.authority < UInt64.size do
    throw (IO.userError "the publication authority number must fit in 64 bits")
  let (registry, _) ← Retention.openLocal tools.nix (config.client tools) config.rootDirectory
    config.destination tools.storeDir
  let config := { config with rootDirectory := ← IO.FS.realPath config.rootDirectory }
  let binding := (Json.mkObj [("destination", toJson config), ("storeDir", toJson tools.storeDir)]).compress.toUTF8
  return ⟨config, tools, registry, RetainedPublication.nixRetention registry config.authority.toUInt64 observation, binding⟩

/-- Open unreserved evidenced completion and its designated local store. -/
public def openGateway (sqlite database : System.FilePath) (tools : Tools) (config : Config) :
    IO Gateway := do
  return ⟨← openDestination tools config, ← SQLiteEvidence.openFresh sqlite database⟩

/-- Stable binding that the work registry must check on reopen. -/
public def Gateway.binding (gateway : Gateway) : ByteArray := gateway.destination.binding

private def descriptor (admission : Admission) : String :=
  (Json.mkObj [("invocation", toJson admission.source.id), ("name", toJson admission.selection.name),
    ("derivation", toJson admission.job.drvPath),
    ("output", toJson admission.selection.output),
    ("path", toJson ((admission.job.outputs.find? (·.1 == admission.selection.output)).bind Prod.snd))]).compress

/-- The exact selected work bound by a reserved grant. The origin and ordinal
come from the immutable report registration. -/
public def describe (origin : String) (ordinal : Nat) (admission : Admission) :
    PublicationDispatch.Description :=
  ⟨admission.job.drvPath, origin, ordinal, admission.selection.name, admission.selection.output,
    (admission.job.outputs.find? (·.1 == admission.selection.output)).bind Prod.snd⟩

/-- Acquire a fresh first grant for the registered selection. Replayed
assignments grant no permission to call the realization backend. -/
public def Gateway.acquire (gateway : Gateway) (key : Key) (admission : Admission) :
    IO (Option (Dispatch UInt64 UInt64 String)) :=
  gateway.completion.assign key (descriptor admission)

/-- Evidence attached to a reserved preparation. The selector identifies
the worker observation, which can differ from the evaluator's store.
Only the selected output has a verified NAR identity in this observation. -/
public structure Origin where
  version : Nat
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Nat
  descriptor : String
  workerStore : String
  observation : String
  outputs : Array (String × String)
  path : String
  narHash : String
  narSize : Nat
  deriving FromJson, ToJson

/-- Check the exact winning assignment and transferred artifact. The
unprojected report must have distinct names and contain the selected
path exactly once. The observation tag identifies a single capture. -/
@[expose] public def Origin.supports (origin : Origin) (key : Key) (winner : Dispatch UInt64 UInt64 String)
    (output : String) (root : PublicationEvidence.Artifact) : Prop :=
  origin.version = 1 ∧ (⟨origin.request, origin.generation⟩ : Key) = key ∧
    ⟨origin.operation, origin.claimant, origin.assignment, origin.descriptor⟩ = winner ∧
    ⟨origin.path, origin.narHash, origin.narSize⟩ = root ∧
    origin.observation ≠ "" ∧
    (Std.HashSet.ofArray (origin.outputs.map Prod.fst)).size = origin.outputs.size ∧
    origin.outputs.filter (·.1 == output) = #[(output, root.path)]

public instance (origin : Origin) (key : Key) (winner : Dispatch UInt64 UInt64 String)
    (output : String) (root : PublicationEvidence.Artifact) :
    Decidable (origin.supports key winner output root) := by
  unfold Origin.supports
  infer_instance

/-- An attached observation cannot support two different winning
assignments or two different artifacts for this output. -/
public theorem Origin.supports_unique {origin : Origin} {key winner winner' output root root'}
    (first : origin.supports key winner output root)
    (second : origin.supports key winner' output root') :
    winner = winner' ∧ root = root' := by
  obtain ⟨_, _, dispatch, artifact, _⟩ := first
  obtain ⟨_, _, dispatch', artifact', _⟩ := second
  exact ⟨dispatch.symm.trans dispatch', artifact.symm.trans artifact'⟩

private def Destination.transfer (destination : Destination) (admission : Admission)
    (realized : ObservedRealization admission) :
    IO ((root : PublicationEvidence.Artifact) ×
      VerifiedTransfer.Receipt realized.bundle admission.selection.output root) := do
  let bundle := realized.bundle
  let tag ← observation
  let origin : PublicationEvidence.Scope := ⟨bundle.client.store, tag, destination.tools.storeDir⟩
  let receiving : PublicationEvidence.Scope := ⟨destination.config.destination, tag, destination.tools.storeDir⟩
  VerifiedTransfer.copyObserved bundle admission.selection.output destination.tools.nix
    origin (destination.config.client destination.tools) receiving

private def Destination.reserved (destination : Destination) :
    RetainedPublication.Retention Work (PublicationEvidence.Receipt × Origin) ByteArray Retention.Retained where
  prepared := destination.retention.prepared
  observe := destination.retention.observe
  prepare key dispatch publication := do
    let name := RetainedPublication.nixKey destination.config.authority.toUInt64 key dispatch.operation
    let retained ← destination.registry.ensure name publication.1 (some (toJson publication.2).compress)
    return retained.handle.reference

/-- Prepare a guarded success proposal from an exact reserved launch and
returned realization. Check the report attribution before copying or pinning.
The reservation authority still decides and settles the proposal. -/
public def Destination.propose (destination : Destination)
    (lease : SharedRealization.Lease (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray))
    (origin : String) (ordinal : Nat) (admission : Admission)
    (realized : ObservedRealization admission) : IO (Option (Evidenced.Decision ByteArray)) :=
  PublicationDispatch.propose destination.reserved lease.key lease.dispatch
    (describe origin ordinal admission) do
      let ⟨root, transfer⟩ ← destination.transfer admission realized
      let source : Origin := ⟨1, lease.key.request, lease.key.generation, lease.dispatch.operation,
        lease.dispatch.claimant, lease.dispatch.assignment, lease.dispatch.descriptor,
        transfer.origin.selector, transfer.origin.scope.observation, realized.bundle.reportedOutputs,
        root.path, root.narHash, root.narSize⟩
      unless source.supports lease.key lease.dispatch admission.selection.output root do
        throw (IO.userError "the original build report does not identify the transferred output")
      return some (transfer.destination, source)

/-- Recover the original guarded decision or resume an exact retained
preparation without launching work. The pool supplies the dispatch for the
same generation and complete descriptor. -/
public def Destination.recover (destination : Destination)
    (pool : SharedRealization.Pool (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray))
    (key : Key) (expected : PublicationDispatch.Description) : IO Bool :=
  pool.recoverCompleted key expected.encode fun dispatch => do
    match ← pool.read key with
    | .terminal (.succeeded reference) => return some (.succeeded reference)
    | .terminal .failed => return some .failed
    | .terminal .cancelled | .unknown => return none
    | .pending => PublicationDispatch.propose destination.retention key dispatch expected (pure none)

private def Gateway.finish (gateway : Gateway) (key : Key) (admission : Admission)
    (produce : Option (IO PublicationEvidence.Receipt)) : IO (Option String) := do
  let history := gateway.completion.history
  let expected := descriptor admission
  let forAdmission := { history with dispatch := fun key => do
    let some dispatch ← history.dispatch key | return none
    unless dispatch.descriptor == expected do
      throw (IO.userError "the recovered publication grant belongs to different work")
    return some dispatch }
  let attempted ← RetainedPublication.run forAdmission gateway.destination.retention key (fun _ _ => produce.mapM id)
  match attempted.result with
  | .pollFailed cause | .workFailed _ cause | .checkFailed _ _ cause => return some cause.toString
  | .rejectedEvidence _ _ => return some "The receiving closure's current retention could not be confirmed"
  | .resolutionAttempted _ _ (.error cause) => return some cause.toString
  | .resolutionAttempted _ _ (.ok .committed) | .resolutionAttempted _ _ (.ok .alreadyCommitted) => return none
  | .resolutionAttempted _ _ (.ok _) => return some "The completion authority refused the retained reference"
  | .noDispatch | .missingEvidence _ => return none

/-- Transfer and retain the exact accepted realization, then propose success. -/
public def Gateway.complete (gateway : Gateway) (key : Key) (admission : Admission)
    (realized : ObservedRealization admission) : IO (Option String) :=
  gateway.finish key admission (some do
    let ⟨_, transfer⟩ ← gateway.destination.transfer admission realized
    return transfer.destination)

/-- Recover a previously prepared publication. This path never calls the
worker or starts a transfer when the preparation is absent. -/
public def Gateway.resume (gateway : Gateway) (key : Key) (admission : Admission) : IO (Option String) :=
  gateway.finish key admission none

/-- Record an explicitly confirmed failure under its original assignment. -/
public def Gateway.fail (gateway : Gateway) (key : Key) (work : Dispatch UInt64 UInt64 String) : IO Bool := do
  let result ← gateway.completion.history.resolve key work.claimant work.assignment .failed
  return result == .committed || result == .alreadyCommitted

/-- Read historical completion and current verified publication independently.
The exposed output path is supplied by the current retained observation. -/
public def Destination.read (destination : Destination)
    (history : Key → IO (Evidenced.Observation ByteArray)) (key : Key) :
    IO (Completion.Observation × Option (Hydra.Jobset.Publication × Option String)) := do
  -- Both SQLite gateways issue only the initial grant (operation zero).
  -- Check its binding before observing a root, including after restart.
  let observed ← RetainedPublication.readWith history (fun reference => do
    let _ ← IO.ofExcept (ManagedPublication.checkOwner destination.config.authority.toUInt64
      ⟨key, 0⟩ reference)
    destination.retention.observe reference) key
  match observed with
  | ⟨.terminal (.succeeded _), current⟩ =>
    let (root, message) := match current with
      | .ok (some retained) => match retained.observation.roots with
        | #[root] => (some root.path, none)
        | _ => (none, some "The publication does not identify one selected output")
      | .ok none => (none, some "Current retention is unconfirmed")
      | .error _ => (none, some "Current retention verification failed")
    return (.terminal .succeeded, some (⟨destination.config.destination, root.isSome, message⟩, root))
  | ⟨history, _⟩ => return (Evidenced.Observation.status history, none)

/-- The logical destination bound by the work registry. -/
public def Destination.name (destination : Destination) : String := destination.config.destination

/-- Both SQLite gateways grant only operation zero. Require the canonical
reference of each distinct work item before observing any roots. -/
public def Destination.captureSelectedOrigins (destination : Destination)
    (references : Array (Key × ByteArray)) :
    IO (Option (PublicationEvidence.Receipt × Array (Option Origin))) := do
  let mut handles := #[]
  let mut seen : Std.HashSet String := {}
  for (key, reference) in references do
    let owned ← IO.ofExcept (ManagedPublication.checkOwner destination.config.authority.toUInt64
      ⟨key, 0⟩ reference)
    if seen.contains owned.val.key then return none
    seen := seen.insert owned.val.key
    handles := handles.push owned.val
  let some (capture, attachments) ← destination.registry.observeSelectedWithAttachments handles (← observation)
    | return none
  let origins ← attachments.mapM fun attachment => attachment.mapM fun raw => do
    let source : Origin ← IO.ofExcept (Json.parse raw >>= fromJson?)
    unless (toJson source).compress == raw do throw (IO.userError "invalid publication origin encoding")
    return source
  return some (capture, origins)

/-- Observe the destination without using any recorded origin to certify a build. -/
public def Destination.captureSelected (destination : Destination)
    (references : Array (Key × ByteArray)) : IO (Option PublicationEvidence.Receipt) := do
  return (← destination.captureSelectedOrigins references).map Prod.fst

/-- Observe the unreserved gateway's completion and publication. -/
public def Gateway.read (gateway : Gateway) (key : Key) :
    IO (Completion.Observation × Option (Hydra.Jobset.Publication × Option String)) :=
  gateway.destination.read gateway.completion.history.read key

end Hydra.Web.Jobsets.Publication
