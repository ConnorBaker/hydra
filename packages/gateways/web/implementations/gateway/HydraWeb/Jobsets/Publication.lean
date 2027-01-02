module

public import HydraWebLocal.Jobsets
public import HydraWorker.Control
public import HydraNixApi.Report
public import HydraDelivery.PublicationDispatch
public import HydraDeliveryNix.RetainedPublication.Nix
public import HydraAdmission.SharedRealization
public import HydraCompletionSQLite.Evidence
public import Std.Data.ExtTreeMap
public import Std.Data.ExtTreeSet
import HydraDeliveryNix.ManagedPublication
import HydraDelivery.ManagedPublication
import HydraStore.VerifiedTransfer
import HydraFoundation.Config
import HydraFoundation.Distinct

/-! Publication destinations, joint selection reads, and shared-result
completion receipts for SQLite jobset gateways. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator

/-- Check each displayed realization path for this job against the same
terminal bundle. A missing path or a reported path alone cannot pass. -/
public def matchesBundle (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) : Bool :=
  let selected := builds.toList.filter (·.selection.name == name)
  let reported := Outputs.prepare job.outputs selected.length
  selected.all fun b =>
    b.derivationPath == job.drvPath &&
    b.outputPath == terminal b.selection.output &&
    b.outputPath.any (fun path => Outputs.agrees job.outputs b.selection.output path (reported.named b.selection.output))

end Hydra.Web.Jobsets.PublicationReads

namespace Hydra.Web.Jobsets

open Hydra.Jobset Hydra.Evaluator
open Agent.Control (DispatchHandle)

/-- Historical completion and any local activity determine build status
independently of current availability. -/
public def directStatus (history : Hydra.Completion.Observation) (active : Bool) : Status :=
  match history with
  | .terminal .succeeded => .succeeded
  | .terminal .failed => .failed
  | .terminal .cancelled => .cancelled
  | _ => if active then .running else .pending

namespace Publication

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

/-- Transfer and retention preparation for one configured destination.
The gateway receives no authority to release the registered roots. -/
public structure Destination where
  private mk ::
  private config : Config
  private tools : Tools
  private registry : Retention.Registry
  retention : RetainedPublication.Retention UInt64 UInt64 String PublicationEvidence.Receipt ByteArray Retention.Retained
  /-- Stable destination binding persisted by the work registry. -/
  binding : ByteArray

/-- The unreserved gateway's evidence history and publication destination. -/
public structure Gateway where
  private mk ::
  private destination : Destination
  private completion : SQLiteEvidence.FreshStore

private def observation : IO String :=
  Hydra.Hex.randomHex 16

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

/-- Evidence attached to a reserved preparation. The selector identifies
the worker observation, which can differ from the evaluator's store.
Only the selected output has a verified NAR identity in this observation. -/
public structure Origin extends handle : DispatchHandle where
  version : Nat
  workerStore : String
  observation : String
  outputs : Array (String × String)
  path : String
  narHash : String
  narSize : Nat
  deriving FromJson, ToJson

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

/-- Check the exact winning assignment and transferred artifact. The
unprojected report must have distinct names and contain the selected
path exactly once. The observation tag identifies a single capture. -/
@[expose] public def Origin.supports (origin : Origin) (winner : DispatchHandle)
    (output : String) (root : PublicationEvidence.Artifact) : Prop :=
  origin.version = 1 ∧ origin.handle = winner ∧
    ⟨origin.path, origin.narHash, origin.narSize⟩ = root ∧
    origin.observation ≠ "" ∧
    (Std.ExtTreeSet.ofArray (origin.outputs.map Prod.fst) compare).size = origin.outputs.size ∧
    origin.outputs.filter (·.1 == output) = #[(output, root.path)]

public instance (origin : Origin) (winner : DispatchHandle)
    (output : String) (root : PublicationEvidence.Artifact) :
    Decidable (origin.supports winner output root) := by
  unfold Origin.supports
  infer_instance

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
    RetainedPublication.Retention UInt64 UInt64 String (PublicationEvidence.Receipt × Origin) ByteArray Retention.Retained where
  prepared := destination.retention.prepared
  observe := destination.retention.observe
  prepare handle publication := do
    let name := RetainedPublication.nixKey destination.config.authority.toUInt64 handle.key handle.operation
    let retained ← destination.registry.ensure name publication.1 (some (toJson publication.2).compress)
    return retained.handle.reference

/-- Prepare a guarded success proposal from an exact reserved launch and
returned realization. Check the report attribution before copying or pinning.
The reservation authority still decides and settles the proposal. -/
public def Destination.propose (destination : Destination)
    (lease : SharedRealization.Lease (Evidenced.Decision ByteArray))
    (origin : String) (ordinal : Nat) (admission : Admission)
    (realized : ObservedRealization admission) : IO (Option (Evidenced.Decision ByteArray)) :=
  PublicationDispatch.propose destination.reserved lease.handle
    (describe origin ordinal admission) do
      let ⟨root, transfer⟩ ← destination.transfer admission realized
      let source : Origin := ⟨lease.handle, 1,
        transfer.origin.selector, transfer.origin.scope.observation, realized.bundle.reportedOutputs,
        root.path, root.narHash, root.narSize⟩
      unless source.supports lease.handle admission.selection.output root do
        throw (IO.userError "the original build report does not identify the transferred output")
      return some (transfer.destination, source)

/-- Recover the original guarded decision or resume an exact retained
preparation without launching work. The pool supplies the dispatch for the
same generation and complete descriptor. -/
public def Destination.recover (destination : Destination)
    (pool : SharedRealization.Pool (Evidenced.Decision ByteArray))
    (key : Key) (expected : PublicationDispatch.Description) : IO Bool :=
  pool.recoverCompleted key expected.encode fun handle => do
    match ← pool.read key with
    | .terminal (.succeeded reference) => return some (.succeeded reference)
    | .terminal .failed => return some .failed
    | .terminal .cancelled | .unknown => return none
    | .pending => PublicationDispatch.propose destination.retention handle expected (pure none)

private def Gateway.finish (gateway : Gateway) (key : Key) (admission : Admission)
    (produce : Option (DispatchHandle × IO PublicationEvidence.Receipt)) : IO (Option String) := do
  let history := gateway.completion.history
  let expected := descriptor admission
  let forAdmission := { history with dispatch := fun key => do
    let some dispatch ← history.dispatch key | return none
    unless dispatch.descriptor == expected && produce.all (fun issued => issued.1 == ⟨key, dispatch⟩) do
      throw (IO.userError "the recovered publication grant belongs to different work")
    return some dispatch }
  let attempted ← RetainedPublication.run forAdmission gateway.destination.retention key (fun _ => produce.mapM Prod.snd)
  match attempted.result with
  | .pollFailed cause | .workFailed _ cause | .checkFailed _ _ cause => return some cause.toString
  | .rejectedEvidence _ _ => return some "The receiving closure's current retention could not be confirmed"
  | .resolutionAttempted _ _ (.error cause) => return some cause.toString
  | .resolutionAttempted _ _ (.ok .committed) | .resolutionAttempted _ _ (.ok .alreadyCommitted) => return none
  | .resolutionAttempted _ _ (.ok _) => return some "The completion authority refused the retained reference"
  | .noDispatch | .missingEvidence _ => return none

/-- Both reports close over the same issuing history and grant. A worker cannot
supply a different key when reporting a failure, even if assignments coincide. -/
public structure Acquisition (admission : Admission) where
  complete : ObservedRealization admission → IO (Option String)
  fail : IO Bool

/-- Only a fresh grant authorizes work. An uncertain report can be retried on
this acquisition but an assignment replay does not authorize another launch. -/
public def Gateway.acquire (gateway : Gateway) (key : Key) (admission : Admission) :
    IO (Option (Acquisition admission)) := do
  let some h ← gateway.completion.assign key (descriptor admission) | return none
  return some {
    complete := fun realized => gateway.finish h.key admission (some (h, do
      let ⟨_, transfer⟩ ← gateway.destination.transfer admission realized
      return transfer.destination))
    fail := do
      let result ← gateway.completion.history.resolve h.key h.claimant h.assignment .failed
      return result == .committed || result == .alreadyCommitted }

/-- Recover a previously prepared publication. This path never calls the
worker or starts a transfer when the preparation is absent. -/
public def Gateway.resume (gateway : Gateway) (key : Key) (admission : Admission) : IO (Option String) :=
  gateway.finish key admission none

/-- Read historical completion and current verified publication independently.
The exposed output path is supplied by the current retained observation. -/
public def Destination.read (destination : Destination)
    (history : Key → IO (Observation (Evidenced.Decision ByteArray))) (key : Key) :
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
  | ⟨history, _⟩ => return (Observation.status history, none)

/-- The logical destination bound by the work registry. -/
public def Destination.name (destination : Destination) : String := destination.config.destination

private def decodeOrigins (attachments : Array (Option String)) : Except String (Array (Option Origin)) :=
  attachments.mapM fun entry => entry.mapM fun raw => Hydra.Config.decodeCanonical
    Hydra.Config.parseJson (fun origin => (toJson origin).compress) raw "invalid publication origin encoding"

/-- Both SQLite gateways grant only operation zero. Require the canonical
reference of each distinct work item before observing any roots. -/
public def Destination.captureSelectedOrigins (destination : Destination)
    (references : Array (Key × ByteArray)) :
    IO (Option (PublicationEvidence.Receipt × Array (Option Origin))) := OptionT.run do
  let mut handles := #[]
  let mut seen : Std.ExtTreeSet String compare := {}
  for (key, reference) in references do
    let owned ← OptionT.lift <| IO.ofExcept <|
      ManagedPublication.checkOwner destination.config.authority.toUInt64 ⟨key, 0⟩ reference
    guard (!seen.contains owned.val.key)
    seen := seen.insert owned.val.key
    handles := handles.push owned.val
  let (capture, attachments) ← OptionT.mk <|
    destination.registry.observeSelectedWithAttachments handles (← observation)
  return (capture, ← OptionT.lift <| IO.ofExcept (decodeOrigins attachments))

/-- Observe the destination without using any recorded origin to certify a build. -/
public def Destination.captureSelected (destination : Destination)
    (references : Array (Key × ByteArray)) : IO (Option PublicationEvidence.Receipt) := do
  return (← destination.captureSelectedOrigins references).map Prod.fst

/-- Observe the unreserved gateway's completion and publication. -/
public def Gateway.read (gateway : Gateway) (key : Key) :
    IO (Completion.Observation × Option (Hydra.Jobset.Publication × Option String)) :=
  gateway.destination.read gateway.completion.history.read key

/-! Joint publication reads for the reserved SQLite gateway. The trigger
registry supplies the attempt's original selections and the immutable
report-to-request association. The completion ledger supplies the winner.
Only the receiving registry can attest to current retention. -/

/-- One selection recovered from the attempt's registration. Local evidence
can rule out a path but cannot replace the destination observation. -/
public structure Request where
  key : Key
  work : PublicationDispatch.Description
  outputs : Array (String × Option String)
  active : Bool := false
  cached : Option (Except String Realized) := none

public abbrev EvidencedPool := SharedRealization.Pool
  (Evidenced.Decision ByteArray)

private def Request.selection (request : Request) : Selection :=
  ⟨request.work.name, request.work.output⟩

private def Request.history (request : Request) (destination : String)
    (status : Observation) : Build :=
  let publication := match status with
    | .terminal .succeeded => some (⟨destination, false,
        some "Cannot confirm retention of all selected outputs"⟩ : Hydra.Jobset.Publication)
    | _ => none
  { selection := request.selection, status := directStatus status request.active
    derivationPath := request.work.derivationPath, publication
    worker := (request.cached.bind Except.toOption).bind (·.worker)
    message := request.cached.bind fun value => match value with
      | .error cause => some cause
      | .ok _ => none }

-- Keep one citation for each segmented job name. Require agreement with
-- every request, including its ordinal, origin and any literal restriction.
private def consistent (requests : Array Request) : Bool := Id.run do
  let mut jobs : Std.ExtTreeMap (List String) Request compare := {}
  let mut selections : Std.ExtTreeSet (List String × String) lexOrd.compare := {}
  for r in requests do
    let key := (r.work.name, r.work.output)
    if selections.contains key then return false
    selections := selections.insert key
    unless r.outputs.filter (·.1 == r.work.output) == #[(r.work.output, r.work.reportedPath)] do
      return false
    match jobs[r.work.name]? with
    | none => jobs := jobs.insert r.work.name r
    | some other =>
      unless r.work.origin == other.work.origin && r.work.ordinal == other.work.ordinal &&
          r.work.derivationPath == other.work.derivationPath && r.outputs == other.outputs do
        return false
  return true

/-- The names are bound by the winning grants, in the same order as the
retention handles and the capture roots. This destination mapping does not
establish that one Nix build at the origin produced all the outputs. -/
public def display (destination : String) (requests : Array Request) (history : Array Build)
    (receipt : PublicationEvidence.Receipt) : Option (Array Build) :=
  if h : receipt.roots.size = requests.size ∧ history.size = requests.size ∧
      receipt.scope.destination = destination ∧ consistent requests then
    -- `consistent` gives each selection one declaration in its job's common
    -- report. The receiver supplies its path at that same position.
    if ∀ (i : Nat) (hi : i < requests.size),
        let r := requests[i]
        let b := history[i]
        let path := receipt.roots[i].path
        b.selection = r.selection ∧ b.status = .succeeded ∧ b.derivationPath = r.work.derivationPath ∧
          (r.cached.bind Except.toOption).all (·.path == path) ∧
          r.work.reportedPath.all (· == path) then
      some (Array.zipWith (fun build root => { build with
        outputPath := some root.path
        publication := some ⟨destination, true, none⟩ }) history receipt.roots)
    else none
  else none

/-- Check every reported path against one mapping for each segmented job
name, including overlaps on outputs that were not selected for transfer. -/
public def compatiblePaths (paths : Array ((List String × String) × String)) : Bool :=
  let all := Std.ExtTreeMap.ofArray paths lexOrd.compare
  paths.all fun (name, path) => all[name]? == some path

-- Validate one ordered receiving observation against these winners. An
-- absent attachment contributes its selected path, not a worker report.
private def compatibleOrigins (grants : Array (Request × DispatchHandle))
    (roots : Array PublicationEvidence.Artifact) (origins : Array (Option Origin)) : Bool := Id.run do
  unless grants.size == roots.size && grants.size == origins.size do return false
  let mut paths := #[]
  for (request, winner) in grants, root in roots, origin in origins do
    let name := request.work.name
    if let some source := origin then
      -- `supports` includes the selected path exactly once.
      unless source.supports winner request.work.output root do return false
      for (output, path) in source.outputs do paths := paths.push ((name, output), path)
    else paths := paths.push ((name, request.work.output), root.path)
  return compatiblePaths paths

private def Destination.captureWinners (destination : Destination) (pool : EvidencedPool)
    (rows : Array (Request × Observation (Evidenced.Decision ByteArray))) :
    IO (Option PublicationEvidence.Receipt) := OptionT.run do
  let mut references := #[]
  let mut grants := #[]
  for (request, status) in rows do
    let .terminal (.succeeded reference) := status | failure
    let winner ← OptionT.mk (pool.terminalHandle request.key request.work.encode)
    guard (request.work.matches winner.descriptor)
    references := references.push (request.key, reference)
    grants := grants.push (request, winner)
  let (capture, origins) ← OptionT.mk (destination.captureSelectedOrigins references)
  guard (compatibleOrigins grants capture.roots origins)
  return capture

/-- Read the historical decision of each registered request. Only disclose
paths when the entire original inventory has winning grants for those reports
and a joint receiving observation. Every available build report must agree
with its winning dispatch, selected artifact and overlapping paths. Legacy
bindings provide destination evidence only. A failed read cannot change
historical success. This requires an immutable registration and completion
history in one protected SQLite authority. In particular, the caller must
supply the registered key for this attempt. The same descriptor can be
issued to another invocation. -/
public def Destination.readSelected (destination : Destination) (pool : EvidencedPool)
    (selections : Array Selection) (requests : Array Request) : IO (Array Build) := do
  let rows ← requests.mapM fun request => do return (request, ← pool.read request.key)
  let history := rows.map fun (request, status) => request.history destination.name status.status
  unless exactSelections selections history do return history
  let .ok (some receipt) ← (destination.captureWinners pool rows).toBaseIO | return history
  return (display destination.name requests history receipt).getD history

end Publication

/-! Commit historical realization evidence with the terminal decision in the
direct shared mode. The receipt identifies the store that supplied the checked
result. A current retention check belongs to a publication backend. -/

namespace SharedResult

open Lean Hydra.Completion Hydra.Controller

public abbrev Pool := SharedRealization.Pool (Evidenced.Decision ByteArray)
public abbrev Lease := SharedRealization.Lease (Evidenced.Decision ByteArray)

private structure Receipt where
  binding : DispatchHandle
  workerStore : String
  outputPath : String
  worker : Option String
  deriving FromJson, ToJson

private def Receipt.read (handle : DispatchHandle) (bytes : ByteArray) :
    Option Realized := do
  let raw ← String.fromUTF8? bytes
  let receipt : Receipt ← (Hydra.Config.parseJson raw).toOption
  guard (receipt.binding == handle)
  return ⟨receipt.outputPath, receipt.worker⟩

/-- Only the union of advertised systems affects a pre-launch refusal.
Worker order, duplicate advertisements, capacities and placement can vary. -/
public def support (workers : Array JobsetDispatch.Worker) : List String :=
  ((workers.toList.flatMap fun w => w.systems.toList).distinct).mergeSort (· ≤ ·)

private structure Policy where
  directSharedEvidence : Nat
  originStore : String
  storeDir : String
  supportedSystems : Option (List String)
  deriving DecidableEq, FromJson, ToJson

private def decodeJsonBytes [FromJson α] (bytes : ByteArray) : Option α := do
  let text ← String.fromUTF8? bytes
  (Hydra.Config.parseJson text).toOption

private def Policy.read (bytes : ByteArray) : Option Policy :=
  decodeJsonBytes bytes

/-- Pin the refusal policy together with the original store selection.
No pool and a configured pool have distinct encodings. Version one omitted
support and cannot authorize new decisions under this policy. -/
public def binding (config : Config) : Except String ByteArray := do
  let policy : Policy := ⟨2, config.tools.store, config.tools.storeDir.toString, config.workers.map support⟩
  let bytes := (toJson policy).compress.toUTF8
  unless Policy.read bytes = some policy do throw "invalid direct shared policy encoding"
  return bytes

private structure ReservedPolicy where
  reservedPublication : Nat
  destination : String
  direct : String
  deriving FromJson, ToJson

public def ReservedPolicy.read (bytes : ByteArray) : Option (Nat × ByteArray × ByteArray) := do
  let policy : ReservedPolicy ← decodeJsonBytes bytes
  return (policy.reservedPublication, policy.destination.toUTF8, policy.direct.toUTF8)

/-- Incorporate the exact destination and the same direct refusal policy as a
shared result. Legacy destination bytes alone do not specify that policy. -/
public def reservedBinding (config : Config) (destination : ByteArray) : Except String ByteArray := do
  let direct ← binding config
  let some target := String.fromUTF8? destination | throw "invalid publication destination encoding"
  let some source := String.fromUTF8? direct | throw "invalid direct shared policy encoding"
  let policy : ReservedPolicy := ⟨1, target, source⟩
  let bytes := (toJson policy).compress.toUTF8
  unless ReservedPolicy.read bytes = some (1, destination, direct) do
    throw "invalid reserved publication policy encoding"
  return bytes

/-- Commit the selected path and actual worker scope from a checked result
together with the terminal success of this exact held grant. -/
public def complete (lease : Lease) (origin : String) (ordinal : Nat) (admission : Admission)
    (observed : ObservedRealization admission) : IO Bool := do
  let expected := Publication.describe origin ordinal admission
  unless expected.encode == lease.handle.descriptor do
    throw (IO.userError "the realized result belongs to different reserved work")
  let receipt : Receipt := ⟨lease.handle, observed.bundle.client.store,
    observed.result.path, observed.result.worker⟩
  lease.complete (.succeeded (toJson receipt).compress.toUTF8)

/-- Read historical status and its original worker and output observation.
Replay requires the exact winning grant and receipt binding. -/
public def observe (pool : Pool) (key : Key) (expected : PublicationDispatch.Description) :
    IO (Observation × Option Realized) := do
  let history ← pool.read key
  let status := history.status
  let .terminal (.succeeded receipt) := history | return (status, none)
  let some handle ← pool.terminalHandle key expected.encode | return (status, none)
  return (status, Receipt.read handle receipt)

/-- Reconcile a lost terminal or release reply from the exact committed
decision. An ongoing call without its terminal receipt supplies no evidence
for releasing a held slot. -/
public def recover (pool : Pool) (key : Key) (expected : PublicationDispatch.Description) : IO Bool :=
  pool.recoverCompleted key expected.encode fun handle => do
    let some winner ← pool.terminalHandle key expected.encode | return none
    unless winner == handle do return none
    match ← pool.read key with
    | .terminal (.succeeded receipt) =>
      return if (Receipt.read handle receipt).isSome then some (.succeeded receipt) else none
    | .terminal .failed => return some .failed
    | _ => return none

end SharedResult

end Hydra.Web.Jobsets
