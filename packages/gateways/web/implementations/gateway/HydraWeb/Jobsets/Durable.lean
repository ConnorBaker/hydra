module

public import HydraWebLocal.Jobsets.Definition
public import HydraWeb.Jobsets.NotificationSource
public import HydraRegistryApi.JobsetRunRegistry
public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.IetsGeometry
public import HydraFoundation.Config
import Std.Net.Addr
import Std.Http.Data.URI.Basic
import Std.Sync.Mutex

/-! Registration of an exact jobset trigger, its static Iets shard plan,
caller-facing service adaptation, and process-local recovery sweeps. -/

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Jobset Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)

namespace ShardConfig

/-- Trusted address and origin for the fixed worker at one chunk index. -/
public structure Worker where
  /-- Stable name of the exact journal served by this endpoint. -/
  authority : String
  /-- IPv4 address of the trusted evaluator. -/
  host : String
  /-- Native evaluator gRPC port. -/
  port : Nat
  /-- Store holding the producer's reported derivations. -/
  originStore : String
  /-- Preconfigured Iets profile for this chunk. -/
  profile : String
  deriving FromJson, ToJson, DecidableEq

/-- Static placements in chunk order and their shared input attestations. -/
public structure Plan where
  /-- Exact snapshot identity attested by the operator in all origins. -/
  snapshot : String
  /-- Binding to the effective evaluator environment on all workers. -/
  context : String
  /-- Absolute executable expected by each worker profile. -/
  iets : String
  /-- Prefix depth used by the pinned Iets routing algorithm. -/
  depth : Nat
  /-- Maximum concurrent shard readers for this run. -/
  parallelism : Nat
  /-- One assigned endpoint and profile per chunk. -/
  workers : Array Worker
  /-- Enable mixed inventory capture with this maximum number of rows per producer. -/
  inventoryRowLimit : Option Nat := none
  deriving FromJson, DecidableEq

/-- Preserve the exact retained shape of a plan that uses ordinary reports. -/
public instance : ToJson Plan := ⟨fun plan => Json.mkObj <| [
  ("snapshot", toJson plan.snapshot), ("context", toJson plan.context), ("iets", toJson plan.iets),
  ("depth", toJson plan.depth), ("parallelism", toJson plan.parallelism), ("workers", toJson plan.workers)
] ++ (plan.inventoryRowLimit.map fun limit => ("inventoryRowLimit", toJson limit)).toList⟩

/-- A live operator authorization for one assignment transition. Keep the
commissioned endpoint in the request when relocating its listener. -/
public structure Reassignment where
  /-- Registry invocation of the accepted parent. -/
  invocation : Nat
  /-- Zero-based index in the retained partition. -/
  chunk : Nat
  /-- Current positive assignment epoch, compared before advancing. -/
  expectedEpoch : Nat
  /-- Current journal authority for the named chunk and epoch. -/
  previous : String
  /-- Protected journal and its commissioned address for the new attempt. -/
  target : Worker
  deriving FromJson, ToJson

/-- Opt in a configured jobset to a static plan. -/
public structure Policy where
  project : String
  jobset : String
  plan : Plan
  /-- Explicit changes to pending runs, separate from the retained plan. -/
  replacements : Option (Array Reassignment) := none
  deriving FromJson

/-- Validate the Iets partition and the configured reader bound. -/
public def Plan.geometry (plan : Plan) : Except String ShardPlanner.Geometry := do
  if plan.depth ≥ UInt32.size then throw "the Iets chunk depth must fit UInt32"
  unless 0 < plan.parallelism && plan.parallelism ≤ plan.workers.size do
    throw "shard parallelism must be positive and no greater than the worker inventory"
  ShardPlanner.geometry 64 plan.workers.size plan.depth.toUInt32

/-- Refuse invalid fixed profile keys or ambiguous endpoint aliases. -/
public def Plan.validate (plan : Plan) : Except String Unit := do
  discard plan.geometry
  unless !plan.snapshot.trimAscii.isEmpty && !plan.context.trimAscii.isEmpty &&
      (System.FilePath.mk plan.iets).isAbsolute do
    throw "sharded jobsets require snapshot and context identities and an absolute Iets executable"
  let mut previous : Array Worker := #[]
  for worker in plan.workers do
    unless !worker.authority.trimAscii.isEmpty && !worker.originStore.trimAscii.isEmpty &&
        (!worker.host.contains '\x00' &&
          ((Std.Net.IPv4Addr.ofString worker.host).isSome ||
            (Std.Http.URI.DomainName.ofString? worker.host).isSome)) &&
        0 < worker.port && worker.port < UInt16.size &&
        Profiles.validKey worker.profile do
      throw "invalid sharded evaluator endpoint, origin store, or profile"
    for prior in previous do
      if prior.authority == worker.authority then
        unless prior.host == worker.host && prior.port == worker.port && prior.originStore == worker.originStore do
          throw "one shard journal authority must have one endpoint and origin store"
        if prior.profile == worker.profile then throw "chunk profiles must be distinct within one journal authority"
      else if prior.host == worker.host && prior.port == worker.port then
        throw "one shard evaluator endpoint may not designate multiple journal authorities"
    previous := previous.push worker

private def sameProducer (retained candidate : Worker) : Bool :=
  candidate.authority == retained.authority && candidate.profile == retained.profile &&
    candidate.originStore == retained.originStore

/-- Resolve the current listener for the exact retained producer. Worker
indices, addresses, and reader limits are routing policy for this lookup. -/
public def Plan.resolve (live : Plan) (retained : Worker) : Option Worker :=
  live.workers.find? (sameProducer retained)

end ShardConfig

/-- The trusted worker profile and immutable binding retained at registration. -/
public structure ProducerBinding where
  /-- The operator-configured profile key used for a separate launch request. -/
  profile : String
  /-- The configured profile binding expected by Start before operation attribution. -/
  journalSource : ByteArray
  /-- A deployment key identifying the retained journal served by the remote endpoint. -/
  authority : Option String := none
  /-- An independent operation token allocated at registration and retained across retries. -/
  operation : Option ByteArray := none
  /-- A fixed producer inventory when the parent has several journals. -/
  shards : Option ShardConfig.Plan := none
  /-- Public link identity for this registration. Earlier bindings omit it. -/
  historyEpoch : Option String := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- The exact attributed source that must appear in authoritative report pages. -/
public def ProducerBinding.reportSource (binding : ProducerBinding) : ByteArray :=
  Profiles.journalBinding binding.journalSource binding.operation

public instance : ToJson ProducerBinding := ⟨fun binding => Json.mkObj <| [
  ("profile", toJson binding.profile), ("journalSource", toJson (binding.journalSource.data.map UInt8.toNat)),
  ("authority", toJson binding.authority),
  ("operation", toJson (binding.operation.map fun token => token.data.map UInt8.toNat)),
  ("shards", toJson binding.shards)] ++
  binding.historyEpoch.toList.map fun epoch => ("historyEpoch", toJson epoch)⟩

public instance : FromJson ProducerBinding where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    let decodeBytes (raw : Json) (byteErr : String) : Hydra.Config.Validate String ByteArray :=
      (Hydra.Config.Validate.ofExcept (fromJson? (α := Array Nat) raw)).andThen fun bytes =>
        Hydra.Config.Validate.ensure (bytes.all (· < 256)) byteErr ⟨bytes.map UInt8.ofNat⟩
    let journalSource := Hydra.Config.fieldWith fields "journalSource" fun raw =>
      decodeBytes raw "invalid byte in the retained evaluation source"
    let operation := Hydra.Config.optFieldWith fields "operation" fun raw =>
      (decodeBytes raw "invalid byte in the retained evaluation operation").andThen fun decoded =>
        Hydra.Config.Validate.ensure (Profiles.validOperation decoded)
          "invalid retained evaluation operation token" decoded
    let historyEpoch := Hydra.Config.optFieldWith fields "historyEpoch" fun raw =>
      (Hydra.Config.Validate.ofExcept (fromJson? (α := String) raw)).andThen fun epoch =>
        Hydra.Config.Validate.ensure
          (epoch.startsWith "2" && epoch.length > 1 && epoch.length ≤ 40 && epoch.toList.all Char.isDigit)
          "invalid retained jobset history epoch" epoch
    ProducerBinding.mk <$>
      Hydra.Config.field fields "profile" <*>
      journalSource <*>
      Hydra.Config.optField fields "authority" <*>
      operation <*>
      Hydra.Config.optField fields "shards" <*>
      historyEpoch

/-- Original target, arguments, and work selection, retained independently of current config. -/
public structure LaunchBinding where
  source : String
  arguments : Array String
  selections : Array Selection
  producer : ProducerBinding
  deriving FromJson, ToJson, BEq, ReflBEq, LawfulBEq, DecidableEq

-- Preserve the original Boolean request byte for byte. A linked restart
-- is a disjoint submission even for a gateway which only knows Booleans.
private structure Submission where
  force : Bool
  restart : Option Restart

private instance : FromJson Submission where
  fromJson? json := do
    if let .bool force := json then return ⟨force, none⟩
    let restart : Restart ← fromJson? json
    unless restart.valid && json == toJson restart do throw "invalid retained restart"
    return ⟨restart.force, some restart⟩

/-- The exact committed trigger and attempt returned by the registry. -/
public structure DurableReceipt where
  private mk ::
  scope : Scope
  triggerId : String
  force : Bool
  attempt : Attempt
  binding : LaunchBinding
  restart : Option Restart
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Recover the exact submission used for the registry comparison. -/
public def DurableReceipt.request (run : DurableReceipt) : ByteArray :=
  (run.restart.elim (toJson run.force) toJson).compress.toUTF8

/-- Outcomes of attempting to register one explicit trigger identity. -/
public inductive DurableRegistration where
  | unknownJobset
  | disabled
  | conflict
  | exhausted
  | accepted (receipt : DurableReceipt) (replayed : Bool)

/-- The durable registration authority for explicit jobset triggers. -/
public structure DurableService where
  private mk ::
  private jobsets : Array Jobset
  private registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray
  private resolve : Jobset → IO ProducerBinding
  private extension : Option (String × Json × (Json → Except String Unit))

private def encode [ToJson α] (value : α) : ByteArray := (toJson value).compress.toUTF8

private def decode [FromJson α] (bytes : ByteArray) : IO α := do
  let some text := String.fromUTF8? bytes | throw (IO.userError "invalid retained jobset registration")
  Hydra.Config.parseJsonIO text

private def receipt (scope : Scope) (triggerId : String)
    (run : JobsetRunRegistry.Run ByteArray ByteArray) : IO DurableReceipt := do
  let request : Submission ← decode run.request
  return ⟨scope, triggerId, request.force, run.attempt, ← decode run.binding, request.restart⟩

private def readReceipt (scope : Scope) (entry : ByteArray × JobsetRunRegistry.Run ByteArray ByteArray) :
    IO DurableReceipt := do
  let (trigger, run) := entry
  let some triggerId := String.fromUTF8? trigger | throw (IO.userError "invalid retained trigger identity")
  receipt scope triggerId run

/-- Open the durable control boundary for a configured scope. The trusted resolver
supplies the chosen worker profile and its expected journal binding for each fresh
trigger. It never runs on an exact retry that already has a committed receipt. -/
public def openDurable (jobsets : Array Jobset)
    (registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray)
    (resolve : Jobset → IO ProducerBinding) : IO DurableService := do
  if registry.pageCeiling.any (fun cap => cap.val < maxHistoryPageSize) then
    throw (IO.userError "trigger registry cannot serve the full jobset history page width")
  validateJobsets jobsets
  return ⟨jobsets, registry, resolve, none⟩

/-- Attach one additional field to fresh registrations. Validation sees the
whole object, without permission to rewrite any part of it. -/
public def DurableService.withField (service : DurableService) (name : String) (value : Json)
    (validate : Json → Except String Unit) : DurableService :=
  { service with extension := some (name, value, validate) }

/-- Check disjointness and preflight the complete candidate before submission.
The original registry still receives and compares the exact submitted bytes. -/
public def DurableService.candidate (service : DurableService) (binding : LaunchBinding) :
    Except String ByteArray := do
  unless binding.producer.operation.all Profiles.validOperation do
    throw "invalid retained evaluation operation token"
  let some (name, value, validate) := service.extension | return encode binding
  let fields ← (toJson binding).getObj?
  if fields.contains name then throw "registration field overlaps the launch binding"
  let enrolled := Json.obj (fields.insert name value)
  validate enrolled
  return enrolled.compress.toUTF8

/-- Register under a caller-supplied retry identity. Replay preserves the
original launch binding. A changed request at that identity conflicts, even
if the current policy would refuse a fresh registration. -/
public def DurableService.register (service : DurableService) (scope : Scope) (triggerId : String)
    (force : Bool) : IO DurableRegistration := do
  if triggerId.trimAscii.isEmpty then throw (IO.userError "a durable trigger requires an identity")
  let encodedScope := encode scope
  let trigger := triggerId.toUTF8
  let submission := encode force
  if let some previous ← service.registry.lookup encodedScope trigger then
    if previous.request.data != submission.data then return .conflict
    return .accepted (← receipt scope triggerId previous) true
  let some jobset := service.jobsets.find? (fun jobset => (jobset.project, jobset.name) == scope)
    | return .unknownJobset
  if !jobset.enabled && !force then return .disabled
  let producer ← service.resolve jobset
  if producer.profile.trimAscii.isEmpty then throw (IO.userError "expected a configured evaluator profile")
  if (producer.authority.isSome || producer.shards.isSome) && producer.operation.isNone then
    throw (IO.userError "a fresh remote evaluation requires an operation token")
  let binding : LaunchBinding := ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩
  let candidate ← IO.ofExcept (service.candidate binding)
  match ← service.registry.ensure encodedScope trigger submission candidate with
  | .accepted run =>
    unless run.request.data == submission.data && run.binding.data == candidate.data do
      throw (IO.userError "fresh jobset registration differs from submission")
    return .accepted (← receipt scope triggerId run) false
  | .replayed run =>
    unless run.request.data == submission.data do
      throw (IO.userError "replayed jobset registration differs from submission")
    return .accepted (← receipt scope triggerId run) true
  | .conflict => return .conflict
  | .exhausted => return .exhausted

/-- Decode the retained receipt using only a trusted trigger lookup, without
opening a service with the power to allocate a new run. -/
public def DurableReceipt.lookup
    (read : ByteArray → ByteArray → IO (Option (JobsetRunRegistry.Run ByteArray ByteArray)))
    (scope : Scope) (triggerId : String) : IO (Option DurableReceipt) := do
  (← read (encode scope) triggerId.toUTF8).mapM (receipt scope triggerId)

/-- Recover an exact receipt independently of the current jobset configuration. -/
public def DurableService.lookup (service : DurableService) (scope : Scope) (triggerId : String) :
    IO (Option DurableReceipt) := do
  (← service.registry.lookup (encode scope) triggerId.toUTF8).mapM (receipt scope triggerId)

/-- Recover all registered obligations in a scope from one registry view. -/
public def DurableService.inventory (service : DurableService) (scope : Scope) : IO (Array DurableReceipt) := do
  (← service.registry.inventory (encode scope)).mapM (readReceipt scope)

/-- Recover all registered obligations across multiple scopes in one batched
registry snapshot when supported. -/
public def DurableService.inventoryScopes (service : DurableService) (scopes : Array Scope) :
    IO (Array DurableReceipt) := do
  let encoded := scopes.map encode
  let pairs ← service.registry.inventoryScopes encoded
  let mut all : Array DurableReceipt := #[]
  for i in [:min scopes.size pairs.size] do
    let scope := scopes[i]!
    for entry in pairs[i]!.2 do
      all := all.push (← readReceipt scope entry)
  return all

/-- Read a bounded part of the original scoped receipts by exclusive invocation. -/
public def DurableService.inventoryPage (service : DurableService) (scope : Scope) (after : UInt64)
    (limit : Nat) : IO (Array DurableReceipt) := do
  (← service.registry.page (encode scope) after limit).mapM (readReceipt scope)

/-- Read the most recently accepted registration without treating a replay as fresh. -/
public def DurableService.latest (service : DurableService) (scope : Scope) : IO (Option DurableReceipt) := do
  (← service.registry.latest (encode scope)).mapM (readReceipt scope)

/-- The configured outputs that a positive report with these output names can justify. -/
public def DurableReceipt.selectedOutputs (run : DurableReceipt) (name : List String) (outputs : Array String) :
    Array String :=
  (run.binding.selections.filter fun selection => selection.name == name &&
    outputs.contains selection.output).map (·.output)

/-- Recover the retained registration at the exact public link. Gaps and stale
epochs cannot select a different parent. No producer is contacted. -/
private def DurableService.parent (service : DurableService) (scope : Scope) (request : Restart) :
    IO (Option DurableReceipt) := OptionT.run do
  guard request.valid
  let rows ← OptionT.lift <| service.inventoryPage scope (request.runId - 1).toUInt64 1
  OptionT.mk <| pure <| rows[0]?.filter fun row =>
    row.attempt.invocation.toNat == request.runId &&
      row.binding.producer.historyEpoch == some request.epoch

/-- Match registered inputs, including ordered selections and exact profile
bytes. A path can name mutable content. Reproducing a revision additionally
requires the operator to preserve that source and evaluation environment. -/
public def LaunchBinding.canRestart (old fresh : LaunchBinding) : Bool :=
  old.source == fresh.source && old.arguments == fresh.arguments && old.selections == fresh.selections &&
    old.producer.profile == fresh.producer.profile && old.producer.journalSource == fresh.producer.journalSource &&
    old.producer.shards.isNone && fresh.producer.shards.isNone &&
    fresh.producer.operation.isSome && old.producer.operation != fresh.producer.operation &&
    fresh.producer.historyEpoch.isSome && old.producer.historyEpoch != fresh.producer.historyEpoch

private def restarted (scope : Scope) (token : String) (request : Restart)
    (run : JobsetRunRegistry.Run ByteArray ByteArray) (replayed : Bool) : IO RestartResult := do
  if run.request != encode request then return .conflict
  let retained ← receipt scope token run
  let some epoch := retained.binding.producer.historyEpoch
    | throw (IO.userError "missing restart history epoch")
  unless retained.restart == some request && request.runId < run.attempt.invocation.toNat &&
      request.epoch != epoch do throw (IO.userError "invalid retained restart link")
  return .registered run.attempt.invocation.toNat epoch replayed

/-- Register independent work using the current policy for an exact parent.
An exact replay observes only the original immutable submission. A fresh
request must pass both the jobset policy and the scheduler's enrollment
check. Registration never withdraws or settles the parent's work. -/
public def DurableService.restart (service : DurableService)
    (enroll : DurableReceipt → ProducerBinding → IO (Option DurableService))
    (project name token : String) (request : Restart) : IO RestartResult := do
  unless request.valid && !token.trimAscii.isEmpty do return .conflict
  let scope := (project, name)
  if let some previous ← service.registry.lookup (encode scope) token.toUTF8 then
    return ← restarted scope token request previous true
  let some jobset := service.jobsets.find? (fun jobset => (jobset.project, jobset.name) == scope)
    | return .unknown
  if !jobset.enabled && !request.force then return .disabled
  let some parent ← service.parent scope request | return .conflict
  let producer ← service.resolve jobset
  let fresh : LaunchBinding := ⟨jobset.source, jobset.arguments, jobset.selections, producer⟩
  unless parent.binding.canRestart fresh do return .conflict
  let some selected ← enroll parent producer | return .conflict
  let candidate ← IO.ofExcept (selected.candidate fresh)
  match ← service.registry.ensure (encode scope) token.toUTF8 (encode request) candidate with
  | .accepted run =>
    unless run.binding == candidate && run.request == encode request do
      throw (IO.userError "fresh restart differs from submission")
    restarted scope token request run false
  | .replayed run => restarted scope token request run true
  | .conflict => return .conflict
  | .exhausted => return .exhausted

/-! Adapt durable registration to the caller-facing jobset service and read details. -/

namespace DurableService

/-- A receipt checked against all fields of the decoded trigger. The registry
must still attest that its unlabelled run belongs to this scope and token. -/
public abbrev Matched (scope : Scope) (token : String) (force : Bool) :=
  { r : DurableReceipt // r.scope = scope ∧ r.triggerId = token ∧ r.force = force }

/-- Check the retained request before sending the receipt to recovery. -/
@[expose] public def check (scope : Scope) (token : String) (force : Bool) (r : DurableReceipt) :
    Option (Matched scope token force) :=
  if h : r.scope = scope ∧ r.triggerId = token ∧ r.force = force then some ⟨r, h⟩ else none

/-- Register the original token and force request before waking recovery.
The reply describes registration, regardless of the wake's Boolean result. -/
public def trigger (service : DurableService) (reconcile : DurableReceipt → BaseIO Bool)
    (project name : String) (force : Bool) (token : Option String) : IO TriggerResult := do
  let some token := token.filter (fun value => !value.trimAscii.isEmpty)
    | return .identityRequired
  match ← service.register (project, name) token force with
  | .unknownJobset => return .unknown
  | .disabled => return .disabled
  | .conflict => return .triggerConflict
  | .exhausted => return .exhausted
  | .accepted receipt replayed =>
    let some matched := check (project, name) token force receipt
      | throw (IO.userError "jobset registration differs from trigger")
    discard <| reconcile matched.val
    return .registered matched.val.attempt.invocation.toNat replayed matched.val.binding.producer.historyEpoch

/-- Read-only exact lookup of a previously registered durable trigger identity.
When `force` is supplied, verifies it matches the stored submission's force bit
and returns `.triggerConflict` on mismatch (or if the token belongs to `/restart`).
Never allocates a run, invokes the resolver, wakes reconciliation, or falls back to `.latest`. -/
public def lookupTrigger (service : DurableService) (project name triggerId : String)
    (force : Option Bool := none) : IO (Option TriggerResult) := do
  if triggerId.trimAscii.isEmpty then return some .identityRequired
  let scope := (project, name)
  let some previous ← service.registry.lookup (encode scope) triggerId.toUTF8
    | if !service.jobsets.any (fun j => (j.project, j.name) == scope) then
        return some .unknown
      else
        return none
  let retained ← receipt scope triggerId previous
  if retained.restart.isSome then return some .triggerConflict
  if force.any (fun expected => previous.request.data != (encode expected).data) then
    return some .triggerConflict
  return some (.registered retained.attempt.invocation.toNat true retained.binding.producer.historyEpoch)

/-- The command interface used by the remote gateway. -/
@[expose] public def gateway (service : DurableService) (list : IO (Array Summary))
    (read : String → String → IO (Option Detail)) (reconcile : DurableReceipt → BaseIO Bool) : Service :=
  { list, read, trigger := service.trigger reconcile, lookupTrigger := fun p n t f => service.lookupTrigger p n t f }

/-- Progress can evolve while the invocation and registered source stay fixed. -/
public abbrev Displayed (receipt : DurableReceipt) :=
  {run : Hydra.Jobset.Run // run.id = receipt.attempt.invocation.toNat ∧
    run.source = receipt.binding.source}

/-- Show the current jobset settings alongside the last registered run.
Its source can differ from the source in the current configuration. -/
public def readDetail (service : DurableService) (jobsets : Array Jobset)
    (readRun : (receipt : DurableReceipt) → IO (Displayed receipt))
    (project name : String) : IO (Option Hydra.Jobset.Detail) := do
  let some jobset := jobsets.find? (fun jobset => (jobset.project, jobset.name) == (project, name))
    | return none
  let latest ← service.latest (project, name)
  let shown ← latest.mapM fun receipt => return (← readRun receipt).val
  return some ⟨project, name, jobset.enabled, jobset.source, jobset.selections, shown,
    latest.bind (·.binding.producer.historyEpoch)⟩

/-- List registrations at one registry observation, without contacting the
workers or assuming the inventory is ordered. Older rows can lack links. -/
public def history (service : DurableService) (jobsets : Array Jobset)
    (project name : String) : IO (Option Hydra.Jobset.History) := do
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return none
  let rows ← service.inventory (project, name)
  let handles := rows.map fun r =>
    (⟨r.binding.producer.historyEpoch, r.attempt.invocation.toNat⟩ : Hydra.Jobset.RunHandle)
  return some ⟨project, name, handles.qsort (·.id < ·.id)⟩

/-- Only the registered request identifies a restart parent. No adjacent
history row or current jobset configuration can supply this link. -/
public def restartParent (receipt : DurableReceipt) : Option Hydra.Jobset.RunHandle :=
  receipt.restart.map fun request => ⟨some request.epoch, request.runId⟩

/-- Seek the requested invocation at its strict predecessor. A gap, a stale
link or a registration with no public epoch must never select the next row.
Observe only the matching receipt, using its original selection. -/
public def readHistory (service : DurableService) (jobsets : Array Jobset)
    (readRun : (receipt : DurableReceipt) → IO (Displayed receipt))
    (project name epoch : String) (id : Nat) : IO (Option Hydra.Jobset.RunDetail) := do
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return none
  unless 0 < id && id < UInt64.size do return none
  let rows ← service.inventoryPage (project, name) (id - 1).toUInt64 1
  let some receipt := rows[0]? | return none
  unless receipt.attempt.invocation.toNat == id && receipt.binding.producer.historyEpoch == some epoch do
    return none
  let shown ← readRun receipt
  return some ⟨project, name, epoch, receipt.binding.selections, shown.val, restartParent receipt⟩

/-- The public identity recovered from a committed registration. -/
public def handle (r : DurableReceipt) : RunHandle :=
  ⟨r.binding.producer.historyEpoch, r.attempt.invocation.toNat⟩

/-- Pin the initial latest registration. On continuation, seek to that
same registration and check the complete handle before reading a new
page. The registry must preserve earlier rows between these observations. -/
private def readPage (service : DurableService) (project name : String)
    (cursor : Option HistoryCursor) (limit : Nat) : IO (HistoryResult × Array DurableReceipt) := do
  let scope := (project, name)
  let through ← match cursor with
    | none => do pure ((← service.latest scope).map handle)
    | some c => do
      unless 0 < c.after && c.after < c.through.id && c.through.id < UInt64.size do return (.expired, #[])
      let rows ← service.inventoryPage scope (c.through.id - 1).toUInt64 1
      pure ((rows[0]?.map handle).filter (· == c.through))
  let some bound := through
    | return (if cursor.isSome then .expired else .page ⟨project, name, #[], 0, none, none⟩, #[])
  let after := cursor.elim 0 (·.after)
  let rows ← service.inventoryPage scope after.toUInt64 limit
  let retained := (rows.toList.takeWhile fun r => r.attempt.invocation.toNat ≤ bound.id)
  return (← historySlice project name cursor limit bound (retained.map handle).toArray, retained.toArray)

/-- Return just the public handles selected by the registry page. -/
public def historyPage (service : DurableService) (jobsets : Array Jobset)
    (project name : String) (cursor : Option HistoryCursor) (limit : Nat) : IO HistoryResult := do
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  unless jobsets.any (fun job => (job.project, job.name) == (project, name)) do return .unknown
  return (← service.readPage project name cursor limit).1

/-- Project the selections from the very receipts used for paging. Registration
alone provides no run or build status. Follow a run link to observe progress. -/
public def jobPage (service : DurableService) (jobsets : Array Jobset)
    (project name : String) (job : List String) (cursor : Option HistoryCursor)
    (limit : Nat) : IO JobResult := do
  unless validJob job do throw (IO.userError "invalid job name")
  unless 0 < limit && limit ≤ maxHistoryPageSize do throw (IO.userError "invalid history page width")
  let some target := jobsets.find? (fun j => (j.project, j.name) == (project, name))
    | return .unknown
  let (result, retained) ← service.readPage project name cursor limit
  match result with
  | .unknown => return .unknown
  | .expired => return .expired
  | .page page =>
    let rows : Array JobRun := retained.map fun r =>
      ⟨handle r, outputsFor r.binding.selections job, none⟩
    return .page ⟨job, outputsFor target.selections job, page, rows⟩

end DurableService

/-! Process-local recovery sweeps for retained registrations. -/

private abbrev AttemptKey := UInt64 × UInt64

private def recoveryAttemptKey (attempt : Attempt) : AttemptKey :=
  (attempt.invocation, attempt.number)

private structure RecoveryState where
  closed : Bool := false
  tasks : Std.HashMap AttemptKey (Task Bool) := {}
  completed : Array AttemptKey := #[]

private def activeLimit : Nat := 4
private def sweepLimit : Nat := 8
private def completionLimit : Nat := 256

private def RecoveryState.reap (state : RecoveryState) : BaseIO RecoveryState := do
  let mut tasks := state.tasks
  let mut completed := state.completed
  for (key, task) in state.tasks.toArray do
    if ← IO.hasFinished task then
      tasks := tasks.erase key
      if ← IO.wait task then completed := completed.push key
  return { state with tasks, completed := completed.extract (completed.size - completionLimit) completed.size }

/-- A gateway's active and completed reconciliations for retained attempts. -/
public structure Recovery where
  private mk ::
  private state : Std.Mutex RecoveryState

/-- A replacement gateway starts with an empty local task inventory. -/
public def Recovery.create : BaseIO Recovery := do
  return ⟨← Std.Mutex.new {}⟩

/-- Reconcile an exact receipt at most once concurrently in this process.
Completion means the report prefix was accounted for, including any confirmed
realization registrations. A failed observation remains eligible for retry.
Automatic recovery can use a slot that fresh trigger nudges leave available.
`false` asks the caller to revisit this receipt after capacity becomes available. -/
public def Recovery.schedule (recovery : Recovery) (run : DurableReceipt)
    (coordinate : DurableReceipt → BaseIO Bool) (automatic : Bool := false) : BaseIO Bool :=
  recovery.state.atomically do
  if (← get).closed then return false
  let state ← (← get).reap
  set state
  let key := recoveryAttemptKey run.attempt
  if state.tasks.contains key || state.completed.contains key then return true
  let limit := if automatic then activeLimit else activeLimit - 1
  if state.tasks.size ≥ limit then return false
  let task ← BaseIO.asTask (prio := .dedicated) do
    if ← IO.checkCanceled then return false
    coordinate run
  set { state with tasks := state.tasks.insert key task }
  return true

/-- A current reconciliation can account for the sealed prefix before a
separate read needs to replay it. -/
public def Recovery.isActive (recovery : Recovery) (attempt : Attempt) : BaseIO Bool :=
  recovery.state.atomically do
    let some task := (← get).tasks[recoveryAttemptKey attempt]? | return false
    return !(← IO.hasFinished task)

private def Recovery.close (recovery : Recovery) : BaseIO Unit := do
  let tasks ← recovery.state.atomically do
    let state ← get
    set ({ closed := true } : RecoveryState)
    return state.tasks.valuesArray
  for task in tasks do
    unless ← IO.hasFinished task do IO.cancel task

private structure SweepWindow where
  after : UInt64
  through : DurableReceipt

/-- Check the entire part we could submit before offering any row.
A short page can stop below the cut. Reaching or passing its invocation
requires the original decoded receipt at that position. -/
private def SweepWindow.allows (window : SweepWindow) (runs : Array DurableReceipt) : Bool := Id.run do
  let mut after := window.after
  for run in runs do
    let current := run.attempt.invocation
    if current ≤ after then return false
    if window.through.attempt.invocation ≤ current then return run == window.through
    after := current
  return !runs.isEmpty

private def SweepWindow.accept (window : SweepWindow) (receipt : DurableReceipt) : Option SweepWindow :=
  let after := receipt.attempt.invocation
  if receipt == window.through then none else some { window with after }

private inductive SweepResult where
  | advanced (cursor : Option SweepWindow)
  | failed (cursor : SweepWindow) (cause : IO.Error)
  | deferred (cursor : SweepWindow) (receipt : DurableReceipt)

private def scanScope (service : DurableService) (scope : Scope) (cursor : Option SweepWindow)
    (submit : DurableReceipt → BaseIO Bool) : IO SweepResult := do
  let window ← match cursor with
    | some window => pure (some window)
    | none => pure ((← service.latest scope).map fun last => ⟨0, last⟩)
  let some window := window | return .advanced none
  let runs ← match ← (service.inventoryPage scope window.after sweepLimit).toBaseIO with
    | .error cause => return .failed window cause
    | .ok runs => pure runs
  unless window.allows runs do
    return .failed window (IO.userError "registry page contradicts the recovery cursor or latest receipt")
  let mut current := window
  for run in runs do
    if ← IO.checkCanceled then break
    unless ← submit run do return .deferred current run
    let some advanced := current.accept run | return .advanced none
    current := advanced
  return .advanced (some current)

/-- Read bounded pages in rotating scopes. Each traversal stops at the latest
invocation seen when it began, so continuous registration cannot keep it from
revisiting older receipts. A capacity refusal keeps that exact receipt ahead
of fresh automatic submissions. Acceptance advances its cursor and resumes
rotation. A failed read leaves its cursor unchanged. Closing the gateway
stops scheduling and requests cancellation of outstanding local tasks.
Durable work remains available to its replacement. -/
public def Recovery.withPolling (recovery : Recovery) (scopes : Array Scope)
    (service : DurableService) (submit : DurableReceipt → BaseIO Bool)
    (use : IO α)
    (log : String → BaseIO Unit := fun message =>
      discard <| (IO.eprintln s!"hydra-web-gateway: {message}").toBaseIO) : IO α := do
  let poll ← BaseIO.asTask (prio := .dedicated) do
    if scopes.isEmpty then return
    let mut scopeIndex := 0
    let mut cursors : Array (Option SweepWindow) := scopes.map fun _ => none
    let mut deferred : Option (SweepWindow × DurableReceipt) := none
    while !(← IO.checkCanceled) do
      let some scope := scopes[scopeIndex]? | return
      if let some (window, receipt) := deferred then
        if ← submit receipt then
          cursors := cursors.setIfInBounds scopeIndex (window.accept receipt)
          deferred := none
      else
        let report := fun (cause : IO.Error) =>
          log s!"cannot recover jobset {scope.1}/{scope.2}: {cause}"
        match ← (scanScope service scope (cursors[scopeIndex]?.join) submit).toBaseIO with
        | .ok (.advanced cursor) => cursors := cursors.setIfInBounds scopeIndex cursor
        | .ok (.deferred window receipt) => deferred := some (window, receipt)
        | .ok (.failed window cause) =>
          cursors := cursors.setIfInBounds scopeIndex (some window)
          report cause
        | .error cause => report cause
      if deferred.isNone then scopeIndex := (scopeIndex + 1) % scopes.size
      IO.sleep 2000
  try use finally
    recovery.close
    IO.cancel poll

end Hydra.Web.Jobsets
