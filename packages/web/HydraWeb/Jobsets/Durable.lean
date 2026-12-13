module

public import HydraWebLocal.Jobsets.Definition
public import HydraWeb.Jobsets.ShardConfig
public import HydraRegistryApi.JobsetRunRegistry
public import HydraEvaluation.Profiles.Binding

/-! Registration of an exact jobset trigger and observation of its evaluator
journal. A registration identifies an obligation that a scheduler can recover.
Executing that obligation requires current producer authority. -/

namespace Hydra.Web.Jobsets

open Lean Hydra.Controller Hydra.Jobset Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)

/-- A project and jobset in one configured control scope. -/
public abbrev Scope := String × String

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
  deriving BEq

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
  fromJson? json := do
    let bytes ← json.getObjValAs? (Array Nat) "journalSource"
    unless bytes.all (· < 256) do throw "invalid byte in the retained evaluation source"
    let fields ← json.getObj?
    let authority ← (fields.get? "authority").mapM (fromJson? (α := Option String))
    let encoded ← (fields.get? "operation").mapM (fromJson? (α := Option (Array Nat)))
    let shards ← (fields.get? "shards").mapM (fromJson? (α := Option ShardConfig.Plan))
    let historyEpoch ← (fields.get? "historyEpoch").mapM (fromJson? (α := String))
    if let some epoch := historyEpoch then
      unless epoch.startsWith "2" && epoch.length > 1 && epoch.length ≤ 40 && epoch.toList.all Char.isDigit do
        throw "invalid retained jobset history epoch"
    let operation ← encoded.join.mapM fun token => do
      unless token.all (· < 256) do throw "invalid byte in the retained evaluation operation"
      let decoded : ByteArray := ⟨token.map UInt8.ofNat⟩
      unless Profiles.validOperation decoded do throw "invalid retained evaluation operation token"
      return decoded
    return ⟨← json.getObjValAs? String "profile", ⟨bytes.map UInt8.ofNat⟩, authority.join, operation, shards.join, historyEpoch⟩

/-- Original target, arguments, and work selection, retained independently of current config. -/
public structure LaunchBinding where
  source : String
  arguments : Array String
  selections : Array Selection
  producer : ProducerBinding
  deriving FromJson, ToJson, BEq

/-- The exact committed trigger and attempt returned by the registry. -/
public structure DurableReceipt where
  private mk ::
  scope : Scope
  triggerId : String
  force : Bool
  attempt : Attempt
  binding : LaunchBinding
  deriving BEq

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
  IO.ofExcept (Json.parse text >>= fromJson?)

private def receipt (scope : Scope) (triggerId : String)
    (run : JobsetRunRegistry.Run ByteArray ByteArray) : IO DurableReceipt := do
  return ⟨scope, triggerId, ← decode run.request, run.attempt, ← decode run.binding⟩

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

/-- Recover an exact receipt independently of the current jobset configuration. -/
public def DurableService.lookup (service : DurableService) (scope : Scope) (triggerId : String) :
    IO (Option DurableReceipt) := do
  (← service.registry.lookup (encode scope) triggerId.toUTF8).mapM (receipt scope triggerId)

/-- Recover all registered obligations in a scope from one registry view. -/
public def DurableService.inventory (service : DurableService) (scope : Scope) : IO (Array DurableReceipt) := do
  (← service.registry.inventory (encode scope)).mapM (readReceipt scope)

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

end Hydra.Web.Jobsets
