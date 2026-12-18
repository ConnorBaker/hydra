import HydraAdmission.LiveAdmission
import HydraFoundation.Hex
import HydraWebLocal.Jobsets.OutputPath
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoveryPostgres.Service
import HydraWorkerRecoveryPostgres.Evidence
import HydraNixExecution.LaunchScope
import HydraCompletionSQLite.Reserved
import HydraDeliverySQLite.NativePublication
import HydraDeliveryPostgres.NativePublication
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraTransport.Grpc
import HydraWebLocal.Jobsets
import HydraWeb.Jobsets.EvaluationAdmission
import HydraWeb.Jobsets.PostgresMode
import HydraWeb.Jobsets.SQLiteMode

/-! A realization route for a configured native worker.
The controller acquires or recovers the exact reservation. The worker alone consumes
the launch permission and settles after its execution boundary confirms
quiescence. A transport cut stays pending reconciliation. -/

namespace Hydra.Web.Jobsets.NativeWorker

open Lean Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.Evaluator
open Hydra.Agent
open Hydra.Controller

structure Profile where
  key : String
  derivationPath : String
  outputName : String
  outputPath : String
  originStore : Option String := none
  targetStore : Option String := none
  deriving FromJson, ToJson

structure Endpoint where
  host : String
  port : Nat
  deriving FromJson, ToJson

structure DynamicScope where
  key : String
  originStore : String
  targetStore : String
  systems : Array String
  deriving FromJson, ToJson

structure Config where
  name : String
  host : String
  port : Nat
  profiles : Array Profile
  movableEndpoint : Option Bool := none
  previousEndpoint : Option Endpoint := none
  dynamicScope : Option DynamicScope := none
  publication : Option NativePublication.Config := none
  deriving ToJson

instance : FromJson Config where
  fromJson? json := do
    let fields ← json.getObj?
    return {
      name := ← json.getObjValAs? String "name"
      host := ← json.getObjValAs? String "host"
      port := ← json.getObjValAs? Nat "port"
      profiles := (← (fields.get? "profiles").mapM fromJson?).getD #[]
      movableEndpoint := (← (fields.get? "movableEndpoint").mapM (fromJson? (α := Option Bool))).join
      previousEndpoint := (← (fields.get? "previousEndpoint").mapM (fromJson? (α := Option Endpoint))).join
      dynamicScope := (← (fields.get? "dynamicScope").mapM (fromJson? (α := Option DynamicScope))).join
      publication := (← (fields.get? "publication").mapM
        (fromJson? (α := Option NativePublication.Config))).join }

private def Config.orderedProfiles (config : Config) : Array Profile :=
  config.profiles.qsort (fun left right => left.key < right.key)

/-- The original address-bound registry policy. Preserve these exact bytes
for gateways and grants initialized with this version. -/
def Config.binding (config : Config) (tools : Tools) : ByteArray :=
  let route := Json.mkObj [
    ("name", toJson config.name), ("host", toJson config.host), ("port", toJson config.port),
    ("profiles", toJson config.orderedProfiles)]
  (Json.mkObj [
    ("version", toJson (1 : Nat)), ("route", route),
    ("originStore", toJson tools.store), ("storeDir", toJson tools.storeDir.toString)
  ]).compress.toUTF8

/-- Retain the worker policy, the reservation pool and claimant independently
of which network address this gateway uses to reach its worker. -/
def Config.movableBinding (config : Config) (tools : Tools) (pool : String) (slots : UInt64) : ByteArray :=
  (Json.mkObj [
    ("version", toJson (2 : Nat)), ("worker", toJson config.name),
    ("profiles", toJson config.orderedProfiles), ("originStore", toJson tools.store),
    ("storeDir", toJson tools.storeDir.toString), ("pool", toJson pool),
    ("slots", toJson (toString slots)), ("claimant", toJson (0 : Nat))
  ]).compress.toUTF8

/-- Keep the evidenced worker policy fixed for every gateway sharing the registry. -/
def Config.evidenceBinding (config : Config) (tools : Tools) (pool : String) (slots : UInt64)
    (publication : Option String := none) : ByteArray :=
  let route := [
    ("version", toJson (3 : Nat)), ("name", toJson config.name),
    ("host", toJson config.host), ("port", toJson config.port), ("scope", toJson config.dynamicScope),
    ("storeDir", toJson tools.storeDir.toString), ("pool", toJson pool),
    ("slots", toJson (toString slots)), ("claimant", toJson (0 : Nat))
  ]
  (Json.mkObj (route ++ (publication.map fun binding => ("publication", toJson binding)).toList)).compress.toUTF8

/-- All issuers sharing a worker ledger must agree on who may grant work. -/
inductive Policy where
  | direct
  | headless
  | planned

/-- Preserve previous direct and fixed PostgreSQL bytes. A planned authority
rejects issuers that would bypass its proposals. -/
def Policy.binding (policy : Policy) (route : ByteArray) : ByteArray :=
  let worker := toJson (Hydra.Hex.encode route)
  match policy with
  | .direct => route
  | .headless => (Json.mkObj [("headlessReconciliation", .bool true), ("worker", worker)]).compress.toUTF8
  | .planned =>
    (Json.mkObj [("headlessReconciliation", .bool true), ("plannedRealization", .bool true),
      ("worker", worker)]).compress.toUTF8

private def Endpoint.valid (endpoint : Endpoint) : Bool :=
  Hydra.Transport.Grpc.validClientHost endpoint.host && 0 < endpoint.port && endpoint.port < UInt16.size

private def Profile.expected (profile : Profile) (tools : Tools) : LaunchDescriptor.Expected :=
  {
    profile := profile.key
    derivationPath := profile.derivationPath
    outputName := profile.outputName
    outputPath := some profile.outputPath
    storeDir := some tools.storeDir.toString
    originStore := some (profile.originStore.getD tools.store)
    targetStore := profile.targetStore
  }

def Config.validate (config : Config) (tools : Tools) : IO Unit := do
  unless !config.name.trimAscii.isEmpty && Endpoint.valid ⟨config.host, config.port⟩ do
    throw (IO.userError "configure a named realization worker and IPv4 or DNS endpoint")
  if let some scope := config.dynamicScope then
    unless config.profiles.isEmpty && config.movableEndpoint != some true && config.previousEndpoint.isNone do
      throw (IO.userError "dynamicScope requires a fixed endpoint without legacy profiles")
    unless LaunchDescriptor.validProfile scope.key && scope.originStore == tools.store &&
        !scope.targetStore.trimAscii.isEmpty && !scope.originStore.trimAscii.isEmpty &&
        tools.storeDir.isAbsolute && !scope.systems.isEmpty &&
        scope.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError "configure a valid dynamicScope key, evaluation store, target store, and supported systems")
    return ()
  unless config.publication.isNone do
    throw (IO.userError "native retained publication requires dynamicScope")
  if config.profiles.isEmpty then throw (IO.userError "configure realization worker profiles or dynamicScope")
  if let some previous := config.previousEndpoint then
    unless config.movableEndpoint == some true && previous.valid do
      throw (IO.userError "previousEndpoint requires a valid IPv4 endpoint and movableEndpoint")
  let mut keys : Std.HashSet String := {}
  let mut outputs : Std.HashSet (String × String) := {}
  for profile in config.profiles do
    discard <| IO.ofExcept (LaunchDescriptor.encode (profile.expected tools))
    let output := (profile.derivationPath, profile.outputName)
    if keys.contains profile.key || outputs.contains output then
      throw (IO.userError "duplicate native realization worker profile or output")
    keys := keys.insert profile.key
    outputs := outputs.insert output
    let report : Iets.Job := ⟨profile.derivationPath, #[(profile.outputName, some profile.outputPath)]⟩
    discard <| Hydra.Agent.selectedInstallable tools.storeDir report profile.outputName
    let some basename := (System.FilePath.mk profile.outputPath).fileName
      | throw (IO.userError "native realization output path missing")
    unless basename != "." && basename != ".." && (tools.storeDir / basename).toString == profile.outputPath do
      throw (IO.userError "the configured native realization output must be in the store directory")

private def Config.profileFor (config : Config) (job : Iets.Job) (output : String) : Except String Profile := do
  let some profile := config.profiles.find? fun profile =>
    profile.derivationPath == job.drvPath && profile.outputName == output
    | throw "no native worker profile matches the admitted derivation and named output"
  unless OutputPath.agrees job.outputs output profile.outputPath do
    throw "the native worker requires one matching declaration of the admitted output"
  return profile

private def DynamicScope.launch (scope : DynamicScope) (tools : Tools) : LaunchScope.Scope :=
  ⟨scope.key, ⟨tools.nixStore, scope.originStore⟩, ⟨tools.nixStore, scope.targetStore⟩,
    tools.storeDir, scope.systems⟩

private def Config.expected (config : Config) (tools : Tools) (job : Iets.Job) (output : String) :
    Except String LaunchDescriptor.Expected := do
  if let some scope := config.dynamicScope then
    let request ← DerivationEvidence.request tools.storeDir job output
    return ⟨scope.key, job.drvPath, output, request.reportedPath, some tools.storeDir.toString,
      some scope.originStore, some scope.targetStore⟩
  return (← config.profileFor job output).expected tools

private abbrev EvidenceStore := ReservedEvidenceStore UInt64 UInt64 String ByteArray

private structure Publication where
  journal : NativePublication.Journal
  destination : NativePublication.Destination

structure Pool where
  private mk ::
  private store : Sum ReservedStore EvidenceStore
  private config : Config
  private tools : Tools
  private client : Client
  private publication : Option Publication

/-- Use a supplied transport to the worker that owns this reservation scope.
The reservation store and the worker handle each enforce their own guarded
operations. -/
def openWithClient (store : ReservedStore) (config : Config) (tools : Tools) (client : Client) :
    IO Pool := do
  config.validate tools
  if config.dynamicScope.isSome then
    throw (IO.userError "dynamicScope requires an evidenced realization authority")
  return ⟨.inl store, config, tools, client, none⟩

private def clientFor (config : Config) (scope : Option String) : Client :=
  let endpoint : Hydra.Transport.Grpc.Endpoint := ⟨config.host, config.port.toUInt16, 5000⟩
  Client.viaGrpc (fun service method payload => do
    let deadline ← endpoint.deadline
    let some address := Hydra.Transport.Grpc.ipv4Address? endpoint.host
      | throw (IO.userError "expected an IPv4 worker address")
    -- Preserve the worker's host-only HTTP authority and literal IPv4 route.
    Hydra.Transport.Grpc.callBefore endpoint.host ⟨address, endpoint.port⟩ deadline
      service method payload) (scope.getD "")

/-- Connect one status-only reservation authority to the configured native
worker. The worker and gateway must observe the same pool. Only the worker
holds permission to launch and settle through its execution boundary. -/
def openWith (store : ReservedStore) (config : Config) (tools : Tools) (scope : Option String := none) :
    IO Pool := do
  unless scope.isSome == config.movableEndpoint.getD false do
    throw (IO.userError "movableEndpoint requires a scoped SQLite reservation authority")
  openWithClient store config tools (clientFor config scope)

/-- Initialize the local SQLite reservation and launch journals before
admission. The configured worker uses this same protected database. -/
def openSQLite (sqlite database : System.FilePath) (pool : String) (slots : UInt64)
    (config : Config) (tools : Tools) (policy : Policy := .direct) : IO Pool := do
  config.validate tools
  if config.dynamicScope.isSome then
    let store ← ReservedSQLite.openEvidenceStore sqlite database pool slots
    discard <| Hydra.Agent.Recovery.openEvidenceSQLite sqlite database
    let destination ← config.publication.mapM (NativePublication.openDestination tools.nix tools.nixStore tools.storeDir)
    let scope ← SQLiteMode.bindEvidencedWorker sqlite database
      (policy.binding (config.evidenceBinding tools pool slots (destination.map NativePublication.Destination.binding)))
    let publication ← destination.mapM fun receiving => do
      return (⟨← NativePublication.SQLite.openJournal sqlite database, receiving⟩ : Publication)
    return ⟨.inr store, config, tools, clientFor config (some scope), publication⟩
  let store ← ReservedSQLite.openStore sqlite database pool slots
  discard <| Hydra.Agent.Recovery.openSQLite sqlite database
  if config.movableEndpoint == some true then
    let legacy := config.previousEndpoint.map fun previous =>
      { config with host := previous.host, port := previous.port }.binding tools
    let scope ← SQLiteMode.bindMovableWorker sqlite database (config.movableBinding tools pool slots) legacy
    return ← openWith store config tools (some scope)
  openWith store config tools

/-- Enter the same fixed PostgreSQL launch authority as the managed worker.
The scoped libpq service selects the database, role, and transport. The
gateway uses the reservation operations and delegates launch and quiescence. -/
def openPostgres (service : Hydra.Agent.RecoveryPostgres.Service) (pool : String) (slots : UInt64)
    (config : Config) (tools : Tools) : IO Pool := do
  let (store, _) ← Hydra.Agent.RecoveryPostgres.openService service pool slots
  openWith store config tools

/-- The gateway opens registration, evaluation and realization on one ledger. -/
structure ManagedPostgres where
  private mk ::
  private managed : Postgres.Evidence.ManagedPool
  private binding : ByteArray
  private policy : PostgresMode.Evidence
  private destination : Option NativePublication.Destination
  private config : Config
  private tools : Tools
  execute : Postgres.Transaction

/-- Capture the ledger identity before opening the gateway histories. Retain
the logical route so each transaction selects its own current writer. -/
def prepareEvidencePostgres (service : Option RecoveryPostgres.Service)
    (route : Option RecoveryPostgres.Routing.Target) (pool : String) (slots : UInt64)
    (config : Config) (tools : Tools) (admission : Policy := .direct) : IO ManagedPostgres := do
  config.validate tools
  let some scope := config.dynamicScope | throw (IO.userError "expected a dynamicScope")
  unless scope.originStore == "local" && scope.targetStore == "local" && tools.storeDir.toString == "/nix/store" do
    throw (IO.userError "managed PostgreSQL realization requires local stores under /nix/store")
  let destination ← config.publication.mapM (NativePublication.openDestination tools.nix tools.nixStore tools.storeDir)
  let (managed, execute) ← match service, route with
    | some fixed, none => do
      pure (← RecoveryPostgres.openEvidenceService fixed pool slots, fixed.transaction)
    | none, some target => do
      pure (← RecoveryPostgres.Routing.openEvidencePool target pool slots, target.transaction)
    | _, _ => throw (IO.userError "dynamicScope requires one PostgreSQL service or route")
  let some lineage := managed.pool.store.lineage | throw (IO.userError "missing managed PostgreSQL ledger")
  let policy : PostgresMode.Evidence := ⟨pool, slots, lineage.identity, destination.map (·.binding),
    route.map (·.scope), PostgresMode.authority route⟩
  let route := config.evidenceBinding tools policy.pool policy.slots policy.destination
  let binding := (Json.mkObj [
    ("managedPostgres", toJson (Hydra.Hex.encode route)),
    ("domain", toJson lineage.domain), ("identity", toJson lineage.identity)
  ]).compress.toUTF8
  return ⟨managed, admission.binding binding, policy, destination, config, tools, policy.transaction execute⟩

/-- The activation transaction binds the worker, ledger and destination
alongside evaluator admission before a scoped client or publication journal
becomes available to the gateway. -/
def openEvidencePostgres (prepared : ManagedPostgres) (evaluation : EvaluationAdmission.PostgresPolicy) :
    IO (Pool × ByteArray × PostgresMode.Evidence × Option EvaluationAdmission.Pool) := do
  let ⟨managed, binding, policy, destination, config, tools, execute⟩ := prepared
  let store := managed.pool.store
  let admission ← EvaluationAdmission.openPostgres execute evaluation
    (PostgresMode.statement (some binding) policy.scope evaluation.poolBinding (some policy))
  let token ← managed.readActivation
  let publication ← destination.mapM fun receiving => do
    return (⟨← NativePublication.Postgres.openJournal managed.pool receiving, receiving⟩ : Publication)
  return (⟨.inr store, config, tools, clientFor config (some token), publication⟩, binding, policy, admission)

/-- Obtain a status-only store only for a fixed-profile worker. Evidenced
launches cannot accept a success without its native result. -/
def Pool.authority (pool : Pool) : Except String ReservedStore :=
  match pool.store with
  | .inl store => .ok store
  | .inr _ => .error "a status-only authority requires fixed worker profiles"

private def Pool.placement (pool : Pool) (expected : LaunchDescriptor.Expected) :
    Except String (LiveAdmission.Placement UInt64 UInt64 String) := do
  return ⟨pool.config.name, pool.config.name, 0, 0, ← LaunchDescriptor.encode expected⟩

private def Pool.launchOffer (pool : Pool) (job : Iets.Job) (output : String) :
    Except String (LaunchDescriptor.Expected × LiveAdmission.Placement UInt64 UInt64 String) := do
  let expected ← pool.config.expected pool.tools job output
  return (expected, ← pool.placement expected)

/-- Reconstruct the descriptor for a catalog observation without granting
a planner access to an evidenced authority. -/
def Pool.descriptor (pool : Pool) (job : Iets.Job) (output : String) : Except String String := do
  return (← pool.launchOffer job output).2.descriptor

/-- One eligible worker. The admission caller supplies the generation
to Placement.firstCall. Selection alone grants no launch permission. The
caller pins this worker to the authority. The call carries the claimant
and descriptor but omits the endpoint and worker name. -/
def Pool.offer (pool : Pool) (job : Iets.Job) (output : String) :
    Except String (LiveAdmission.Placement UInt64 UInt64 String) := do
  return (← pool.launchOffer job output).2

private def acceptsResult (expected : LaunchDescriptor.Expected) (reported : Hydra.Agent.Control.Evidence) : Bool :=
  reported.derivationPath == expected.derivationPath && reported.outputName == expected.outputName &&
    expected.outputPath.all (· == reported.outputPath)

private def currentGrant (store : ReservedStore UInt64 UInt64 String Decision Read) (grant : Grant) : IO Bool := do
  return (← current store grant.handle.key).any fun actual =>
    decide (actual.handle = grant.handle)

/-- A committed decision or a strictly later assignment establishes that
the exact older dispatch cannot acquire new authority. A missing entry or
a missing current launch observation supplies no retirement evidence. -/
def permitsRetirement (assignment : Authorized.Assignment) : Authorized.Entry → Bool
  | .terminal winner _ => decide (assignment ≤ winner)
  | .pending (some successor) => decide (assignment < successor)
  | .unknown | .pending none => false

/-- Retirement eligibility survives logical reconciliation in the sense
that the same grant cannot commit its first decision in any later state of
the same authority. Physical quiescence still needs worker evidence. -/
theorem retirement_has_no_later_first_commit {before after : Authorized.State}
    (steps : Relation.ReflTransGen Authorized.State.Step before after) (key : Key)
    (assignment : Authorized.Assignment) (outcome : Outcome)
    (eligible : permitsRetirement assignment (before key) = true) :
    (after.resolve key assignment outcome).1 ≠ .committed := by
  cases snapshot : before key with
  | unknown => simp [snapshot, permitsRetirement] at eligible
  | pending current =>
    cases current with
    | none => simp [snapshot, permitsRetirement] at eligible
    | some successor =>
      have bound : assignment < successor := by simpa [snapshot, permitsRetirement] using eligible
      have observed : (before key).assignment = some successor := by
        simp [snapshot, Authorized.Entry.assignment]
      simp [Authorized.State.stale_through_steps steps key observed bound outcome]
  | terminal _ recorded =>
    intro committed
    have pending := (Authorized.State.resolve_commits_iff after key assignment outcome).mp committed
    have retained : (key, recorded) ∈ before.history.decisions := by
      change before.history.read key = .terminal recorded
      simp [Authorized.State.history, History.read, snapshot, Authorized.Entry.observe]
    have observed := Authorized.State.decisions_subset_steps steps retained
    change after.history.read key = .terminal recorded at observed
    simp [Authorized.State.history, History.read, pending, Authorized.Entry.observe] at observed

/-- The assignment recorded on the terminal decision must be the assignment
from the exact original grant. -/
private def winningGrant (store : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) :
    IO (Option Grant) := do
  let .granted grant ← recover store call | return none
  return if grant.handle.dispatch.assignment = assignment then some grant else none

private def Pool.completed (pool : Pool) (store : EvidenceStore) (key : Key) (job : Iets.Job)
    (output : String) : IO (Observation × Option NativePublication.Completed) := do
  let .ok expected := pool.config.expected pool.tools job output | return (← store.readStatus key, none)
  NativePublication.readCompleted store ((← IO.ofExcept (pool.placement expected)).firstCall key)

/-- Read historical success from the exact winning grant. The fixed-profile
mode knows the path before launch. The evidenced mode reads the actual
selected path committed with the terminal decision. -/
def Pool.observe (pool : Pool) (key : Key) (job : Iets.Job) (output : String) :
    IO (Observation × Option Realized) := do
  match pool.store with
  | .inl store =>
    let authority ← store.authority key
    let status := authority.observe
    let .terminal assignment .succeeded := authority | return (status, none)
    let .ok expected := pool.config.expected pool.tools job output | return (status, none)
    let call := (← IO.ofExcept (pool.placement expected)).firstCall key
    let some _ ← winningGrant store call assignment | return (status, none)
    return (status, expected.outputPath.map (⟨·, some pool.config.name⟩))
  | .inr store =>
    let (status, result) ← pool.completed store key job output
    return (status, result.map fun completed => ⟨completed.receipt.result.path, some pool.config.name⟩)

abbrev Reply := Observation × Option Realized × Option (Hydra.Jobset.Publication × Option String)

/-- Keep the exact live evidence alongside the historical result until
the gateway can check every selected sibling in the same registry. -/
def Pool.inspect (pool : Pool) (key : Key) (job : Iets.Job) (output : String) :
    IO (Reply × Option NativePublication.Member) := do
  let (.inr store, some publication) := (pool.store, pool.publication) | do
    let (status, result) ← pool.observe key job output
    return ((status, result, none), none)
  let (history, completed) ← pool.completed store key job output
  let .terminal .succeeded := history | return ((history, none, none), none)
  let result := completed.map fun fact => (⟨fact.receipt.result.path, some pool.config.name⟩ : Realized)
  let current ← (do
    let some completed := completed | return none
    let observed ← NativePublication.observe publication.journal publication.destination completed
    return observed.map (fun live => ⟨publication.destination, completed, live⟩) :
      IO (Option NativePublication.Member)).toBaseIO
  let (root, message) := match current with
    | .ok (some member) => (some member.result.receipt.result.path, none)
    | .ok none => (none, some "Current retention is unconfirmed")
    | .error _ => (none, some "Current retention verification failed")
  return ((history, result, some (⟨publication.destination.name, root.isSome, message⟩, root)),
    current.toOption.join)

/-- Read historical success and the current publication of one output. -/
def Pool.observePublication (pool : Pool) (key : Key) (job : Iets.Job) (output : String) : IO Reply := do
  return (← pool.inspect key job output).1

/-- A historical reader has no launch, grant or retirement operations. -/
structure Observer where
  inspect : Key → Iets.Job → String → IO (Reply × Option NativePublication.Member)
  destination : Option NativePublication.Destination

def Observer.observePublication (observer : Observer) (key : Key) (job : Iets.Job)
    (output : String) : IO Reply := do
  return (← observer.inspect key job output).1

def Pool.observer (pool : Pool) : Observer := ⟨pool.inspect, pool.publication.map (·.destination)⟩

/-- Advance the exact current held grant and re-read it before proposing a
worker result. A committed successor or terminal decision permits seeking
retirement of the recovered grant, including while the successor is pending.
Only the worker's settlement operation can release a held launch. The return
value confirms a terminal decision and absence of this grant's hold. -/
private def advanceHeld (pool : Pool) (store : ReservedStore UInt64 UInt64 String Decision Read)
    (expected : LaunchDescriptor.Expected) (grant : Grant) : IO Bool := do
  let key := grant.handle.key
  if ← currentGrant store grant then
    let observed ← pool.client.advance grant fun evidence =>
      if acceptsResult expected evidence then currentGrant store grant else pure false
    let rejection := match observed with
      | .error (.command .bind .launchRejected) => some "The native worker rejected the exact launch descriptor"
      | .error (.command .bind .scopeRejected) => some "The native worker rejected the reservation scope or claimant"
      | _ => none
    if let some message := rejection then
      if ← currentGrant store grant then
        throw (IO.userError message)
  let assignment := grant.handle.dispatch.assignment
  let authority ← store.authority key
  unless permitsRetirement assignment authority do return false
  let hold := (key, assignment)
  if (← store.held).contains hold then
    discard <| pool.client.retire grant
    if (← store.held).contains hold then return false
  return match authority with
    | .terminal .. => true
    | _ => false


private abbrev FirstCall := Hydra.GrantProposal.Call UInt64 UInt64 String

private def prepareFresh (pool : Pool) (store : ReservedStore UInt64 UInt64 String Decision Read)
    (call : FirstCall) : IO Unit := do
  if let some scope := pool.config.dynamicScope then
    if (← store.lookupGrantReceipt call.key call.operation call.request).isNone then
      let ⟨_, launch⟩ ← IO.ofExcept (LaunchScope.resolve (scope.launch pool.tools) call.request.descriptor)
      discard <| launch.prepare pool.tools.nix

end Hydra.Web.Jobsets.NativeWorker

namespace Hydra.Web.Jobsets.NativeAdmission

open Hydra.Controller

/-- Pending submissions, like fresh calls, must match a current first-grant
offer. A prepared call can outlive this controller's configured scope. -/
def authorize (work : Array (LiveAdmission.Work UInt64 UInt64 String)) :
    AdmissionLoop.Authorize UInt64 UInt64 String := fun call submit => do
  if work.any (fun row => decide (row.kind = .realization) &&
      row.placements.any fun offer => decide (offer.firstCall row.key = call))
  then return some (← submit)
  else return none

/-- The authorization callback returns a submission result exactly when
the captured work contains this first call and the action yields that
result. This includes the same final I/O state. -/
theorem authorize_some_iff (work : Array (LiveAdmission.Work UInt64 UInt64 String))
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (submit : BaseIO (PreparedGrant.Result call)) (result : PreparedGrant.Result call)
    (s t : ST.Internal.Void IO.RealWorld) :
    authorize work call submit s = .ok (some result) t ↔
      (∃ row ∈ work, row.kind = .realization ∧
        ∃ offer ∈ row.placements, offer.firstCall row.key = call) ∧
      submit s = ⟨result, t⟩ := by
  unfold authorize
  simp only [Array.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Array.mem_iff_getElem]
  simp
  split <;> rename_i h
  · simp only [h, true_and]
    change EST.Out.ok (some (submit s).val) (submit s).state = EST.Out.ok (some result) t ↔ _
    cases submit s
    simp
  · simp only [h, false_and, iff_false]
    intro bad
    cases bad

end Hydra.Web.Jobsets.NativeAdmission

namespace Hydra.Web.Jobsets.NativeWorker

open Hydra.Controller Hydra.Completion Hydra.Evaluator Hydra.Controller.WorkerDispatch

/-- Run one planning pass on the worker's own authority. Only an authorized
submission can prepare a dynamic launch. A retry with no visible grant must
repeat preparation. Receipt recovery needs no source store. The caller
supplies the selected job from the registration under this pool’s policy. -/
def Pool.admit (pool : Pool) (journal : GrantProposalJournal.Journal UInt64 UInt64 String)
    (resource : String) (limit : Nat) (id : String)
    (intents : RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray)
    (selection : RealizationHandoff.SelectedIntent → IO (Option Iets.Job))
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) : IO Unit := do
  let work ← LiveAdmission.realizations intents fun intent => do
    let some job ← selection intent | return #[]
    let .ok offer := pool.offer job intent.origin.selection | return #[]
    return #[offer]
  let run {Decision Read : Type} (store : ReservedStore UInt64 UInt64 String Decision Read) := do
    let guarded := { store with grant := fun key operation request => do
      prepareFresh pool store ⟨key, operation, request⟩
      store.grant key operation request }
    discard <| LiveAdmission.run journal guarded resource limit (pure ⟨id, work⟩)
      planner (NativeAdmission.authorize work) (pure .stop) observe
  match pool.store with
  | .inl store => run store
  | .inr store => run store

private def publishCompleted (pool : Pool) (store : EvidenceStore) (key : Key)
    (job : Iets.Job) (output : String) (result : Bool) : IO Bool := do
  let some publication := pool.publication | return result
  let (history, completed) ← pool.completed store key job output
  let .terminal .succeeded := history | return result
  let some completed := completed | throw (IO.userError "The exact historical worker result is unconfirmed")
  unless ← NativePublication.publish publication.journal publication.destination completed do return false
  return result

private def Pool.recovered (pool : Pool) (call : FirstCall) : IO Hydra.Controller.WorkerDispatch.Recovery :=
  match pool.store with
  | .inl store => recover store call
  | .inr store => recover store call

/-- Read the exact proposal receipt without granting or resolving work. -/
def Pool.lookupGrantReceipt (pool : Pool) (call : FirstCall) : IO (Option GrantRecovery.Result) :=
  match pool.store with
  | .inl store => store.lookupGrantReceipt call.key call.operation call.request
  | .inr store => store.lookupGrantReceipt call.key call.operation call.request

/-- Missing and refused receipts leave work pending. A true result requires
a terminal decision and retirement of this hold. Observe the winner separately. -/
def Pool.advanceGranted (pool : Pool) (key : Key) (job : Iets.Job) (output : String) : IO Bool := do
  let (expected, offer) ← IO.ofExcept (pool.launchOffer job output)
  let .granted grant ← pool.recovered (offer.firstCall key) | return false
  match pool.store with
  | .inl store => advanceHeld pool store expected grant
  | .inr store =>
    publishCompleted pool store key job output (← advanceHeld pool store expected grant)

/-- A positive return requires a successful receipt for the exact offer's
first call, from the pool that supplies the placement. This does not assert
that this grant won the subsequent terminal decision. -/
theorem Pool.advanceGranted_receipt (pool : Pool) (key : Key) (job : Iets.Job) (output : String)
    {s t : ST.Internal.Void IO.RealWorld}
    (advanced : pool.advanceGranted key job output s = .ok true t) :
    ∃ offer assignment u, pool.offer job output = .ok offer ∧
      pool.lookupGrantReceipt (offer.firstCall key) s = .ok (some (.recorded (.granted assignment))) u := by
  unfold advanceGranted at advanced
  cases fixed : pool.launchOffer job output with
  | error e =>
    rw [fixed] at advanced
    change EST.Out.error _ _ = EST.Out.ok true t at advanced
    contradiction
  | ok pair =>
    obtain ⟨expected, offer⟩ := pair
    rw [fixed] at advanced
    change EST.bind (pool.recovered (offer.firstCall key)) _ s = _ at advanced
    unfold EST.bind at advanced
    cases receipt : pool.recovered (offer.firstCall key) s with
    | error e u => simp [receipt] at advanced
    | ok seen u =>
      cases seen with
      | unobserved | refused _ =>
        rw [receipt] at advanced
        change EST.Out.ok false u = EST.Out.ok true t at advanced
        cases advanced
      | granted grant =>
        refine ⟨offer, grant.handle.dispatch.assignment, u, by unfold Pool.offer; rw [fixed]; rfl, ?_⟩
        unfold recovered at receipt
        unfold lookupGrantReceipt
        cases h : pool.store <;> rw [h] at receipt <;>
          obtain ⟨assignment, lookup, handle⟩ := (recover_iff _ _ _).mp receipt <;>
          rw [handle] <;> exact lookup

/-- A missing receipt causes no worker command, publication or reservation.
Another controller may still commit the grant later. -/
theorem Pool.advanceGranted_missing (pool : Pool) (key : Key) (job : Iets.Job) (output : String)
    {s t : ST.Internal.Void IO.RealWorld} {offer}
    (offered : pool.offer job output = .ok offer)
    (missing : pool.lookupGrantReceipt (offer.firstCall key) s = .ok none t) :
    pool.advanceGranted key job output s = .ok false t := by
  unfold Pool.offer at offered
  cases fixed : pool.launchOffer job output with
  | error e =>
    rw [fixed] at offered
    change Except.error e = Except.ok offer at offered
    contradiction
  | ok pair =>
    obtain ⟨expected, placement⟩ := pair
    rw [fixed] at offered
    change Except.ok placement = Except.ok offer at offered
    cases offered
    unfold advanceGranted
    rw [fixed]
    change EST.bind (pool.recovered (offer.firstCall key)) _ s = _
    have absent : pool.recovered (offer.firstCall key) s = .ok .unobserved t := by
      have noGrant {D R : Type} (store : ReservedStore UInt64 UInt64 String D R) (call : FirstCall)
          (noneSeen : store.lookupGrantReceipt call.key call.operation call.request s = .ok none t) :
          recover store call s = .ok .unobserved t := by
        unfold recover
        change EST.bind (store.lookupGrantReceipt call.key call.operation call.request) _ s = _
        unfold EST.bind
        rw [noneSeen]
        rfl
      unfold recovered
      unfold lookupGrantReceipt at missing
      cases h : pool.store <;> rw [h] at missing <;> exact noGrant _ _ missing
    unfold EST.bind
    rw [absent]
    rfl

private def advanceWith (pool : Pool) (store : ReservedStore UInt64 UInt64 String Decision Read)
    (key : Key) (job : Iets.Job) (output : String) : IO Bool := do
  let (expected, offer) ← IO.ofExcept (pool.launchOffer job output)
  let call := offer.firstCall key
  prepareFresh pool store call
  store.reserve key
  match ← store.grant key call.operation call.request with
  | .reservationRefused => return false
  | .grant (.recorded (.granted _)) => pure ()
  | _ => throw (IO.userError "the native worker grant differs from the retained admission")
  let .granted grant ← recover store call | return false
  advanceHeld pool store expected grant

/-- Run the same launch protocol for scalar and evidenced completion. -/
def Pool.advance (pool : Pool) (key : Key) (job : Iets.Job) (output : String) : IO Bool :=
  match pool.store with
  | .inl store => advanceWith pool store key job output
  | .inr store => do
    let result ← advanceWith pool store key job output
    publishCompleted pool store key job output result

end Hydra.Web.Jobsets.NativeWorker
