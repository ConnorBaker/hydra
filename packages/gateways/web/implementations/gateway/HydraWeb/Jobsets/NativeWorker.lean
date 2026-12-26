module

public import HydraAdmission.LiveAdmission
public import HydraFoundation.Hex
public import HydraWebLocal.Jobsets
public import HydraWorkerRecoverySQLite.Recovery
public import HydraWorkerRecoveryPostgres.Service
public import HydraWorkerRecoveryPostgres.Evidence
public import HydraNixExecution.LaunchScope
public import HydraCompletionSQLite.Reserved
public import HydraDeliverySQLite.NativePublication
public import HydraDeliveryPostgres.NativePublication
public import HydraWorkerRpc.WorkerDispatch.Grpc
public import HydraTransport.Grpc
public import HydraWeb.Jobsets.EvaluationAdmission
public import HydraWeb.Jobsets.PostgresMode
public import HydraWeb.Jobsets.SQLiteMode
import HydraFoundation.Config

/-! A realization route for a configured native worker.
The controller acquires or recovers the exact reservation. The worker alone consumes
the launch permission and settles after its execution boundary confirms
quiescence. A transport cut stays pending reconciliation. -/

public section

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

/-- Endpoint mobility policy for a static-profile native worker. -/
inductive StaticEndpoint where
  /-- Fixed endpoint; address is bound into the registry policy. -/
  | fixed
  /-- Movable endpoint with an optional legacy previous address for migration. -/
  | movable (previous : Option Endpoint := none)

/-- Mutually exclusive worker scope: either static profiles (optionally movable)
or a dynamic scope with optional retained publication. -/
inductive WorkerScope where
  | staticProfiles (profiles : Array Profile) (endpoint : StaticEndpoint := .fixed)
  | dynamic (scope : DynamicScope) (publication : Option NativePublication.Config := none)

structure Config where
  name : String
  host : String
  port : Nat
  scope : WorkerScope

/-- Projection: configured static profiles (empty for dynamic-scope workers). -/
@[expose] public def Config.profiles (config : Config) : Array Profile :=
  match config.scope with
  | .staticProfiles profiles _ => profiles
  | .dynamic .. => #[]

/-- Projection: dynamic scope configuration, if enabled. -/
@[expose] public def Config.dynamicScope (config : Config) : Option DynamicScope :=
  match config.scope with
  | .dynamic scope _ => some scope
  | .staticProfiles .. => none

/-- Projection: native retained publication configuration, if enabled. -/
@[expose] public def Config.publication (config : Config) : Option NativePublication.Config :=
  match config.scope with
  | .dynamic _ publication => publication
  | .staticProfiles .. => none

/-- Projection: whether a static-profile worker allows a movable endpoint. -/
@[expose] public def Config.movableEndpoint (config : Config) : Option Bool :=
  match config.scope with
  | .staticProfiles _ (.movable _) => some true
  | _ => none

/-- Projection: previous endpoint recorded for a movable static-profile worker. -/
@[expose] public def Config.previousEndpoint (config : Config) : Option Endpoint :=
  match config.scope with
  | .staticProfiles _ (.movable prev) => prev
  | _ => none

instance : ToJson Config where
  toJson config :=
    let base := [
      ("name", toJson config.name),
      ("host", toJson config.host),
      ("port", toJson config.port),
      ("profiles", toJson config.profiles)]
    let scopeFields := match config.scope with
      | .staticProfiles _ .fixed => []
      | .staticProfiles _ (.movable prev) =>
        [("movableEndpoint", toJson true)] ++
          (prev.map fun p => ("previousEndpoint", toJson p)).toList
      | .dynamic scope pub =>
        [("dynamicScope", toJson scope)] ++
          (pub.map fun p => ("publication", toJson p)).toList
    Json.mkObj (base ++ scopeFields)

instance : FromJson Config where
  fromJson? json := Hydra.Config.decodeObj json fun fields =>
    ((fun name host port profiles movable prev dynamic pub =>
        (name, host, port, profiles, movable, prev, dynamic, pub)) <$>
      Hydra.Config.field fields "name" <*>
      Hydra.Config.field fields "host" <*>
      Hydra.Config.field fields "port" <*>
      Hydra.Config.fieldD fields "profiles" #[] <*>
      Hydra.Config.optField fields "movableEndpoint" <*>
      Hydra.Config.optField fields "previousEndpoint" <*>
      Hydra.Config.optField fields "dynamicScope" <*>
      Hydra.Config.optField fields "publication").andThen fun
      | (name, host, port, profiles, movable, prev, some dyn, pub) =>
        if !profiles.isEmpty || movable == some true || prev.isSome then
          .fail "dynamicScope requires a fixed endpoint without legacy profiles"
        else
          .ok ⟨name, host, port, .dynamic dyn pub⟩
      | (name, host, port, profiles, movable, prev, none, pub) =>
        if pub.isSome then
          .fail "native retained publication requires dynamicScope"
        else if let some previous := prev then
          if movable != some true then
            .fail "previousEndpoint requires a valid IPv4 endpoint and movableEndpoint"
          else
            .ok ⟨name, host, port, .staticProfiles profiles (.movable (some previous))⟩
        else if movable == some true then
          .ok ⟨name, host, port, .staticProfiles profiles (.movable none)⟩
        else
          .ok ⟨name, host, port, .staticProfiles profiles .fixed⟩

private def Config.orderedProfiles (config : Config) : Array Profile :=
  config.profiles.qsort (fun left right => left.key < right.key)

private def jsonBytes (fields : List (String × Json)) : ByteArray :=
  (Json.mkObj fields).compress.toUTF8

private def poolFields (pool : String) (slots : UInt64) : List (String × Json) :=
  [("pool", toJson pool), ("slots", toJson (toString slots)), ("claimant", toJson (0 : Nat))]

/-- The original address-bound registry policy. Preserve these exact bytes
for gateways and grants initialized with this version. -/
def Config.binding (config : Config) (tools : Tools) : ByteArray :=
  let route := Json.mkObj [
    ("name", toJson config.name), ("host", toJson config.host), ("port", toJson config.port),
    ("profiles", toJson config.orderedProfiles)]
  jsonBytes [
    ("version", toJson (1 : Nat)), ("route", route),
    ("originStore", toJson tools.store), ("storeDir", toJson tools.storeDir.toString)]

/-- Retain the worker policy, the reservation pool and claimant independently
of which network address this gateway uses to reach its worker. -/
def Config.movableBinding (config : Config) (tools : Tools) (pool : String) (slots : UInt64) : ByteArray :=
  jsonBytes <| [
    ("version", toJson (2 : Nat)), ("worker", toJson config.name),
    ("profiles", toJson config.orderedProfiles), ("originStore", toJson tools.store),
    ("storeDir", toJson tools.storeDir.toString)] ++ poolFields pool slots

/-- Keep the evidenced worker policy fixed for every gateway sharing the registry. -/
def Config.evidenceBinding (config : Config) (tools : Tools) (pool : String) (slots : UInt64)
    (publication : Option String := none) : ByteArray :=
  jsonBytes <| [
    ("version", toJson (3 : Nat)), ("name", toJson config.name),
    ("host", toJson config.host), ("port", toJson config.port), ("scope", toJson config.dynamicScope),
    ("storeDir", toJson tools.storeDir.toString)] ++ poolFields pool slots ++
    (publication.map fun binding => ("publication", toJson binding)).toList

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
  | .headless => jsonBytes [("headlessReconciliation", .bool true), ("worker", worker)]
  | .planned =>
    jsonBytes [("headlessReconciliation", .bool true), ("plannedRealization", .bool true),
      ("worker", worker)]

private def Endpoint.valid (endpoint : Endpoint) : Bool :=
  Hydra.Transport.Grpc.validClientHost endpoint.host && 0 < endpoint.port && endpoint.port < UInt16.size

def Profile.expected (profile : Profile) (tools : Tools) : LaunchDescriptor.Expected :=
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
  match config.scope with
  | .dynamic scope _ =>
    unless LaunchDescriptor.validProfile scope.key && scope.originStore == tools.store &&
        !scope.targetStore.trimAscii.isEmpty && !scope.originStore.trimAscii.isEmpty &&
        tools.storeDir.isAbsolute && !scope.systems.isEmpty &&
        scope.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError "configure a valid dynamicScope key, evaluation store, target store, and supported systems")
  | .staticProfiles profiles endpoint =>
    if profiles.isEmpty then throw (IO.userError "configure realization worker profiles or dynamicScope")
    if let .movable (some previous) := endpoint then
      unless previous.valid do
        throw (IO.userError "previousEndpoint requires a valid IPv4 endpoint and movableEndpoint")
    let mut keys : Std.HashSet String := {}
    let mut outputs : Std.HashSet (String × String) := {}
    for profile in profiles do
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

def Config.expected (config : Config) (tools : Tools) (job : Iets.Job) (output : String) :
    Except String LaunchDescriptor.Expected := do
  if let some scope := config.dynamicScope then
    let request ← DerivationEvidence.request tools.storeDir job output
    return ⟨scope.key, job.drvPath, output, request.reportedPath, some tools.storeDir.toString,
      some scope.originStore, some scope.targetStore⟩
  return (← config.profileFor job output).expected tools

abbrev EvidenceStore := ReservedEvidenceStore UInt64 UInt64 String ByteArray

structure Publication where
  private mk ::
  journal : NativePublication.Journal
  destination : NativePublication.Destination

structure Pool where
  private mk ::
  store : Sum ReservedStore EvidenceStore
  config : Config
  tools : Tools
  private client : Client
  publication : Option Publication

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
  match config.scope with
  | .dynamic _ pub =>
    let store ← ReservedSQLite.openEvidenceStore sqlite database pool slots
    discard <| Hydra.Agent.Recovery.openEvidenceSQLite sqlite database
    let destination ← pub.mapM (NativePublication.openDestination tools.nix tools.nixStore tools.storeDir)
    let scope ← SQLiteMode.bindEvidencedWorker sqlite database
      (policy.binding (config.evidenceBinding tools pool slots (destination.map NativePublication.Destination.binding)))
    let publication ← destination.mapM fun receiving => do
      return (⟨← NativePublication.SQLite.openJournal sqlite database, receiving⟩ : Publication)
    return ⟨.inr store, config, tools, clientFor config (some scope), publication⟩
  | .staticProfiles profiles (.movable previousEndpoint) =>
    let store ← ReservedSQLite.openStore sqlite database pool slots
    discard <| Hydra.Agent.Recovery.openSQLite sqlite database
    let legacy := previousEndpoint.map fun previous =>
      ({ config with host := previous.host, port := previous.port,
                     scope := .staticProfiles profiles .fixed } : Config).binding tools
    let scope ← SQLiteMode.bindMovableWorker sqlite database (config.movableBinding tools pool slots) legacy
    openWith store config tools (some scope)
  | .staticProfiles _ .fixed =>
    let store ← ReservedSQLite.openStore sqlite database pool slots
    discard <| Hydra.Agent.Recovery.openSQLite sqlite database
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
  private publication : Postgres.Evidence.PublicationAuthority
  private binding : ByteArray
  private policy : PostgresMode.Evidence
  private destination : Option NativePublication.Destination
  private config : Config
  private tools : Tools
  execute : Hydra.Sql.Postgres.Transaction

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
  let ((managed, publication), execute) ← match service, route with
    | some fixed, none => do
      pure (← RecoveryPostgres.openEvidenceService fixed pool slots, fixed.transaction)
    | none, some target => do
      pure (← RecoveryPostgres.Routing.openEvidencePool target pool slots, target.transaction)
    | _, _ => throw (IO.userError "dynamicScope requires one PostgreSQL service or route")
  let some lineage := managed.pool.store.lineage | throw (IO.userError "missing managed PostgreSQL ledger")
  let identity ← IO.ofExcept (PostgresMode.parseIdentity lineage.identity)
  let policy : PostgresMode.Evidence := ⟨pool, slots, identity, destination.map (·.binding),
    route.map (·.scope), PostgresMode.authority route⟩
  let route := config.evidenceBinding tools policy.pool policy.slots policy.destination
  let binding := (Json.mkObj [
    ("managedPostgres", toJson (Hydra.Hex.encode route)),
    ("domain", toJson lineage.domain), ("identity", toJson lineage.identity)
  ]).compress.toUTF8
  return ⟨managed, publication, admission.binding binding, policy, destination, config, tools, policy.transaction execute⟩

/-- The activation transaction binds the worker, ledger and destination
alongside evaluator admission before a scoped client or publication journal
becomes available to the gateway. -/
def openEvidencePostgres (prepared : ManagedPostgres) (evaluation : EvaluationAdmission.PostgresPolicy) :
    IO (Pool × ByteArray × PostgresMode.Evidence × Option EvaluationAdmission.Pool) := do
  let ⟨managed, publicationAuth, binding, policy, destination, config, tools, execute⟩ := prepared
  let store := managed.pool.store
  let admission ← EvaluationAdmission.openPostgres execute evaluation
    (PostgresMode.statement (some binding) policy.scope evaluation.poolBinding (some policy))
  let token ← managed.readActivation
  let publication ← destination.mapM fun receiving => do
    return (⟨← NativePublication.Postgres.openJournal publicationAuth receiving, receiving⟩ : Publication)
  return (⟨.inr store, config, tools, clientFor config (some token), publication⟩, binding, policy, admission)

/-- Obtain a status-only store only for a fixed-profile worker. Evidenced
launches cannot accept a success without its native result. -/
def Pool.authority (pool : Pool) : Except String ReservedStore :=
  match pool.store with
  | .inl store => .ok store
  | .inr _ => .error "a status-only authority requires fixed worker profiles"

def Pool.placement (pool : Pool) (expected : LaunchDescriptor.Expected) :
    Except String (LiveAdmission.Placement UInt64 UInt64 String) := do
  return ⟨pool.config.name, pool.config.name, 0, 0, ← LaunchDescriptor.encode expected⟩

def Pool.launchOffer (pool : Pool) (job : Iets.Job) (output : String) :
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

/-- The assignment recorded on the terminal decision must be the assignment
from the exact original grant. -/
private def winningGrant (store : ReservedStore UInt64 UInt64 String Decision Read)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) :
    IO (Option Grant) := do
  let .granted grant ← recover store call | return none
  return if grant.handle.dispatch.assignment = assignment then some grant else none

def Pool.completed (pool : Pool) (store : EvidenceStore) (key : Key) (job : Iets.Job)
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

abbrev FirstCall := Hydra.GrantProposal.Call UInt64 UInt64 String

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

private def Pool.withStore {α : Type} (pool : Pool)
    (k : ∀ {Decision Read : Type}, ReservedStore UInt64 UInt64 String Decision Read → α) : α :=
  match pool.store with
  | .inl store => k store
  | .inr store => k store

def Pool.recovered (pool : Pool) (call : FirstCall) : IO Hydra.Controller.WorkerDispatch.Recovery :=
  pool.withStore (recover · call)

/-- Read the exact proposal receipt without granting or resolving work. -/
def Pool.lookupGrantReceipt (pool : Pool) (call : FirstCall) : IO (Option GrantRecovery.Result) :=
  pool.withStore (·.lookupGrantReceipt call.key call.operation call.request)

/-- Missing and refused receipts leave work pending. A true result requires
a terminal decision and retirement of this hold. Observe the winner separately. -/
def Pool.advanceGranted (pool : Pool) (key : Key) (job : Iets.Job) (output : String) : IO Bool := do
  let (expected, offer) ← IO.ofExcept (pool.launchOffer job output)
  let .granted grant ← pool.recovered (offer.firstCall key) | return false
  let done ← pool.withStore (advanceHeld pool · expected grant)
  match pool.store with
  | .inl _ => pure done
  | .inr store => publishCompleted pool store key job output done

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
def Pool.advance (pool : Pool) (key : Key) (job : Iets.Job) (output : String) : IO Bool := do
  let result ← pool.withStore (advanceWith pool · key job output)
  match pool.store with
  | .inl _ => pure result
  | .inr store => publishCompleted pool store key job output result

end Hydra.Web.Jobsets.NativeWorker
