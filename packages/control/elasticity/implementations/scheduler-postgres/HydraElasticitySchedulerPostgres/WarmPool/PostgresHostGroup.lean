module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.BlockingReason
public import HydraElasticity.WarmPool.Storage
public import HydraElasticityPostgres.Managed
public import HydraElasticitySchedulerPostgres.WarmPool.HostGroupActivation
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc
public import HydraWorkerRpc.Grpc.RouteCheck
public import Lean.Data.Json
import HydraCompletionPostgres.ResourceReserved
import HydraSqlPostgres.Codec

/-!
Elected multi-host NixOS/EC2 lifecycle controller for a PostgreSQL-backed
managed warm pool (`PostgresHostGroup`).

One elected scaler coordinates a fixed roster of remote realization hosts over
authenticated `RouteCheck` probes, the shared `WarmPool` launch gate, and the
PostgreSQL `ExecutorDirectory`. Held slots are never closed, directory entries
that already match the admitted serving instance are not redundantly refreshed,
and contested or superseded elections return an explicit non-elected status
without mutating any slot.
-/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.Agent (WorkerInstance)
open Hydra.Completion
open Hydra.Controller
open Lean (FromJson Json ToJson fromJson? toJson)

/-- Configuration for one host member in a managed warm fleet. -/
public structure HostMember where
  claimant : UInt64
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  drainRequested : Bool := false
  /-- Optional operator-supplied invocation identity to verify live via `RouteCheck`
  before admitting a fresh or diskless-replaced worker under election. When `none`,
  the controller only challenges already admitted or directory-recorded identities. -/
  expectedWorker : Option WorkerInstance := none
  deriving DecidableEq, Repr

public instance : ToJson HostMember where
  toJson m := Json.mkObj <|
    [ ("claimant", toJson m.claimant)
    , ("host", toJson m.host)
    , ("port", toJson m.port)
    , ("timeoutMs", toJson m.timeoutMs)
    , ("drainRequested", toJson m.drainRequested)
    ] ++ match m.expectedWorker with
      | none => []
      | some w => [("expectedWorker", Json.str w.text)]

public def decodeExpectedWorker (raw : Json) : Hydra.Config.Validate String WorkerInstance :=
  match fromJson? (α := String) raw with
  | .error err => .fail err
  | .ok text => Hydra.Config.Validate.ofExcept (WorkerInstance.parse text)

public def decodeHostMemberJson (json : Json) : Hydra.Config.Validate String HostMember :=
  match json.getObj? with
  | .error err => .fail err
  | .ok obj =>
    let schema : Hydra.Config.SchemaObj HostMember :=
      HostMember.mk <$>
        Hydra.Config.SchemaObj.field "claimant" <*>
        Hydra.Config.SchemaObj.field "host" <*>
        Hydra.Config.SchemaObj.field "port" <*>
        Hydra.Config.SchemaObj.optField "timeoutMs" <*>
        Hydra.Config.SchemaObj.fieldD "drainRequested" false <*>
        Hydra.Config.SchemaObj.optFieldWith "expectedWorker" decodeExpectedWorker
    schema.checkObj obj

public instance : FromJson HostMember where
  fromJson? json := (decodeHostMemberJson json).toExceptString

/-- Deployment configuration for an elected multi-host warm pool controller. -/
public structure GroupHostConfig where
  postgres : Hydra.Sql.Postgres.ServiceTarget
  history : String
  wireHistory : String
  scope : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  claimants : Array UInt64
  members : Array HostMember
  quietMs : Nat := 1000
  allowDrain : Bool := true
  allowReopen : Bool := true
  workerActivationBarrier : Option Bool := none

public def decodeIndexedMembers (json : Json) : Hydra.Config.Validate String (Array HostMember) :=
  match json.getArr? with
  | .error err => .fail err
  | .ok items =>
    Id.run do
      let mut acc : Hydra.Config.Validate String (Array HostMember) :=
        .ok (Array.emptyWithCapacity items.size)
      for h : i in [:items.size] do
        let decoded := (decodeHostMemberJson items[i]).mapErrors fun err => s!"members[{i}]: {err}"
        acc := Array.push <$> acc <*> decoded
      return acc

public instance : FromJson GroupHostConfig where
  fromJson? json :=
    let schema : Hydra.Config.SchemaObj GroupHostConfig :=
      GroupHostConfig.mk <$>
        Hydra.Config.SchemaObj.field "postgres" <*>
        Hydra.Config.SchemaObj.field "history" <*>
        Hydra.Config.SchemaObj.field "wireHistory" <*>
        Hydra.Config.SchemaObj.field "scope" <*>
        Hydra.Config.SchemaObj.field "pool" <*>
        Hydra.Config.SchemaObj.field "resourceLimits" <*>
        Hydra.Config.SchemaObj.field "claimants" <*>
        ⟨#["members"], fun obj =>
          match obj.get? "members" with
          | some raw => decodeIndexedMembers raw
          | none => .fail "missing required field 'members'"⟩ <*>
        Hydra.Config.SchemaObj.fieldD "quietMs" 1000 <*>
        Hydra.Config.SchemaObj.fieldD "allowDrain" true <*>
        Hydra.Config.SchemaObj.fieldD "allowReopen" true <*>
        Hydra.Config.SchemaObj.optField "workerActivationBarrier"
    schema.decode json

/-- Project the shared PostgreSQL warm-fleet binding from group configuration. -/
@[expose] public def GroupHostConfig.toWarmFleet (c : GroupHostConfig) :
    WarmPool.Postgres.Config :=
  ⟨c.history, c.wireHistory, c.pool, c.resourceLimits, c.scope, c.claimants⟩

/-- Validate group configuration before contacting PostgreSQL or any worker host. -/
@[expose] public def GroupHostConfig.validate (c : GroupHostConfig) : Except String Unit :=
  if c.members.isEmpty then
    .error "group host configuration requires at least one member"
  else if c.claimants.isEmpty then
    .error "group host configuration requires at least one claimant"
  else if !c.claimants.allDistinct then
    .error "group host configuration requires distinct claimants"
  else if !c.members.allDistinctBy (·.claimant) then
    .error "group host configuration requires distinct member claimants"
  else if c.quietMs == 0 then
    .error "expected a positive quiet interval"
  else if !c.members.all (fun m =>
      Hydra.Transport.Grpc.validClientHost m.host && 0 < m.port && m.port < UInt16.size) then
    .error "expected valid member host and port"
  else if !c.members.all (fun m => c.claimants.contains m.claimant) then
    .error "group host member claimant is outside configured claimants"
  else
    .ok ()

/-- Pure reconciliation decision for a single group host member. -/
public inductive MemberAction where
  | keepServing
  | advertise
  | reopen
  | closeIdle
  | keepHeld
  | waitClosed
  deriving DecidableEq, Repr

/-- Stable label for JSON reporting of a `MemberAction`. -/
@[expose] public def MemberAction.label : MemberAction → String
  | .keepServing => "keepServing"
  | .advertise => "advertise"
  | .reopen => "reopen"
  | .closeIdle => "closeIdle"
  | .keepHeld => "keepHeld"
  | .waitClosed => "waitClosed"

/-- Decide the lifecycle action for one host member from its policy flags,
launch-gate observation, live `RouteCheck` instance probe, and directory match.
Held slots are never closed; unreachable unheld slots are only closed on an
explicit permitted drain request. -/
@[expose] public def decideMemberAction (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance) (held : Bool) (live : Option WorkerInstance)
    (directoryMatches : Bool) : MemberAction :=
  if held then
    match admitted, live with
    | some a, some actor =>
      if a == actor && !directoryMatches then .advertise else .keepHeld
    | _, _ => .keepHeld
  else if drainRequested then
    if admitted.isSome && allowDrain then .closeIdle else .waitClosed
  else
    match live with
    | some actor =>
      match admitted with
      | some a =>
        if a == actor then
          if directoryMatches then .keepServing else .advertise
        else if allowReopen then .reopen else .waitClosed
      | none =>
        if allowReopen then .reopen else .waitClosed
    | none =>
      if admitted.isSome then .keepHeld else .waitClosed

private def directoryMatchesEntry
    (entry : Option (ExecutorDirectory.Entry ExecutorDirectory.Address))
    (admitted : Option WorkerInstance)
    (address : ExecutorDirectory.Address) : Bool :=
  match entry, admitted with
  | some e, some a => !e.draining && e.route == address && e.worker == a
  | _, _ => false

private def directoryRefreshable
    (revision : Nat)
    (entry : Option (ExecutorDirectory.Entry ExecutorDirectory.Address))
    (address : ExecutorDirectory.Address) : Bool :=
  ExecutorDirectory.Entry.refreshableAt revision entry address

private def optWorkerJson : Option WorkerInstance → Json
  | some w => Json.str w.text
  | none => Json.null

private def memberEndpoint (m : HostMember) : Hydra.Transport.Grpc.Endpoint :=
  ⟨m.host, m.port.toUInt16, m.timeoutMs.getD 5000⟩

private def openDirectory (tx : Hydra.Sql.Postgres.Transaction) (cfg : GroupHostConfig) :=
  ExecutorDirectory.Postgres.openWith tx ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩

private def fleetMeta (cfg : GroupHostConfig) : List (String × Json) :=
  [("pool", Json.str cfg.pool), ("history", Json.str cfg.history)]

private def memberErrorJson (m : HostMember) (errClass msg : String) : Json :=
  Json.mkObj
    [ ("claimant", toJson m.claimant), ("host", toJson m.host), ("port", toJson m.port)
    , ("status", Json.str "error"), ("outcomeClass", Json.str errClass), ("error", Json.str msg) ]

private def probeMember
    (endpoint : Hydra.Transport.Grpc.Endpoint)
    (route : Hydra.Agent.NamedAuthority.Route)
    (expectedWorker : Option WorkerInstance)
    (admitted : Option WorkerInstance)
    (directoryWorker : Option WorkerInstance) : IO (Option WorkerInstance × Bool) := do
  -- Check basic reachability once first so an offline peer incurs at most one timeout.
  let routeReachable ← Hydra.Agent.Grpc.RouteCheck.client endpoint route
  unless routeReachable do
    return (none, false)
  if let some expected := expectedWorker then
    if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route expected then
      return (some expected, true)
    return (none, true)
  if let some a := admitted then
    if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route a then
      return (some a, true)
  if let some w := directoryWorker then
    if some w != admitted then
      if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route w then
        return (some w, true)
  return (none, true)

private def classifyGateError (attemptedGateWrite : Bool) (err : IO.Error) : String :=
  let msg := err.toString
  if attemptedGateWrite || msg.contains "uncertain warm gate write" then
    s!"[uncertain_gate_write] {msg}"
  else
    s!"[known_refusal] {msg}"

private def memberFields (allowReopen allowDrain : Bool) (m : HostMember) (demand : WarmPool.Demand)
    (live : Option WorkerInstance) (routeReachable : Bool)
    (revision : Nat) (entry : Option (ExecutorDirectory.Entry ExecutorDirectory.Address))
    (address : ExecutorDirectory.Address) (directoryMatches : Bool) (action : MemberAction)
    (hasBarrier : Bool := false) (actRow : Option ActivationRow := none)
    (fleet : Option WarmPool.Postgres.Config := none) :
    List (String × Json) :=
  let (activated, actFields) := activationMemberFields hasBarrier actRow fleet
    m.claimant m.host m.port demand.generation revision demand.admitted directoryMatches
  let reasons := WarmPool.diagnoseHostMember allowReopen allowDrain m.drainRequested
    demand.admitted demand.charged demand.generation live routeReachable
    entry.isSome (entry.map (·.draining) |>.getD false)
    (entry.map (·.route == address) |>.getD false) (entry.map (·.worker))
    m.expectedWorker (hasBarrier && demand.admitted.isSome && !activated)
  [ ("claimant", toJson m.claimant)
  , ("host", toJson m.host)
  , ("port", toJson m.port)
  , ("drainRequested", toJson m.drainRequested)
  , ("expectedWorker", optWorkerJson m.expectedWorker)
  , ("held", toJson demand.charged)
  , ("generation", toJson demand.generation)
  , ("admitted", optWorkerJson demand.admitted)
  , ("live", optWorkerJson live)
  , ("routeReachable", toJson routeReachable)
  , ("directoryRevision", toJson revision)
  , ("directoryWorker", optWorkerJson (entry.map (·.worker)))
  , ("directoryHost", match entry with | some e => Json.str e.route.host | none => Json.null)
  , ("directoryPort", match entry with | some e => toJson e.route.port | none => Json.null)
  , ("directoryDraining", toJson (entry.map (·.draining) |>.getD false))
  , ("directoryMatches", toJson directoryMatches)
  , ("readyForLaunch", toJson reasons.isEmpty)
  , ("blockingReasons", toJson reasons)
  , ("action", toJson action.label)
  ] ++ actFields

private def readDemandSnapshot (tx : Hydra.Sql.Postgres.Transaction) : IO (Option Json × Option Nat) := do
  let pulseStr ← tx "SELECT COALESCE((SELECT pulse::text FROM hydra_resource_reserved.warm_fleet WHERE singleton), '')" true
  let pulse := pulseStr.toNat?
  let hasBindings ← tx "SELECT to_regclass('hydra_realization_registration.bindings') IS NOT NULL" true
  if hasBindings != "t" then
    return (none, pulse)
  let raw ← tx "SELECT json_build_object(
    'selected', (SELECT count(*) FROM hydra_realization_registration.bindings),
    'pending', (SELECT count(*) FROM hydra_realization_registration.bindings b
      LEFT JOIN hydra_resource_reserved.recoverable_requests r
        ON r.request_id = b.request_id AND r.generation = 0
      WHERE r.state IS NULL OR r.state NOT IN ('succeeded','failed','cancelled')),
    'unreserved', (SELECT count(*) FROM hydra_realization_registration.bindings b
      LEFT JOIN hydra_resource_reserved.recoverable_requests r
        ON r.request_id = b.request_id AND r.generation = 0
      WHERE r.state IS NULL OR r.state = 'unknown'),
    'charged', (SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held),
    'singleStatementSnapshot', true)::text" true
  let parsed ← IO.ofExcept (Json.parse raw)
  return (some parsed, pulse)

private structure PreProbe where
  member : HostMember
  admitted : Option WorkerInstance
  generation : Nat
  revision : Nat
  result : Except IO.Error (Option WorkerInstance × Bool)

private def collectProbes (cfg : GroupHostConfig) (fleet : WarmPool.Postgres.Config)
    (observations : Array (UInt64 × Nat × WarmPool.Demand))
    (snapshot : ExecutorDirectory.Snapshot ExecutorDirectory.Address) :
    IO (Array PreProbe) := do
  let sortedMembers := cfg.members.qsort (fun a b => a.claimant < b.claimant)
  let mut tasks : Array (HostMember × Option WorkerInstance × Nat × Nat ×
      Task (Except IO.Error (Option WorkerInstance × Bool))) := #[]
  for m in sortedMembers do
    let some (_, _, demand) := observations.find? (fun obs => obs.1 == m.claimant)
      | throw (IO.userError s!"missing warm pool observation for claimant {m.claimant}")
    let role := ExecutorDirectory.Role.realization m.claimant
    let entry := snapshot.lookup role
    let revision := snapshot.revision role
    let task ← IO.asTask (prio := .dedicated) <|
      probeMember (memberEndpoint m) (fleet.route m.claimant)
        m.expectedWorker demand.admitted (entry.map (·.worker))
    tasks := tasks.push (m, demand.admitted, demand.generation, revision, task)
  tasks.mapM fun (m, adm, gen, rev, t) => return ⟨m, adm, gen, rev, ← IO.wait t⟩

/-- Read-only inspection of the managed warm fleet, directory snapshot,
single-statement demand counts (including unreserved selected requests), and
worker `RouteCheck` probes without writing PostgreSQL or advancing the epoch. -/
public def inspectGroup (psql : System.FilePath) (cfg : GroupHostConfig) : IO Json := do
  IO.ofExcept cfg.validate
  let tx := (cfg.postgres.connection psql).transaction
  let fleet := cfg.toWarmFleet
  let hasBarrier ← checkBarrierCompat tx cfg.workerActivationBarrier
  let actRows ← if hasBarrier then readActivationRows tx cfg.claimants else pure {}
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let directory ← openDirectory tx cfg
  let snapshot ← directory.read
  let (demandJson, pulse) ← readDemandSnapshot tx
  let preProbes ← collectProbes cfg fleet observations snapshot
  let mut memberReports : Array Json := #[]
  for pre in preProbes do
    let m := pre.member
    let some (_, _, demand) := observations.find? (fun obs => obs.1 == m.claimant)
      | throw (IO.userError s!"missing warm pool observation for claimant {m.claimant}")
    let (live, routeReachable) ← IO.ofExcept pre.result
    let role := ExecutorDirectory.Role.realization m.claimant
    let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
    let entry := snapshot.lookup role
    let directoryMatches := directoryMatchesEntry entry demand.admitted address
    let action := decideMemberAction cfg.allowReopen cfg.allowDrain m.drainRequested
      demand.admitted demand.charged live directoryMatches
    memberReports := memberReports.push (Json.mkObj
      (memberFields cfg.allowReopen cfg.allowDrain m demand live routeReachable pre.revision entry address directoryMatches action hasBarrier actRows[m.claimant]? (some fleet)))
  let observedEpoch := observations[0]? |>.map (·.2.1)
  return Json.mkObj
    ([ ("status", Json.str "ok"), ("mode", Json.str "inspect") ] ++ fleetMeta cfg ++
    (if hasBarrier then [("workerActivationBarrier", toJson true)] else []) ++
    [ ("wireHistory", Json.str cfg.wireHistory), ("scope", Json.str cfg.scope)
    , ("epoch", observedEpoch.elim Json.null toJson), ("pulse", pulse.elim Json.null toJson)
    , ("demand", demandJson.getD Json.null), ("members", Json.arr memberReports) ])

/-- Apply member reconciliation decisions using pre-fetched `RouteCheck` probe
results so zero worker network RPCs execute while holding the scaler election. -/
private def reconcileGroupWithProbes (tx : Hydra.Sql.Postgres.Transaction) (cfg : GroupHostConfig)
    (scaler : WarmPool.Scaler)
    (preProbes : Array PreProbe) : IO Json := do
  IO.ofExcept cfg.validate
  scaler.checkUsable
  let fleet := cfg.toWarmFleet
  let hasBarrier ← checkBarrierCompat tx cfg.workerActivationBarrier
  let actRows ← if hasBarrier then readActivationRows tx cfg.claimants else pure {}
  let directory ← openDirectory tx cfg
  let snapshot ← directory.read
  let sortedMembers := cfg.members.qsort (fun a b => a.claimant < b.claimant)
  let mut memberReports : Array Json := #[]
  let mut failures : Array String := #[]
  let mut scalerDisabled := false
  let mut anyUnadvertised := false
  for m in sortedMembers do
    if scalerDisabled then
      let msg := "[uncertain_gate_write] skipped after scaler became unusable"
      failures := failures.push s!"claimant {m.claimant}: {msg}"
      memberReports := memberReports.push (memberErrorJson m "uncertain_gate_write" msg)
      continue
    let mut attemptedGateWrite := false
    let mut attemptedWrite := false
    try
      let role := ExecutorDirectory.Role.realization m.claimant
      let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
      let demand ← scaler.ledger.observe m.claimant
      let entry := snapshot.lookup role
      let revision := snapshot.revision role
      let some pre := preProbes.find? (fun p => p.member.claimant == m.claimant)
        | throw (IO.userError s!"missing pre-election probe for claimant {m.claimant}")
      let (live, routeReachable) ← IO.ofExcept pre.result
      let directoryMatches := directoryMatchesEntry entry demand.admitted address
      let action := decideMemberAction cfg.allowReopen cfg.allowDrain m.drainRequested
        demand.admitted demand.charged live directoryMatches
      let mut extra : List (String × Json) := []
      let mut mutatedGate := false
      let mut mutatedDir := false
      match action with
      | .keepServing | .keepHeld | .waitClosed => pure ()
      | .advertise =>
        let some actor := demand.admitted
          | throw (IO.userError "cannot advertise without an admitted worker instance")
        if directoryRefreshable revision entry address then
          attemptedWrite := true
          let refreshed ← WarmPool.Postgres.Managed.refreshPlain tx fleet m.claimant revision actor address
          if !attemptedGateWrite then attemptedWrite := false
          unless refreshed do
            throw (IO.userError "managed directory comparison failed")
          mutatedDir := true
          extra := [("directoryUpdated", toJson true)]
        else
          extra := [("directoryUpdated", toJson false)]
      | .reopen =>
        let some actor := live
          | throw (IO.userError "cannot reopen without a confirmed live worker instance")
        if demand.admitted != some actor &&
            (demand.admitted != pre.admitted || demand.generation != pre.generation || revision != pre.revision) then
          throw (IO.userError "member admission or directory state changed during election")
        if entry.all (·.worker != actor) && !directoryRefreshable revision entry address then
          throw (IO.userError "executor directory role is draining or bound to a different route")
        attemptedGateWrite := true
        attemptedWrite := true
        scaler.ledger.reopen m.claimant actor
        mutatedGate := true
        if entry.all (·.worker != actor) then
          let refreshed ← WarmPool.Postgres.Managed.refreshPlain tx fleet m.claimant revision actor address
          unless refreshed do
            throw (IO.userError "managed directory comparison failed")
          mutatedDir := true
          extra := [("reopened", toJson true), ("directoryUpdated", toJson true)]
        else
          extra := [("reopened", toJson true), ("directoryUpdated", toJson false)]
      | .closeIdle =>
        let closed ←
          if !demand.charged && cfg.allowDrain && m.drainRequested then
            attemptedGateWrite := true
            attemptedWrite := true
            scaler.ledger.closeIdle m.claimant demand.generation
          else
            pure false
        mutatedGate := closed
        extra := [("closed", toJson closed)]
      scaler.completed m.claimant
      let postDemand ← if mutatedGate then scaler.ledger.observe m.claimant else pure demand
      let postSnapshot ← if mutatedDir then directory.read else pure snapshot
      let postEntry := if mutatedDir then postSnapshot.lookup role else entry
      let postRevision := if mutatedDir then postSnapshot.revision role else revision
      let postDirectoryMatches := directoryMatchesEntry postEntry postDemand.admitted address
      let unadvertised := postDemand.admitted.isSome && !postDirectoryMatches
      if unadvertised then anyUnadvertised := true
      let extraWithClass := extra ++ (if unadvertised then
        [("outcomeClass", Json.str "unadvertised_open_gate"), ("gateOpenedUnadvertised", toJson true)]
        else [("outcomeClass", Json.str "ok"), ("gateOpenedUnadvertised", toJson false)])
      let postAct ← if hasBarrier && mutatedGate then
        (·[m.claimant]?) <$> readActivationRows tx #[m.claimant]
        else pure actRows[m.claimant]?
      memberReports := memberReports.push (Json.mkObj
        (memberFields cfg.allowReopen cfg.allowDrain m postDemand live routeReachable
          postRevision postEntry address postDirectoryMatches action hasBarrier postAct (some fleet) ++ extraWithClass))
    catch err =>
      let classified := classifyGateError attemptedWrite err
      let errClass := if attemptedWrite || err.toString.contains "uncertain warm gate write"
        then "uncertain_gate_write" else "known_refusal"
      failures := failures.push s!"claimant {m.claimant}: {classified}"
      memberReports := memberReports.push (memberErrorJson m errClass classified)
      try
        scaler.checkUsable
      catch _ =>
        scalerDisabled := true
  scaler.checkUsable
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n" failures.toList))
  return Json.mkObj
    ([ ("status", Json.str "reconciled")
    , ("outcomeClass", Json.str (if anyUnadvertised then "unadvertised_open_gate" else "reconciled"))
    , ("gateOpenedUnadvertised", toJson anyUnadvertised)
    , ("elected", toJson true), ("epoch", toJson scaler.epoch) ] ++ fleetMeta cfg ++
    (if hasBarrier then [("workerActivationBarrier", toJson true)] else []) ++
    [ ("wireHistory", Json.str cfg.wireHistory), ("scope", Json.str cfg.scope)
    , ("members", Json.arr memberReports) ])

/-- Reconcile every configured host member in claimant order using an already
acquired `WarmPool.Scaler` handle. -/
public def reconcileGroupWith (tx : Hydra.Sql.Postgres.Transaction) (cfg : GroupHostConfig)
    (scaler : WarmPool.Scaler) : IO Json := do
  IO.ofExcept cfg.validate
  scaler.checkUsable
  let fleet := cfg.toWarmFleet
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let directory ← openDirectory tx cfg
  let preProbes ← collectProbes cfg fleet observations (← directory.read)
  reconcileGroupWithProbes tx cfg scaler preProbes

/-- Run one elected group reconciliation round. Probes all members concurrently
BEFORE acquiring election so slow or unreachable peers (whose timeout exceeds
`quietMs`) never expire an acquired election epoch. Returns an explicit
`election_missed` status without mutating any slot if election fails. -/
public def runGroupElection (psql : System.FilePath) (cfg : GroupHostConfig) : IO Json := do
  IO.ofExcept cfg.validate
  let tx := (cfg.postgres.connection psql).transaction
  let fleet := cfg.toWarmFleet
  discard <| checkBarrierCompat tx cfg.workerActivationBarrier
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let directory ← openDirectory tx cfg
  let preProbes ← collectProbes cfg fleet observations (← directory.read)
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | return Json.mkObj ([ ("status", Json.str "not_elected")
        , ("outcomeClass", Json.str "election_missed"), ("elected", toJson false)
        , ("reason", Json.str "contested_or_superseded") ] ++ fleetMeta cfg)
  reconcileGroupWithProbes tx cfg scaler preProbes

/-- Targeted single-member idle drain under `WarmPool.Postgres.Managed.Election`.
Does not probe peer workers, so a slow or offline peer cannot cause an election
timeout or interfere with closing an unheld idle gate. Refuses held slots and
disabled `allowDrain` with `[known_refusal]`. -/
public def drainGroupMember (psql : System.FilePath) (cfg : GroupHostConfig)
    (claimant : UInt64) : IO Json := do
  IO.ofExcept cfg.validate
  let some m := cfg.members.find? (·.claimant == claimant)
    | throw (IO.userError "[known_refusal] group host member claimant is not configured")
  unless cfg.allowDrain do
    throw (IO.userError "[known_refusal] cannot drain idle gate while allowDrain is disabled")
  let tx := (cfg.postgres.connection psql).transaction
  let fleet := cfg.toWarmFleet
  discard <| checkBarrierCompat tx cfg.workerActivationBarrier
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | throw (IO.userError "[election_missed] scaler election contested or superseded")
  scaler.checkUsable
  let demand ← scaler.ledger.observe claimant
  if demand.charged then
    throw (IO.userError "[known_refusal] cannot drain a held warm slot")
  if let some exp := m.expectedWorker then
    if let some adm := demand.admitted then
      if adm != exp then
        throw (IO.userError "[known_refusal] admitted worker invocation differs from configured expectedWorker")
  let directory ← openDirectory tx cfg
  let role := ExecutorDirectory.Role.realization claimant
  let mut attemptedGateWrite := false
  let closed ← try
    match demand.admitted with
    | none => pure false
    | some _ =>
      attemptedGateWrite := true
      scaler.ledger.closeIdle claimant demand.generation
  catch err =>
    throw (IO.userError (classifyGateError attemptedGateWrite err))
  let postDemand ← scaler.ledger.observe claimant
  if postDemand.charged || postDemand.admitted.isSome then
    throw (IO.userError "[known_refusal] idle gate close refused by concurrent grant or worker change")
  if closed then
    for c in cfg.claimants do
      scaler.completed c
  let postSnapshot ← directory.read
  let entry := postSnapshot.lookup role
  let revision := postSnapshot.revision role
  scaler.checkUsable
  return Json.mkObj
    ([ ("status", Json.str "drained"), ("outcomeClass", Json.str "drained")
    , ("elected", toJson true), ("epoch", toJson scaler.epoch) ] ++ fleetMeta cfg ++
    [ ("claimant", toJson claimant), ("closed", toJson closed)
    , ("alreadyClosed", toJson demand.admitted.isNone), ("held", toJson postDemand.charged)
    , ("generation", toJson postDemand.generation), ("admitted", optWorkerJson postDemand.admitted)
    , ("directoryRevision", toJson revision), ("directoryWorker", optWorkerJson (entry.map (·.worker))) ])

/-- Explicitly verify and admit one operator-supplied `WorkerInstance` for a
configured group member under the managed scaler election, invoking
`beforeElection` between the initial route probe and election acquisition.
Refuses to overwrite a differently-admitted idle gate or stale pre-election
state. -/
public def registerGroupMemberWithHook (psql : System.FilePath) (cfg : GroupHostConfig)
    (claimant : UInt64) (actor : WorkerInstance) (advertiseDirectory : Bool := true)
    (beforeElection : IO Unit := pure ()) : IO Json := do
  IO.ofExcept cfg.validate
  let some m := cfg.members.find? (·.claimant == claimant)
    | throw (IO.userError "[known_refusal] group host member claimant is not configured")
  if m.drainRequested then
    throw (IO.userError "[known_refusal] cannot register worker while drainRequested is enabled for this member")
  if m.expectedWorker.any (· != actor) then
    throw (IO.userError "[known_refusal] requested worker invocation conflicts with configured expectedWorker")
  let fleet := cfg.toWarmFleet
  let tx := (cfg.postgres.connection psql).transaction
  let hasBarrier ← checkBarrierCompat tx cfg.workerActivationBarrier
  let directory ← openDirectory tx cfg
  let role := ExecutorDirectory.Role.realization claimant
  let preObservations ← WarmPool.Postgres.Managed.inspect tx fleet
  let some (_, _, preDemand) := preObservations.find? (fun obs => obs.1 == claimant)
    | throw (IO.userError s!"[known_refusal] missing warm pool observation for claimant {claimant}")
  if preDemand.charged then
    throw (IO.userError "[known_refusal] cannot register worker on a held warm slot")
  if preDemand.admitted.any (· != actor) then
    throw (IO.userError "[known_refusal] cannot replace differently-admitted idle worker instance without draining first")
  if preDemand.admitted != some actor && !cfg.allowReopen then
    throw (IO.userError "[known_refusal] cannot reopen or replace idle gate while allowReopen is disabled")
  let preSnapshot ← directory.read
  let preRevision := preSnapshot.revision role
  let preDirWorker := (preSnapshot.lookup role).map (·.worker)
  unless ← Hydra.Agent.Grpc.RouteCheck.clientInstance (memberEndpoint m) (fleet.route claimant) actor do
    throw (IO.userError "[known_refusal] route did not confirm the expected systemd invocation")
  beforeElection
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | throw (IO.userError "[election_missed] scaler election contested or superseded")
  scaler.checkUsable
  let demand ← scaler.ledger.observe claimant
  if demand.charged then
    throw (IO.userError "[known_refusal] cannot register worker on a held warm slot")
  if demand.admitted.any (· != actor) then
    throw (IO.userError "[known_refusal] cannot replace differently-admitted idle worker instance without draining first")
  let snapshot ← directory.read
  let entry := snapshot.lookup role
  let revision := snapshot.revision role
  if demand.admitted != preDemand.admitted || demand.generation != preDemand.generation ||
      revision != preRevision || entry.map (·.worker) != preDirWorker then
    throw (IO.userError "[known_refusal] member admission or directory state changed between route verification and election")
  let needsReopen := demand.admitted != some actor
  if needsReopen && !cfg.allowReopen then
    throw (IO.userError "[known_refusal] cannot reopen or replace idle gate while allowReopen is disabled")
  if needsReopen then
    unless ← Hydra.Agent.Grpc.RouteCheck.clientInstance (memberEndpoint m) (fleet.route claimant) actor do
      throw (IO.userError "[known_refusal] route did not confirm the expected systemd invocation under election")
  let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
  let needsRefresh := advertiseDirectory && entry.all (·.worker != actor)
  if needsRefresh && !directoryRefreshable revision entry address then
    throw (IO.userError "[known_refusal] executor directory role is draining or bound to a different route")
  let mut attemptedGateWrite := false
  let mut attemptedWrite := false
  try
    if needsReopen then
      attemptedGateWrite := true
      attemptedWrite := true
      scaler.ledger.reopen claimant actor
    if needsRefresh then
      attemptedWrite := true
      let refreshed ← WarmPool.Postgres.Managed.refreshPlain tx fleet claimant revision actor address
      if !attemptedGateWrite then attemptedWrite := false
      unless refreshed do
        throw (IO.userError "managed directory comparison failed")
    for c in cfg.claimants do
      scaler.completed c
  catch err =>
    throw (IO.userError (classifyGateError attemptedWrite err))
  let postDemand ← if needsReopen then scaler.ledger.observe claimant else pure demand
  let postSnapshot ← if needsRefresh then directory.read else pure snapshot
  let postEntry := if needsRefresh then postSnapshot.lookup role else entry
  let postRevision := if needsRefresh then postSnapshot.revision role else revision
  let postDirectoryMatches := directoryMatchesEntry postEntry postDemand.admitted address
  let unadvertised := postDemand.admitted.isSome && !postDirectoryMatches
  let postAct : Option ActivationRow ← if hasBarrier then
    (·[claimant]?) <$> readActivationRows tx #[claimant] else pure none
  let postActivated := !hasBarrier || match postAct, postDemand.admitted with
    | some r, some a => r.activated && r.activatedInstance == some a | _, _ => false
  let outcomeClass := if unadvertised then "unadvertised_open_gate"
    else if hasBarrier && !postActivated then "pending_activation" else "registered"
  scaler.checkUsable
  return Json.mkObj
    ([ ("status", Json.str "registered")
    , ("outcomeClass", Json.str outcomeClass)
    , ("gateOpenedUnadvertised", toJson unadvertised), ("elected", toJson true)
    , ("epoch", toJson scaler.epoch) ] ++ fleetMeta cfg ++
    [ ("claimant", toJson claimant), ("held", toJson postDemand.charged)
    , ("generation", toJson postDemand.generation), ("admitted", optWorkerJson postDemand.admitted)
    , ("reopened", toJson needsReopen), ("directoryUpdated", toJson needsRefresh)
    , ("directoryRevision", toJson postRevision), ("directoryWorker", optWorkerJson (postEntry.map (·.worker)))
    , ("directoryDraining", toJson (postEntry.map (·.draining) |>.getD false))
    , ("directoryMatches", toJson postDirectoryMatches) ])

/-- Explicitly verify and admit one operator-supplied `WorkerInstance` for a
configured group member under the managed scaler election. Fails closed if the
live route does not confirm `actor`, if the slot is held, if `drainRequested` is
set, if another `expectedWorker` is configured, if reopening is disabled when
the gate is closed or mismatched, if a different idle worker is already admitted,
or if the directory role cannot be refreshed when advertisement is requested. -/
public def registerGroupMember (psql : System.FilePath) (cfg : GroupHostConfig)
    (claimant : UInt64) (actor : WorkerInstance) (advertiseDirectory : Bool := true) : IO Json :=
  registerGroupMemberWithHook psql cfg claimant actor advertiseDirectory (pure ())

/-- Atomically activate a barrier-protected group member matching `binding`,
or replay an already-activated exact binding even after `generation` advances. -/
public def activateGroupMember (psql : System.FilePath) (cfg : GroupHostConfig)
    (binding : ActivationBinding) : IO Json := do
  IO.ofExcept cfg.validate
  let some m := cfg.members.find? (·.claimant == binding.claimant)
    | throw (IO.userError "[known_refusal] group host member claimant is not configured")
  activateGroupMemberCore (cfg.postgres.connection psql).transaction cfg.toWarmFleet
    cfg.workerActivationBarrier m.host m.port m.drainRequested m.expectedWorker binding

/-- Recover pre-join, unclaimed, or never-admitted holds for `claimant` under
`WarmPool.Postgres.Managed.Election`. Refuses to fence or retire any
`claimed` launch (H11 safety invariant), performing zero writes if any held
launch is already claimed or races to claimed. Binds evidence, worker state,
gate closure, and retired operations to an immutable incident in
`prejoin_incidents` so retrying an old proof only reconciles that original
incident and never closes a replacement gate or retires later operations.
Optionally inspects `fallback` readiness for follow-up
`replan-quiesced-managed-warm-group`. -/
public def recoverPrejoinHost (psql : System.FilePath) (cfg : GroupHostConfig)
    (claimant : UInt64) (mode : String) (evidence : String)
    (neverAdmitted : Bool) (fallback : Option UInt64 := none) : IO Json := do
  IO.ofExcept cfg.validate
  unless cfg.claimants.contains claimant do
    throw (IO.userError "[known_refusal] target claimant is outside configured claimants")
  if let some fb := fallback then
    unless cfg.claimants.contains fb && fb != claimant do
      throw (IO.userError "[known_refusal] fallback claimant must be a distinct configured claimant")
  unless !evidence.trimAscii.isEmpty && evidence.utf8ByteSize ≤ 4096 do
    throw (IO.userError "[known_refusal] pre-join recovery requires non-empty bounded evidence")
  let tx := (cfg.postgres.connection psql).transaction
  let table := Hydra.Completion.ResourceReservedPostgres.table
  let fleet := cfg.toWarmFleet
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | throw (IO.userError "[election_missed] scaler election contested or superseded")
  scaler.checkUsable
  if neverAdmitted then
    let hasAdmTable ← tx s!"SELECT to_regclass('{table}.warm_worker_admissions') IS NOT NULL" true
    unless hasAdmTable == "t" do
      throw (IO.userError "[known_refusal] cannot apply --never-admitted: warm_worker_admissions history is missing")
  let modeSql := Hydra.Sql.Postgres.sqlUtf8Text mode
  let evSql := Hydra.Sql.Postgres.sqlUtf8Bytes evidence
  let historySql ← IO.ofExcept (Hydra.Sql.Postgres.sqlHex? cfg.history)
  let wireHistorySql ← IO.ofExcept (Hydra.Sql.Postgres.sqlHex? cfg.wireHistory)
  let scopeSql ← IO.ofExcept (Hydra.Sql.Postgres.sqlHex? cfg.scope)
  let neverBool := if neverAdmitted then "true" else "false"
  let allowDrainBool := if cfg.allowDrain then "true" else "false"
  -- Atomically lock, check immutable `prejoin_incidents` for exact replay
  -- BEFORE touching any live worker gate or operation, or for a new incident:
  -- verify ZERO claimed launches (H11), enforce mandatory `warm_worker_admissions`
  -- for `--never-admitted`, retire all pending unclaimed held grants for
  -- `claimant`, record `prejoin_recoveries` and `prejoin_incidents`, optionally
  -- close the observed idle gate, and release holds in ONE transaction.
  let retiredJson ← tx s!"{Hydra.Completion.ResourceReservedPostgres.lock}
    CREATE TABLE IF NOT EXISTS {table}.prejoin_recoveries (
      request_id numeric(20,0) NOT NULL, generation numeric(20,0) NOT NULL,
      operation numeric(20,0) NOT NULL, claimant numeric(20,0) NOT NULL,
      mode text NOT NULL, evidence bytea NOT NULL,
      PRIMARY KEY (request_id, generation, operation));
    CREATE TABLE IF NOT EXISTS {table}.prejoin_incidents (
      incident_id bigserial PRIMARY KEY, claimant numeric(20,0) NOT NULL,
      mode text NOT NULL, evidence bytea NOT NULL, never_admitted boolean NOT NULL,
      observed_worker bytea, closed_idle_gate boolean NOT NULL, retired_json jsonb NOT NULL,
      UNIQUE (claimant, mode, evidence));
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_prejoin_recoveries" "retain_prejoin_recoveries" "prejoin_recoveries" "immutable prejoin recovery record" (ifMissing := true)}
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_prejoin_incidents" "retain_prejoin_incidents" "prejoin_incidents" "immutable prejoin incident record" (ifMissing := true)}
    DO $prejoin_atomic$
    DECLARE
      rec record;
      lstate text;
      w_instance bytea;
      prior_adm boolean := false;
      saved_retired jsonb;
      retired_acc jsonb := '[]'::jsonb;
      reconciled_acc jsonb := '[]'::jsonb;
      found_any boolean := false;
      any_held boolean := false;
      closed_gate boolean := false;
      mode_txt text := {modeSql};
      ev_bytes bytea := {evSql};
    BEGIN
      IF NOT EXISTS (SELECT 1 FROM {table}.warm_fleet f
          JOIN {table}.pool p USING (singleton, lineage, binding)
          WHERE p.singleton
            AND uuid_send(p.lineage) = {historySql}
            AND f.wire_history = {wireHistorySql}
            AND f.scope = {scopeSql}
            AND f.epoch = {scaler.epoch} AND f.elected) THEN
        RAISE EXCEPTION 'missing, changed or superseded warm fleet';
      END IF;
      SELECT w.instance INTO STRICT w_instance FROM {table}.warm_workers w
        WHERE w.claimant = {claimant} FOR UPDATE;
      -- Step A: Check for an existing incident bound to this exact (claimant, evidence).
      IF EXISTS (SELECT 1 FROM {table}.prejoin_incidents
          WHERE claimant = {claimant} AND evidence = ev_bytes
            AND (mode <> mode_txt OR never_admitted <> {neverBool})) THEN
        RAISE EXCEPTION 'conflicting prejoin recovery evidence';
      END IF;
      SELECT retired_json INTO saved_retired FROM {table}.prejoin_incidents
        WHERE claimant = {claimant} AND mode = mode_txt
          AND evidence = ev_bytes AND never_admitted = {neverBool};
      IF FOUND THEN
        SELECT COALESCE(jsonb_agg(jsonb_build_object(
          'request', elem->>'request',
          'generation', elem->>'generation',
          'operation', elem->>'operation',
          'claimant', {claimant}::text,
          'mode', mode_txt)), '[]'::jsonb)
        INTO reconciled_acc
        FROM jsonb_array_elements(saved_retired) AS elem;
        PERFORM set_config('hydra.prejoin_retired',
          jsonb_build_object(
            'retired', '[]'::jsonb,
            'reconciled', reconciled_acc,
            'replayed', true,
            'closedIdleGate', false)::text, true);
        RETURN;
      END IF;
      -- Step A2: Legacy replay guard for prejoin_recoveries rows created before
      -- prejoin_incidents existed. Refuse conflicting modes, or migrate an exact
      -- match into prejoin_incidents and return immediately without closing any
      -- live gate or touching later slot_grants.
      IF EXISTS (SELECT 1 FROM {table}.prejoin_recoveries
          WHERE claimant = {claimant} AND evidence = ev_bytes AND mode <> mode_txt) THEN
        RAISE EXCEPTION 'conflicting prejoin recovery evidence';
      END IF;
      IF EXISTS (SELECT 1 FROM {table}.prejoin_recoveries
          WHERE claimant = {claimant} AND mode = mode_txt AND evidence = ev_bytes) THEN
        SELECT COALESCE(jsonb_agg(jsonb_build_object(
          'request', p.request_id::text,
          'generation', p.generation::text,
          'operation', p.operation::text,
          'claimant', {claimant}::text,
          'mode', mode_txt) ORDER BY p.request_id, p.generation, p.operation), '[]'::jsonb)
        INTO reconciled_acc
        FROM {table}.prejoin_recoveries p
        WHERE p.claimant = {claimant} AND p.mode = mode_txt AND p.evidence = ev_bytes;
        INSERT INTO {table}.prejoin_incidents
          (claimant, mode, evidence, never_admitted, observed_worker, closed_idle_gate, retired_json)
        VALUES ({claimant}, mode_txt, ev_bytes, {neverBool}, NULL, false, reconciled_acc)
          ON CONFLICT (claimant, mode, evidence) DO NOTHING;
        PERFORM set_config('hydra.prejoin_retired',
          jsonb_build_object(
            'retired', '[]'::jsonb,
            'reconciled', reconciled_acc,
            'replayed', true,
            'closedIdleGate', false)::text, true);
        RETURN;
      END IF;
      -- Step B: New incident. Enforce mandatory never-admitted history checks.
      IF {neverBool} THEN
        IF w_instance IS NOT NULL THEN
          RAISE EXCEPTION 'cannot apply --never-admitted: claimant has an admitted worker instance';
        END IF;
        IF to_regclass('{table}.warm_worker_admissions') IS NULL THEN
          RAISE EXCEPTION 'cannot apply --never-admitted: warm_worker_admissions history is missing';
        END IF;
        IF EXISTS (SELECT 1 FROM hydra_executor_directory.roles
            WHERE claimant = {claimant} AND journal = ''::bytea) THEN
          RAISE EXCEPTION 'cannot apply --never-admitted: claimant already has an executor directory history';
        END IF;
        EXECUTE format('SELECT EXISTS (SELECT 1 FROM %I.warm_worker_admissions WHERE claimant = %s)',
          '{table}', {claimant}) INTO prior_adm;
        IF prior_adm THEN
          RAISE EXCEPTION 'cannot apply --never-admitted: claimant was previously admitted';
        END IF;
        IF EXISTS (SELECT 1 FROM {table}.launches l
            JOIN {table}.recoverable_grants g USING (request_id, generation, assignment)
            WHERE g.claimant = {claimant} AND l.state IN ('claimed', 'retired-claimed')) THEN
          RAISE EXCEPTION 'cannot apply --never-admitted: claimant has prior claimed launches';
        END IF;
      END IF;
      FOR rec IN
        SELECT g.request_id, g.generation, g.operation, g.assignment
        FROM {table}.slot_grants s
        JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
        JOIN {table}.recoverable_requests r USING (request_id, generation)
        WHERE s.held AND g.claimant = {claimant} AND r.state = 'pending' AND r.winning_operation = g.operation
        ORDER BY g.request_id, g.generation, g.operation
        FOR UPDATE OF r, s
      LOOP
        found_any := true;
        SELECT state INTO lstate FROM {table}.launches
          WHERE request_id = rec.request_id AND generation = rec.generation AND assignment = rec.assignment;
        IF lstate = 'claimed' OR lstate = 'retired-claimed' THEN
          RAISE EXCEPTION 'refusing pre-join recovery: held launch %:%:% is already % (use replan-lost-managed-warm-group with vanished actor evidence)',
            rec.request_id, rec.generation, rec.assignment, lstate;
        END IF;
        INSERT INTO {table}.launches (request_id, generation, assignment, state)
          VALUES (rec.request_id, rec.generation, rec.assignment, 'retired-unused')
          ON CONFLICT (request_id, generation, assignment) DO NOTHING;
        SELECT state INTO lstate FROM {table}.launches
          WHERE request_id = rec.request_id AND generation = rec.generation AND assignment = rec.assignment;
        IF lstate = 'claimed' OR lstate = 'retired-claimed' THEN
          RAISE EXCEPTION 'claimed launch encountered during pre-join recovery';
        END IF;
        IF lstate IS DISTINCT FROM 'retired-unused' THEN
          RAISE EXCEPTION 'unexpected launch state during pre-join recovery: %', lstate;
        END IF;
        INSERT INTO {table}.prejoin_recoveries (request_id, generation, operation, claimant, mode, evidence)
          VALUES (rec.request_id, rec.generation, rec.operation, {claimant}, mode_txt, ev_bytes)
          ON CONFLICT (request_id, generation, operation) DO NOTHING;
        IF NOT EXISTS (SELECT 1 FROM {table}.prejoin_recoveries
            WHERE request_id = rec.request_id AND generation = rec.generation AND operation = rec.operation
              AND claimant = {claimant} AND mode = mode_txt AND evidence = ev_bytes) THEN
          RAISE EXCEPTION 'conflicting prejoin recovery evidence';
        END IF;
        UPDATE {table}.slot_grants SET held = false
          WHERE request_id = rec.request_id AND generation = rec.generation AND operation = rec.operation AND held;
        IF NOT FOUND THEN
          RAISE EXCEPTION 'failed to release pre-join hold';
        END IF;
        retired_acc := retired_acc || jsonb_build_array(jsonb_build_object(
          'request', rec.request_id::text,
          'generation', rec.generation::text,
          'operation', rec.operation::text,
          'assignment', rec.assignment::text,
          'state', 'retired-unused'));
      END LOOP;
      SELECT EXISTS (SELECT 1 FROM {table}.slot_grants s
        JOIN {table}.recoverable_grants g USING (request_id, generation, operation)
        WHERE s.held AND g.claimant = {claimant}) INTO any_held;
      IF NOT found_any AND any_held THEN
        RAISE EXCEPTION 'claimant slot is charged without matching pending held launches; refusing blind release';
      END IF;
      IF NOT found_any AND ({neverBool} OR w_instance IS NULL) AND (
          EXISTS (SELECT 1 FROM {table}.prejoin_incidents WHERE claimant = {claimant}) OR
          EXISTS (SELECT 1 FROM {table}.prejoin_recoveries WHERE claimant = {claimant})) THEN
        RAISE EXCEPTION 'conflicting prejoin recovery evidence';
      END IF;
      IF NOT {neverBool} AND {allowDrainBool} AND w_instance IS NOT NULL AND NOT any_held THEN
        UPDATE {table}.warm_workers SET instance = NULL
          WHERE claimant = {claimant} AND instance IS NOT DISTINCT FROM w_instance;
        closed_gate := FOUND;
      END IF;
      INSERT INTO {table}.prejoin_incidents
        (claimant, mode, evidence, never_admitted, observed_worker, closed_idle_gate, retired_json)
      VALUES ({claimant}, mode_txt, ev_bytes, {neverBool}, w_instance, closed_gate, retired_acc);
      PERFORM set_config('hydra.prejoin_retired',
        jsonb_build_object(
          'retired', retired_acc,
          'reconciled', '[]'::jsonb,
          'replayed', false,
          'closedIdleGate', closed_gate)::text, true);
    END $prejoin_atomic$;
    SELECT current_setting('hydra.prejoin_retired')" false
  let retiredObj ← IO.ofExcept (Json.parse retiredJson)
  let retired ← IO.ofExcept (retiredObj.getObjValAs? (Array Json) "retired")
  let reconciled ← IO.ofExcept (retiredObj.getObjValAs? (Array Json) "reconciled")
  let replayed ← IO.ofExcept (retiredObj.getObjValAs? Bool "replayed")
  let closedIdle ← IO.ofExcept (retiredObj.getObjValAs? Bool "closedIdleGate")
  let postDemand ← scaler.ledger.observe claimant
  let fbDemandOpt ← match fallback with
    | none => pure none
    | some fb => some <$> scaler.ledger.observe fb
  for c in cfg.claimants do
    scaler.completed c
  scaler.checkUsable
  -- Probe optional fallback AFTER releasing/advancing the election pulse so a
  -- slow or unreachable fallback never expires an election epoch after commit.
  let fallbackInfo ← match fallback, fbDemandOpt with
    | some fb, some fbDemand => do
      let fbReachable ← match cfg.members.find? (·.claimant == fb) with
        | some fm => Hydra.Agent.Grpc.RouteCheck.client (memberEndpoint fm) (fleet.route fb)
        | none => pure false
      let fbReady := fbDemand.admitted.isSome && fbReachable
      pure [
        ("fallbackClaimant", toJson fb),
        ("fallbackAdmitted", optWorkerJson fbDemand.admitted),
        ("fallbackReachable", toJson fbReachable),
        ("fallbackReady", toJson fbReady),
        ("replanAction", Json.str (if retired.isEmpty && reconciled.isEmpty then "none" else "replan-quiesced-managed-warm-group"))
      ]
    | _, _ => pure []
  return Json.mkObj ([
    ("status", Json.str "recovered-prejoin"), ("outcomeClass", Json.str "recovered_prejoin"),
    ("elected", toJson true), ("epoch", toJson scaler.epoch) ] ++ fleetMeta cfg ++ [
    ("claimant", toJson claimant), ("mode", Json.str mode), ("evidence", Json.str evidence),
    ("closedIdleGate", toJson closedIdle), ("heldAfter", toJson postDemand.charged),
    ("replayed", toJson replayed), ("reconciled", Json.arr reconciled), ("retired", Json.arr retired)
  ] ++ fallbackInfo)

end Hydra.Controller.SchedulerPostgresHost.Group
