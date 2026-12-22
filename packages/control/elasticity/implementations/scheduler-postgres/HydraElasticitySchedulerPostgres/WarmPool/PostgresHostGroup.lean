module

public import HydraCompletionApi.ResourceReservation.Json
public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticity.WarmPool
public import HydraElasticity.WarmPool.BlockingReason
public import HydraElasticity.WarmPool.Storage
public import HydraElasticityPostgres.Managed
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraSqlPostgres.Service
public import HydraTransport.Grpc
public import HydraWorkerRpc.Grpc.RouteCheck
public import Lean.Data.Json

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
    Hydra.Config.rejectUnknownFields obj
      #["claimant", "host", "port", "timeoutMs", "drainRequested", "expectedWorker"] *>
    (HostMember.mk <$>
      Hydra.Config.field obj "claimant" <*>
      Hydra.Config.field obj "host" <*>
      Hydra.Config.field obj "port" <*>
      Hydra.Config.optField obj "timeoutMs" <*>
      Hydra.Config.fieldD obj "drainRequested" false <*>
      Hydra.Config.optFieldWith obj "expectedWorker" decodeExpectedWorker)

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
  fromJson? json := Hydra.Config.decodeStrictObj json
    #["postgres", "history", "wireHistory", "scope", "pool", "resourceLimits",
      "claimants", "members", "quietMs", "allowDrain", "allowReopen"]
    fun obj =>
      GroupHostConfig.mk <$>
        Hydra.Config.field obj "postgres" <*>
        Hydra.Config.field obj "history" <*>
        Hydra.Config.field obj "wireHistory" <*>
        Hydra.Config.field obj "scope" <*>
        Hydra.Config.field obj "pool" <*>
        Hydra.Config.field obj "resourceLimits" <*>
        Hydra.Config.field obj "claimants" <*>
        (match obj.get? "members" with
          | some raw => decodeIndexedMembers raw
          | none => .fail "missing required field 'members'") <*>
        Hydra.Config.fieldD obj "quietMs" 1000 <*>
        Hydra.Config.fieldD obj "allowDrain" true <*>
        Hydra.Config.fieldD obj "allowReopen" true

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
  match entry with
  | none => revision == 0
  | some e => !e.draining && e.route == address

private def optWorkerJson : Option WorkerInstance → Json
  | some w => Json.str w.text
  | none => Json.null

private def memberEndpoint (m : HostMember) : Hydra.Transport.Grpc.Endpoint :=
  ⟨m.host, m.port.toUInt16, m.timeoutMs.getD 5000⟩

private def probeMember
    (endpoint : Hydra.Transport.Grpc.Endpoint)
    (route : Hydra.Agent.NamedAuthority.Route)
    (expectedWorker : Option WorkerInstance)
    (admitted : Option WorkerInstance)
    (directoryWorker : Option WorkerInstance) : IO (Option WorkerInstance × Bool) := do
  if let some expected := expectedWorker then
    if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route expected then
      return (some expected, true)
    let routeReachable ← Hydra.Agent.Grpc.RouteCheck.client endpoint route
    return (none, routeReachable)
  if let some a := admitted then
    if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route a then
      return (some a, true)
  if let some w := directoryWorker then
    if some w != admitted then
      if ← Hydra.Agent.Grpc.RouteCheck.clientInstance endpoint route w then
        return (some w, true)
  let routeReachable ← Hydra.Agent.Grpc.RouteCheck.client endpoint route
  return (none, routeReachable)

private def memberFields (allowReopen allowDrain : Bool) (m : HostMember) (demand : WarmPool.Demand)
    (live : Option WorkerInstance) (routeReachable : Bool)
    (revision : Nat) (entry : Option (ExecutorDirectory.Entry ExecutorDirectory.Address))
    (address : ExecutorDirectory.Address) (directoryMatches : Bool) (action : MemberAction) :
    List (String × Json) :=
  let reasons := WarmPool.diagnoseHostMember allowReopen allowDrain m.drainRequested
    demand.admitted demand.charged demand.generation live routeReachable
    entry.isSome (entry.map (·.draining) |>.getD false)
    (entry.map (·.route == address) |>.getD false) (entry.map (·.worker))
    m.expectedWorker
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
  , ("directoryDraining", toJson (entry.map (·.draining) |>.getD false))
  , ("directoryMatches", toJson directoryMatches)
  , ("readyForLaunch", toJson reasons.isEmpty)
  , ("blockingReasons", toJson reasons)
  , ("action", toJson action.label)
  ]

/-- Read-only inspection of the managed warm fleet, directory snapshot, and
worker `RouteCheck` probes without writing PostgreSQL or advancing the epoch. -/
public def inspectGroup (psql : System.FilePath) (cfg : GroupHostConfig) : IO Json := do
  IO.ofExcept cfg.validate
  let tx := (cfg.postgres.connection psql).transaction
  let fleet := cfg.toWarmFleet
  let observations ← WarmPool.Postgres.Managed.inspect tx fleet
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let sortedMembers := cfg.members.qsort (fun a b => a.claimant < b.claimant)
  let mut prepared : Array (HostMember × WarmPool.Demand × ExecutorDirectory.Role ×
      ExecutorDirectory.Address × Option (ExecutorDirectory.Entry ExecutorDirectory.Address) × Nat) := #[]
  for m in sortedMembers do
    let some (_, _, demand) := observations.find? (fun obs => obs.1 == m.claimant)
      | throw (IO.userError s!"missing warm pool observation for claimant {m.claimant}")
    let role := ExecutorDirectory.Role.realization m.claimant
    let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
    let entry := snapshot.lookup role
    let revision := snapshot.revision role
    prepared := prepared.push (m, demand, role, address, entry, revision)
  let probeTasks ← prepared.mapM fun (m, demand, _, _, entry, _) =>
    IO.asTask (prio := .dedicated) <|
      probeMember (memberEndpoint m) (fleet.route m.claimant)
        m.expectedWorker demand.admitted (entry.map (·.worker))
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error _)))
  let mut memberReports : Array Json := #[]
  for ((m, demand, _, address, entry, revision), probeResult) in prepared.zip probeResults do
    let (live, routeReachable) ← IO.ofExcept probeResult
    let directoryMatches := directoryMatchesEntry entry demand.admitted address
    let action := decideMemberAction cfg.allowReopen cfg.allowDrain m.drainRequested
      demand.admitted demand.charged live directoryMatches
    memberReports := memberReports.push (Json.mkObj
      (memberFields cfg.allowReopen cfg.allowDrain m demand live routeReachable revision entry address directoryMatches action))
  let observedEpoch := observations[0]? |>.map (·.2.1)
  return Json.mkObj
    [ ("status", Json.str "ok")
    , ("mode", Json.str "inspect")
    , ("pool", Json.str cfg.pool)
    , ("history", Json.str cfg.history)
    , ("wireHistory", Json.str cfg.wireHistory)
    , ("scope", Json.str cfg.scope)
    , ("epoch", match observedEpoch with | some e => toJson e | none => Json.null)
    , ("members", Json.arr memberReports)
    ]

/-- Reconcile every configured host member in claimant order using an already
acquired `WarmPool.Scaler` handle. -/
public def reconcileGroupWith (tx : Hydra.Sql.Postgres.Transaction) (cfg : GroupHostConfig)
    (scaler : WarmPool.Scaler) : IO Json := do
  IO.ofExcept cfg.validate
  scaler.checkUsable
  let fleet := cfg.toWarmFleet
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let sortedMembers := cfg.members.qsort (fun a b => a.claimant < b.claimant)
  let mut prepared : Array (HostMember × WarmPool.Demand × ExecutorDirectory.Role ×
      ExecutorDirectory.Address × Option (ExecutorDirectory.Entry ExecutorDirectory.Address) × Nat) := #[]
  for m in sortedMembers do
    let role := ExecutorDirectory.Role.realization m.claimant
    let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
    let demand ← scaler.ledger.observe m.claimant
    let entry := snapshot.lookup role
    let revision := snapshot.revision role
    prepared := prepared.push (m, demand, role, address, entry, revision)
  let probeTasks ← prepared.mapM fun (m, demand, _, _, entry, _) =>
    IO.asTask (prio := .dedicated) <|
      probeMember (memberEndpoint m) (fleet.route m.claimant)
        m.expectedWorker demand.admitted (entry.map (·.worker))
  let probeResults ← probeTasks.mapM (fun t => (IO.wait t : IO (Except IO.Error _)))
  let mut memberReports : Array Json := #[]
  let mut failures : Array String := #[]
  let mut scalerDisabled := false
  for ((m, demand, role, address, entry, revision), probeResult) in prepared.zip probeResults do
    if scalerDisabled then
      let msg := "skipped after scaler became unusable"
      failures := failures.push s!"claimant {m.claimant}: {msg}"
      memberReports := memberReports.push (Json.mkObj
        [ ("claimant", toJson m.claimant)
        , ("host", toJson m.host)
        , ("port", toJson m.port)
        , ("status", Json.str "error")
        , ("error", Json.str msg)
        ])
      continue
    try
      let (live, routeReachable) ← IO.ofExcept probeResult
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
          unless ← WarmPool.Postgres.Managed.refreshPlain tx fleet m.claimant revision actor address do
            throw (IO.userError "managed directory comparison failed")
          mutatedDir := true
          extra := [("directoryUpdated", toJson true)]
        else
          extra := [("directoryUpdated", toJson false)]
      | .reopen =>
        let some actor := live
          | throw (IO.userError "cannot reopen without a confirmed live worker instance")
        scaler.ledger.reopen m.claimant actor
        mutatedGate := true
        if directoryRefreshable revision entry address && entry.all (·.worker != actor) then
          unless ← WarmPool.Postgres.Managed.refreshPlain tx fleet m.claimant revision actor address do
            throw (IO.userError "managed directory comparison failed")
          mutatedDir := true
          extra := [("reopened", toJson true), ("directoryUpdated", toJson true)]
        else
          extra := [("reopened", toJson true), ("directoryUpdated", toJson false)]
      | .closeIdle =>
        let closed ←
          if !demand.charged && cfg.allowDrain && m.drainRequested then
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
      memberReports := memberReports.push (Json.mkObj
        (memberFields cfg.allowReopen cfg.allowDrain m postDemand live routeReachable
          postRevision postEntry address postDirectoryMatches action ++ extra))
    catch err =>
      failures := failures.push s!"claimant {m.claimant}: {err}"
      memberReports := memberReports.push (Json.mkObj
        [ ("claimant", toJson m.claimant)
        , ("host", toJson m.host)
        , ("port", toJson m.port)
        , ("status", Json.str "error")
        , ("error", Json.str (toString err))
        ])
      try
        scaler.checkUsable
      catch _ =>
        scalerDisabled := true
  scaler.checkUsable
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n" failures.toList))
  return Json.mkObj
    [ ("status", Json.str "reconciled")
    , ("elected", toJson true)
    , ("epoch", toJson scaler.epoch)
    , ("pool", Json.str cfg.pool)
    , ("history", Json.str cfg.history)
    , ("wireHistory", Json.str cfg.wireHistory)
    , ("scope", Json.str cfg.scope)
    , ("members", Json.arr memberReports)
    ]

/-- Run one elected group reconciliation round. Returns an explicit non-elected
JSON status without mutating any slot if election fails or is superseded. -/
public def runGroupElection (psql : System.FilePath) (cfg : GroupHostConfig) : IO Json := do
  IO.ofExcept cfg.validate
  let tx := (cfg.postgres.connection psql).transaction
  let fleet := cfg.toWarmFleet
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | return Json.mkObj
        [ ("status", Json.str "not_elected")
        , ("elected", toJson false)
        , ("reason", Json.str "contested_or_superseded")
        , ("pool", Json.str cfg.pool)
        , ("history", Json.str cfg.history)
        ]
  reconcileGroupWith tx cfg scaler

/-- Explicitly verify and admit one operator-supplied `WorkerInstance` for a
configured group member under the managed scaler election. Fails closed if the
live route does not confirm `actor`, if the slot is held, if `drainRequested` is
set, if another `expectedWorker` is configured, if reopening is disabled when
the gate is closed or mismatched, or if the directory role cannot be refreshed
when advertisement is requested. -/
public def registerGroupMember (psql : System.FilePath) (cfg : GroupHostConfig)
    (claimant : UInt64) (actor : WorkerInstance) (advertiseDirectory : Bool := true) : IO Json := do
  IO.ofExcept cfg.validate
  let some m := cfg.members.find? (·.claimant == claimant)
    | throw (IO.userError "group host member claimant is not configured")
  if m.drainRequested then
    throw (IO.userError "cannot register worker while drainRequested is enabled for this member")
  if m.expectedWorker.any (· != actor) then
    throw (IO.userError "requested worker invocation conflicts with configured expectedWorker")
  let fleet := cfg.toWarmFleet
  unless ← Hydra.Agent.Grpc.RouteCheck.clientInstance (memberEndpoint m) (fleet.route claimant) actor do
    throw (IO.userError "route did not confirm the expected systemd invocation")
  let tx := (cfg.postgres.connection psql).transaction
  let some scaler ← WarmPool.Postgres.Managed.Election.acquire tx fleet cfg.quietMs
    | throw (IO.userError "scaler election contested or superseded")
  scaler.checkUsable
  let demand ← scaler.ledger.observe claimant
  if demand.charged then
    throw (IO.userError "cannot register worker on a held warm slot")
  let needsReopen := demand.admitted != some actor
  if needsReopen && !cfg.allowReopen then
    throw (IO.userError "cannot reopen or replace idle gate while allowReopen is disabled")
  let id : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩
  let directory ← ExecutorDirectory.Postgres.openWith tx id
  let snapshot ← directory.read
  let role := ExecutorDirectory.Role.realization claimant
  let address : ExecutorDirectory.Address := ⟨m.host, m.port⟩
  let entry := snapshot.lookup role
  let revision := snapshot.revision role
  let needsRefresh := advertiseDirectory && entry.all (·.worker != actor)
  if needsRefresh && !directoryRefreshable revision entry address then
    throw (IO.userError "executor directory role is draining or bound to a different route")
  if needsReopen then
    scaler.ledger.reopen claimant actor
  if needsRefresh then
    unless ← WarmPool.Postgres.Managed.refreshPlain tx fleet claimant revision actor address do
      throw (IO.userError "managed directory comparison failed")
  let postDemand ← if needsReopen then scaler.ledger.observe claimant else pure demand
  let postSnapshot ← if needsRefresh then directory.read else pure snapshot
  let postEntry := postSnapshot.lookup role
  let postRevision := postSnapshot.revision role
  let postDirectoryMatches := directoryMatchesEntry postEntry postDemand.admitted address
  scaler.checkUsable
  return Json.mkObj
    [ ("status", Json.str "registered")
    , ("elected", toJson true)
    , ("epoch", toJson scaler.epoch)
    , ("pool", Json.str cfg.pool)
    , ("history", Json.str cfg.history)
    , ("claimant", toJson claimant)
    , ("held", toJson postDemand.charged)
    , ("generation", toJson postDemand.generation)
    , ("admitted", optWorkerJson postDemand.admitted)
    , ("reopened", toJson needsReopen)
    , ("directoryUpdated", toJson needsRefresh)
    , ("directoryRevision", toJson postRevision)
    , ("directoryWorker", optWorkerJson (postEntry.map (·.worker)))
    , ("directoryDraining", toJson (postEntry.map (·.draining) |>.getD false))
    , ("directoryMatches", toJson postDirectoryMatches)
    ]

end Hydra.Controller.SchedulerPostgresHost.Group
