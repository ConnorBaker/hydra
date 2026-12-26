module

public import HydraFoundation.Cli
public import HydraFoundationIo.ServiceCli
public import HydraNixExecution.NamedAuthority
public import HydraWorkerServer.Runtime.Server

/-! Configuration codecs, route/endpoint validation, named-authority bootstrap,
and gRPC listener helpers for `hydra-worker`. -/

@[expose] public section

namespace Hydra.Agent.WorkerServer.Runtime

open Lean Hydra
open Hydra.Agent.LaunchScope.Preparation
open Hydra.Agent.ExecutionAuthority Hydra.Completion

instance : FromJson ProfileSpec where
  fromJson? value := Hydra.Config.decodeObj value fun f =>
    (fun key originStore targetStore storeDir derivationPath outputName outputPath =>
      { key, originStore, targetStore, storeDir, derivationPath, outputName, outputPath }) <$>
      Hydra.Config.field f "key" <*> Hydra.Config.field f "originStore" <*>
      Hydra.Config.field f "targetStore" <*> Hydra.Config.optField f "storeDir" <*>
      Hydra.Config.field f "derivationPath" <*> Hydra.Config.field f "outputName" <*>
      Hydra.Config.optField f "outputPath"

instance : FromJson ScopeSpec where
  fromJson? value := Hydra.Config.decodeObj value fun f =>
    (fun key originStore targetStore storeDir systems derivationCache =>
      { key, originStore, targetStore, storeDir, systems, derivationCache }) <$>
      Hydra.Config.field f "key" <*> Hydra.Config.field f "originStore" <*>
      Hydra.Config.field f "targetStore" <*> Hydra.Config.optField f "storeDir" <*>
      Hydra.Config.field f "systems" <*> Hydra.Config.optField f "derivationCache"

structure WorkerConfig where
  nix : Option String := none
  nixStore : Option String := none
  profiles : Option (Array ProfileSpec) := none
  launchScopes : Option (Array ScopeSpec) := none
  footprintScope : Option String := none
  enableRouteCheck : Option Bool := none
  recordActivities : Option Bool := none
  retainObservations : Option Bool := none
  activityCacheEntries : Option Nat := none

def listenAddress (bind : String) : IO (String × UInt16) := do
  if bind.startsWith "[" then throw (IO.userError "expected IPv4 HOST:PORT")
  let some ep := Cli.ParseableType.parse? (τ := Hydra.ServiceCli.EndpointAddr) bind
    | throw (IO.userError "expected IPv4 HOST:PORT")
  let some _ := Std.Net.IPv4Addr.ofString ep.host | throw (IO.userError "expected an IPv4 bind address")
  return (ep.host, ep.port.val)

def endpointFields (fields : Hydra.Config.JsonObj) (defaultTimeout : Option Nat := none)
    (maxTimeout : Option Nat := none) (msg : String) :
    Hydra.Config.Validate String Transport.Grpc.Endpoint :=
  let timeout := match defaultTimeout with
    | some d => Hydra.Config.fieldD (α := Nat) fields "timeoutMs" d
    | none => Hydra.Config.field (α := Nat) fields "timeoutMs"
  ((fun h p t => (h, p, t)) <$>
      Hydra.Config.field (α := String) fields "host" <*>
      Hydra.Config.field (α := Nat) fields "port" <*> timeout).andThen fun (host, port, timeoutMs) =>
    Hydra.Config.Validate.ensure
      (!host.isEmpty && !host.toList.any (fun c => c.toNat ≤ 32 || c.toNat == 127) &&
        0 < port && port < UInt16.size && 0 < timeoutMs && maxTimeout.all (timeoutMs ≤ ·))
      msg ⟨host, port.toUInt16, timeoutMs⟩

def namedRouteFields (fields : Hydra.Config.JsonObj) (claimant : UInt64) :
    Hydra.Config.Validate String Agent.NamedAuthority.Route :=
  ((fun history scope => (history, scope)) <$>
      Hydra.Config.field fields "history" <*> Hydra.Config.field fields "scope").andThen fun (history, scope) =>
    Hydra.Config.Validate.ensure
      (Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope)
      "expected 64 lowercase hexadecimal digits each for history and scope"
      ⟨history, scope, claimant⟩

def parseCheckRoute (file : String) :
    IO (Transport.Grpc.Endpoint × String × Agent.NamedAuthority.Route) :=
  Hydra.Cli.readJsonWith file fun json =>
    Hydra.Config.decodeStrictObj json
      #["host", "port", "timeoutMs", "history", "scope", "claimant"] fun fields =>
        let ep := endpointFields fields none (some 60000)
          "expected a worker host, port in 1 through 65535 and timeoutMs in 1 through 60000"
        let claimantRoute :=
          (Hydra.Config.field (α := String) fields "claimant").andThen fun claimant =>
            match claimant.toNat? with
            | none => .fail "expected a decimal claimant"
            | some id =>
              (Hydra.Config.Validate.guard (toString id.toUInt64 == claimant)
                "expected a canonical UInt64 claimant") *>
              ((claimant, ·) <$> namedRouteFields fields id.toUInt64)
        (fun e (c, r) => (e, c, r)) <$> ep <*> claimantRoute

structure RemoteConfig where
  route : Agent.NamedAuthority.Route
  endpoint : Transport.Grpc.Endpoint
  trustDirectSuccess : Bool
  source : Agent.NamedAuthority.ClaimSource

def claimSource (warm : Bool) (presented : Option String) :
    Except String Agent.NamedAuthority.ClaimSource :=
  match warm, presented with
  | false, none => .ok .direct
  | false, some _ => .error "HYDRA_WORKER_INSTANCE requires namedAuthority.warmPool"
  | true, none => .error "namedAuthority.warmPool requires HYDRA_WORKER_INSTANCE"
  | true, some text => .bound <$> Agent.WorkerInstance.parse text

def remoteConfig (json : Json) (presented : Option String) : Except String RemoteConfig :=
  Hydra.Config.decodeStrictObj json #["namedAuthority", "managedNix", "nix", "nixStore",
    "profiles", "launchScopes", "footprintScope", "enableRouteCheck", "recordActivities",
    "activityCacheEntries", "retainObservations"] fun top =>
      Hydra.Config.fieldWith top "namedAuthority" fun raw =>
        (Hydra.Config.onlyFieldsJson raw #["host", "port", "timeoutMs", "history",
          "scope", "claimant", "trustDirectSuccess", "warmPool"]).andThen fun fields =>
            let route := (Hydra.Config.field (α := UInt64) fields "claimant").andThen (namedRouteFields fields)
            let ep := endpointFields fields (some 10000) none
              "expected a named authority host, port in 1 through 65535 and positive timeoutMs"
            let source := (Hydra.Config.fieldD fields "warmPool" false).andThen fun warm =>
              Hydra.Config.Validate.ofExcept (claimSource warm presented)
            (fun r e trust src => ⟨r, e, trust, src⟩) <$>
              route <*> ep <*> Hydra.Config.fieldD fields "trustDirectSuccess" false <*> source

structure RetentionRequest where
  history : String
  scope : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  assignment : String
  deriving FromJson, ToJson

def prepareSelectionAndServer (base : _root_.Grpc.Server) (config : WorkerConfig) (managedNix? : Bool)
    (nix nixStore : System.FilePath) (named durable isRemote : Bool) (claimant : Option UInt64) :
    IO (Std.HashMap String NixSelection × Std.HashMap String ProvisionedScope ×
        (String → IO NixSelection) × (String → Bool) × _root_.Grpc.Server × Option Agent.ActivityCache.Cache) := do
  let profiles ← selections (config.profiles.getD #[]) nixStore
  let scopes ← launchScopes (config.launchScopes.getD #[]) nixStore profiles isRemote managedNix?
  unless scopes.isEmpty || durable do throw (IO.userError "dynamic Nix launch scopes require a durable worker ledger")
  if managedNix? then
    unless durable do throw (IO.userError "managed Nix execution requires a durable worker ledger")
    for (_, selection) in profiles do
      unless selection.origin.store == "local" && selection.target.store == "local" &&
          selection.storeDir == ("/nix/store" : System.FilePath) do
        throw (IO.userError "managed Nix profiles require a prepared local store")
    for (_, provisioned) in scopes do
      let scope := provisioned.launch
      unless scope.origin.store == "local" && scope.target.store == "local" &&
          scope.storeDir == ("/nix/store" : System.FilePath) do
        throw (IO.userError "managed Nix launch scopes require a prepared local store")
  let work : String → Except String String := fun descriptor =>
    if named then (·.1) <$> Agent.LaunchDescriptor.NamedCapacity.interpret descriptor else pure descriptor
  let selection := Agent.LaunchScope.Preparation.selectWork profiles scopes work
  let resolve := fun descriptor => do
    let some selected := selection descriptor | throw (IO.userError "worker profile or expected selection did not match")
    return selected
  let base ← match config.footprintScope with
    | none => pure base
    | some identity => do
      let some principal := claimant | throw (IO.userError "footprintScope requires a named claimant")
      unless named do throw (IO.userError "footprintScope requires a named authority")
      withFootprint base identity principal nix scopes
  let accepts := fun descriptor => (selection descriptor).isSome
  let cache ← if config.recordActivities == some true then do
      unless named && !managedNix? do throw (IO.userError "recordActivities requires a direct named worker")
      let limit := config.activityCacheEntries.getD 32
      if limit == 0 then throw (IO.userError "expected a positive activityCacheEntries")
      some <$> Agent.ActivityCache.openCache limit (fun e => Agent.Grpc.Activities.fits e.handle e.evidence e.rows)
    else do
      if config.activityCacheEntries.isSome then throw (IO.userError "activityCacheEntries requires recordActivities")
      pure none
  return (profiles, scopes, resolve, accepts, base, cache)

end Hydra.Agent.WorkerServer.Runtime
