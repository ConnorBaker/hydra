module

public import HydraNixExecution.ActivityCache
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.LaunchScope.Footprint
public import HydraNixExecution.LaunchScope.Preparation
public import HydraStore.DerivationReplica
public import HydraStore.Retention
public import HydraWorker.ExecutionAuthority.Core
public import HydraWorkerRecoverySQLite.ReservationScope
public import HydraWorkerRpc.Grpc
public import HydraWorkerRpc.Grpc.Activities
public import HydraWorkerRpc.Grpc.Footprint
public import HydraWorkerRpc.Grpc.Footprint.Group
public import HydraWorkerRpc.Grpc.RouteCheck
public import HydraWorkerServer.Grpc
public import HydraWorkerServer.NamedObservationSQLite
public import Std.Data.HashMap

/-! Worker server runtime helpers: Nix profile/launch-scope validation,
local retention opening, activity/footprint/route-check gRPC registration,
observation recording, and dedicated-task H2 serving. -/

@[expose] public section

namespace Hydra.Agent.WorkerServer.Runtime

open Hydra Hydra.Completion Hydra.Agent.ExecutionAuthority
open Hydra.Agent.LaunchScope.Preparation

structure ProfileSpec where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  derivationPath : String
  outputName : String
  outputPath : Option String := none

structure ScopeSpec where
  key : String
  originStore : String
  targetStore : String
  storeDir : Option String := none
  systems : Array String
  derivationCache : Option String := none

def openLocalRetention (nix nixStore directory : System.FilePath) (dest : String) :
    IO Store.Retention.Registry :=
  Prod.fst <$> Store.Retention.openLocal nix ⟨nixStore, "local"⟩ directory dest "/nix/store"

def supportedStore (store : String) : Bool :=
  !store.trimAscii.isEmpty && !store.startsWith "-" &&
    !store.startsWith "ssh://" && !store.startsWith "ssh-ng://"

def selections (profiles : Array ProfileSpec) (nixStore : System.FilePath) :
    IO (Std.HashMap String NixSelection) := do
  let mut result : Std.HashMap String NixSelection := {}
  for profile in profiles do
    unless Agent.Grpc.validProfile profile.key && !result.contains profile.key do
      throw (IO.userError s!"invalid or duplicate worker profile {repr profile.key}")
    unless supportedStore profile.originStore && supportedStore profile.targetStore do
      throw (IO.userError "worker profiles require non-SSH Nix store selectors")
    let directory := System.FilePath.mk (profile.storeDir.getD "/nix/store")
    let some basename := (System.FilePath.mk profile.derivationPath).fileName
      | throw (IO.userError "worker profile requires an absolute derivation path")
    unless directory.isAbsolute && (directory / basename).toString == profile.derivationPath &&
        basename.endsWith ".drv" && !profile.derivationPath.contains '^' &&
        !profile.derivationPath.contains '#' do
      throw (IO.userError "worker profile derivation must be in the configured store directory")
    unless !profile.outputName.isEmpty && !profile.outputName.contains ',' &&
        !profile.outputName.contains '^' && !profile.outputName.contains '#' && profile.outputName != "*" do
      throw (IO.userError "worker profile must select one named output")
    let job : Evaluator.Iets.Job := ⟨profile.derivationPath, #[(profile.outputName, profile.outputPath)]⟩
    result := result.insert profile.key
      ⟨⟨nixStore, profile.originStore⟩, ⟨nixStore, profile.targetStore⟩,
        directory, job, profile.outputName⟩
  return result

def binaryCache (nixStore : System.FilePath) (field selector : String) :
    IO Store.Nix.Client := do
  unless binaryCacheSelector selector do
    throw (IO.userError s!"expected a binary cache URL without store options in {field}")
  return ⟨nixStore, selector⟩

-- A remote named worker verifies its own receiving store before asking for
-- permission. A second transfer after claiming would defeat that check.
def launchCache (policy : ScopeSpec) (nixStore : System.FilePath)
    (isRemote managed : Bool) : IO LaunchCache := do
  let some url := policy.derivationCache | return .none
  let cache ← binaryCache nixStore "derivationCache" url
  if managed then return .managed cache
  unless isRemote do
    throw (IO.userError "derivationCache requires managed Nix execution or namedAuthority")
  unless directStores policy.originStore policy.targetStore do
    throw (IO.userError "direct derivationCache requires one local or daemon store")
  return .direct cache

def launchScopes (configured : Array ScopeSpec) (nixStore : System.FilePath)
    (profiles : Std.HashMap String NixSelection) (isRemote managed : Bool) :
    IO (Std.HashMap String ProvisionedScope) := do
  let mut scopes : Std.HashMap String ProvisionedScope := {}
  for policy in configured do
    unless Agent.Grpc.validProfile policy.key && !profiles.contains policy.key &&
        !scopes.contains policy.key do
      throw (IO.userError s!"invalid or duplicate worker launch scope {repr policy.key}")
    let directory := System.FilePath.mk (policy.storeDir.getD "/nix/store")
    unless supportedStore policy.originStore && supportedStore policy.targetStore && directory.isAbsolute &&
        !policy.systems.isEmpty && policy.systems.all (fun system => !system.trimAscii.isEmpty) do
      throw (IO.userError s!"invalid route or eligible systems for worker launch scope {repr policy.key}")
    let cache ← launchCache policy nixStore isRemote managed
    scopes := scopes.insert policy.key ⟨⟨policy.key, ⟨nixStore, policy.originStore⟩,
      ⟨nixStore, policy.targetStore⟩, directory, policy.systems⟩, cache⟩
  return scopes

def reconcileManaged
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision) : IO Unit := do
  let mut after := none
  while !(← IO.checkCanceled) do
    try
      let (next, outcomes) ← worker.reconcileManagedPage after 32
      after := next
      for (handle, result) in outcomes do
        if let .error error := result then
          IO.eprintln s!"managed reconciliation for {handle.key.request}/{handle.key.generation}: {error}"
    catch error =>
      IO.eprintln s!"managed reconciliation: {error}"
    IO.sleep 1500

-- Use the exact journal and lineage opened for direct named launches.
-- Named scope preparation precedes this read. The writer checks that
-- scope and the claimed grant again in its own transaction.
def observationRecorder (sqlite database : System.FilePath)
    (lineage? : Option LedgerLineage) (claimant : Option UInt64) :
    IO (NixRecorder UInt64 UInt64 String) := do
  let some lineage := lineage? | throw (IO.userError "missing named launch history")
  let some principal := claimant | throw (IO.userError "missing named worker claimant")
  let (_, some scope) ← Agent.ReservationScope.observePinnedSQLite sqlite database .named lineage
    | throw (IO.userError "missing named worker scope")
  -- A busy optional table can be prepared again by the first writer.
  discard (Agent.NamedObservationSQLite.prepare sqlite database lineage scope).toBaseIO
  return fun handle bundle rows => do
    unless handle.dispatch.claimant == principal do return
    let some evidence := Agent.NativeResult.evidenceOf bundle | return
    Agent.NamedObservationSQLite.write sqlite database lineage scope handle evidence
      (rows.map Agent.ActivityCache.protocolRows)

-- H2 resumes a connection on the shared task pool after receiving data.
-- Bind can hold the entries mutex while a nested authority call needs that
-- pool. Run the blocking handler on a dedicated task so a second Bind waiting
-- on the mutex cannot starve the first. Join before reading the next frame.
def workerHandler (server : _root_.Grpc.Server) : H2.StreamHandler :=
  fun stream headers data ended sent => do
    let handle := server.handlerFor none false stream headers data ended sent
    unless ended do return ← handle
    let task ← IO.asTask (prio := .dedicated) handle
    EIO.ofExcept (← IO.wait task)

def serveWorker (host : String) (port : UInt16) (managed : Bool)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (server : _root_.Grpc.Server) : IO Unit := do
  let listen := H2.Server.listen { host, port } (workerHandler server)
  if managed then
    let reconciliation ← IO.asTask (reconcileManaged worker) (prio := .dedicated)
    try
      listen
    finally
      IO.cancel reconciliation
      discard (IO.wait reconciliation)
  else
    listen

/-- Only accept exact named work on a provisioned route. There is no RPC
for an arbitrary path list or a store selector chosen by a caller. -/
def withFootprint (server : _root_.Grpc.Server) (identity : String) (claimant : UInt64)
    (nix : System.FilePath) (scopes : Std.HashMap String ProvisionedScope) :
    IO _root_.Grpc.Server := do
  unless Agent.Grpc.Footprint.validScope identity && !scopes.isEmpty do
    throw (IO.userError "footprintScope requires a valid identity and dynamic launch scopes")
  let mut destination := none
  for (_, route) in scopes do
    let s := route.launch
    unless route.supportsFootprint && destination.all (· == s.target.store) do
      throw (IO.userError
        "footprintScope requires one target and local routes or a single daemon store with derivationCache")
    destination := some s.target.store
  let server := Agent.Grpc.Footprint.register server claimant identity (footprint nix scopes)
  return Agent.Grpc.Footprint.Group.register server claimant identity (footprintGroup nix scopes)

def withActivities (server : _root_.Grpc.Server) (cache : Option Agent.ActivityCache.Cache)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (accepts : String → Bool) (authority : Option Agent.Grpc.RouteAuthority) : _root_.Grpc.Server :=
  match cache, authority with
  | some active, some route =>
    Agent.Grpc.Activities.register server worker.ledgerIdentity route accepts active.lookup
  | _, _ => server

def finishServer (server : _root_.Grpc.Server) (enableRouteCheck : Option Bool)
    (cache : Option Agent.ActivityCache.Cache)
    (worker : Worker UInt64 UInt64 String Store.Realization.Bundle)
    (accepts : String → Bool) (authority : Option Agent.Grpc.RouteAuthority) : _root_.Grpc.Server :=
  let checked := match enableRouteCheck, authority with
    | some true, some route => Agent.Grpc.RouteCheck.register server worker.ledgerIdentity route
    | _, _ => server
  withActivities checked cache worker accepts authority

end Hydra.Agent.WorkerServer.Runtime
