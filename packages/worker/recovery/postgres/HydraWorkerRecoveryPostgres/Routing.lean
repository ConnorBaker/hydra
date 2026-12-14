module

public import HydraWorkerRecoveryPostgres.Evidence
import HydraCompletion.PromotionRoute.SQLite

/-! Configured route providers select a fenced data writer before every
application transaction. The serialized target lets a detached executor
resolve the same logical authority after its supervisor restarts it. -/

namespace Hydra.Agent.RecoveryPostgres.Routing

open Lean (FromJson ToJson)
open Hydra.Completion
open Hydra.Completion.Promotion (Route)
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.Agent.Recovery (ManagedPermission)

/-- A route backend that a fresh process can consult independently. -/
public inductive Provider where
  /-- A retained local route ledger. -/
  | sqlite (executable database : System.FilePath)
  /-- A route database physically independent of the identified data cluster. -/
  | postgres (service : Service) (identity : PromotionRoute.Postgres.Identity) (dataSystemId : Nat)
  deriving FromJson, ToJson

/-- Check the serialized reference without selecting a data writer. -/
public def Provider.validate : Provider → IO Unit
  | .sqlite executable database =>
    unless executable.isAbsolute && database.isAbsolute do
      throw (IO.userError "routing requires absolute SQLite client and database paths")
  | .postgres service identity dataSystemId => do
    service.validate
    unless identity.valid && 0 < dataSystemId && dataSystemId < UInt64.size && identity.systemId != dataSystemId do
      throw (IO.userError "route authority requires an identified PostgreSQL cluster independent of the data writer")

/-- Open an exact route authority for provisioning or promotion. SQL checks
identity at each authoritative operation on the external backend. -/
public def Provider.openStore (provider : Provider) : IO PromotionRoute.Store := do
  provider.validate
  match provider with
  | .sqlite executable database => PromotionRoute.SQLite.openStore executable database
  | .postgres service identity _ => PromotionRoute.Postgres.openNamed service.transaction identity

private def Provider.observe (provider : Provider) (scope : String) : IO PromotionRoute.View := do
  match provider with
  | .sqlite executable database => PromotionRoute.SQLite.observe executable database scope
  | .postgres service identity _ => PromotionRoute.Postgres.observeNamed service.transaction identity scope

/-- One deployment binding from a route's writer identity to libpq. -/
public structure Writer where
  /-- Writer identity retained by the route authority. -/
  writer : String
  /-- Connection configuration for this exact data writer. -/
  service : Service
  deriving FromJson, ToJson

/-- A durable routing scope and the services it can select. -/
public structure Target where
  /-- Source of current routing and exact pending state. -/
  provider : Provider
  /-- Authority scope retained by the route register and checked at the writer. -/
  scope : String
  /-- The provider-issued writer identities and their libpq service bindings. -/
  writers : Array Writer
  deriving FromJson, ToJson

/-- Validate the scope, writer bindings, and provider descriptor before use. -/
public def Target.validate (target : Target) : IO Unit := do
  target.provider.validate
  let identities := (target.writers.map (·.writer)).toList
  unless !target.scope.isEmpty && !identities.isEmpty && identities.all (!·.isEmpty) && decide identities.Nodup do
    throw (IO.userError "PostgreSQL routing requires a scope and one distinct service per writer")
  for writer in target.writers do
    writer.service.validate

private def Target.clientFor (target : Target) (route : Route) : IO IO.Process.SpawnArgs := do
  let some writer := target.writers.find? (·.writer == route.writer)
    | throw (IO.userError "PostgreSQL authority route has no matching service")
  writer.service.client

private def Target.guardData (target : Target) (execute : Postgres.Transaction) : Postgres.Transaction :=
  match target.provider with
  | .sqlite .. => execute
  | .postgres _ _ dataSystemId => fun statement readOnly =>
    execute (PromotionRoute.Postgres.systemIdentityStatement dataSystemId ++ "\n" ++ statement) readOnly

private def Target.locate (target : Target) : IO (Option (Route × IO.Process.SpawnArgs)) := do
  target.validate
  let .active route _ ← target.provider.observe target.scope | return none
  return some (route, ← target.clientFor route)

private def Target.launchAuthority (target : Target)
    (locate : IO (Option (Route × IO.Process.SpawnArgs))) : LaunchAuthority :=
  match target.provider with
  | .sqlite .. => .routed target.scope locate
  | .postgres _ identity dataSystemId => .externalRoute target.scope identity dataSystemId locate

/-- Resolve the same authority for every application SQL transaction. A
pending or missing route supplies no data connection, and every admitted
external transaction also checks the configured data cluster identity. -/
public def Target.transaction (target : Target) : Postgres.Transaction :=
  target.guardData (Postgres.routedTransaction target.scope target.locate)

/-- Bind a managed completion pool and its launch journal to the durable
scope and provider identity. -/
public def openPool (target : Target) (pool : String) (slots : UInt64) :
    IO (ReservedStore × Recovery.Journal UInt64 UInt64 String) :=
  RecoveryPostgres.openWith (target.launchAuthority target.locate) pool slots

/-- Route every store, journal and activation transaction through the same
managed evidence authority. -/
public def openEvidencePool (target : Target) (pool : String) (slots : UInt64) :
    IO Postgres.Evidence.ManagedPool :=
  Postgres.Evidence.openManagedPool (target.launchAuthority target.locate) pool slots

/-- Verify or inspect the original evidence history without provisioning. -/
public def detachedEvidence (target : Target) (pool : String) (slots : UInt64)
    (origin : Option (String × String)) : IO Postgres.Evidence.Detached :=
  detachedEvidenceWith (target.launchAuthority target.locate) pool slots origin

/-- Confirm an exact launch claim through the resolved route and bound pool. -/
public def readClaim (target : Target) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO (Option ManagedPermission) :=
  RecoveryPostgres.readClaimWith (target.launchAuthority target.locate) pool slots key dispatch

/-- The detached read's distinction between an unpublished route and a
published writer's application transaction result. -/
public inductive LaunchObservation where
  /-- The route authority has retained a promotion and withheld the writer. -/
  | pending
  /-- A selected writer's exact launchability observation or uncertain error. -/
  | published (claim : Except IO.Error (Option ManagedPermission))

-- Observe the route exactly once. Pin that writer and epoch for the
-- application read, even if publication changes while connecting.
private def observeWriter (target : Target)
    (read : LaunchAuthority → IO (Option ManagedPermission)) : IO LaunchObservation := do
  target.validate
  match ← target.provider.observe target.scope with
  | .pending .. => return .pending
  | .unknown => throw (IO.userError "PostgreSQL launch route is unknown")
  | .active route _ =>
    let client ← target.clientFor route
    let authority := target.launchAuthority (pure (some (route, client)))
    return .published (← (read authority).toBaseIO)

/-- Observe launch eligibility on the current route. While the promotion
is pending, the detached executor can wait without selecting a data writer. -/
public def observeLaunch (target : Target) (pool : String) (slots : UInt64) (key : Key)
    (dispatch : Dispatch UInt64 UInt64 String) : IO LaunchObservation :=
  observeWriter target fun authority =>
    RecoveryPostgres.readLaunchableWith authority pool slots key dispatch

/-- A published writer must confirm both the original managed evidence
history and current eligibility in one gated transaction. -/
public def observeEvidenceLaunch (target : Target) (pool : String) (slots : UInt64)
    (origin : Option (String × String)) (key : Key) (dispatch : Dispatch UInt64 UInt64 String) :
    IO LaunchObservation :=
  observeWriter target fun authority => do
    let reader ← detachedEvidenceWith authority pool slots origin
    reader.readLaunchable key dispatch

end Hydra.Agent.RecoveryPostgres.Routing
