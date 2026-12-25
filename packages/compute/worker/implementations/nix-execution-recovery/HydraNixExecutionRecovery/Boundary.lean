module

import HydraFoundationIo.Time

public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraWorkerRecoveryPostgres.Service
public import HydraNixExecutionRecovery.SQLiteRoute
import HydraWorkerRecoveryPostgres.Evidence
import HydraWorkerRecoverySQLite.Recovery
import HydraCompletionSQLite.History
import HydraWorker.LaunchDescriptor.NamedCapacity

/-! Attach the shared detached Nix boundary to the selected recovery provider. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion
open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary

/-- The exact journal the detached executor uses to confirm a managed claim. -/
public inductive LaunchLedger where
  | sqlite (executable database : System.FilePath)
  | sqliteEvidence (executable database : System.FilePath)
  | sqliteNamed (executable database : System.FilePath)
  | remoteNamed (history scope : String) (claimant : UInt64) (host : String) (port timeoutMs : Nat)
  | postgres (service : RecoveryPostgres.Service) (pool : String) (slots : UInt64)
  | postgresEvidence (service : RecoveryPostgres.Service) (pool : String) (slots : UInt64)
  | postgresEvidenceRouted (target : RecoveryPostgres.Routing.Target) (pool : String) (slots : UInt64)
  | postgresRouted (target : RecoveryPostgres.SQLiteRoute.Target) (pool : String) (slots : UInt64)
  | postgresRoutedAuthority (target : RecoveryPostgres.Routing.Target) (pool : String) (slots : UInt64)
  deriving FromJson, ToJson

private def LaunchLedger.validate : LaunchLedger → IO Unit
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    unless executable.isAbsolute && database.isAbsolute do
      throw (IO.userError "managed SQLite requires absolute executable and database paths")
  | .remoteNamed history scope _ host port timeoutMs =>
    validateNamedRoute history scope host port timeoutMs
  | .postgres service _ _ | .postgresEvidence service _ _ => service.validate
  | .postgresRouted target _ _ => target.validate
  | .postgresRoutedAuthority target _ _ | .postgresEvidenceRouted target _ _ => target.validate

private def LaunchLedger.domain : LaunchLedger → Option String
  | .sqlite .. => some "hydra_reserved"
  | .sqliteEvidence .. | .postgresEvidence .. | .postgresEvidenceRouted .. => some "hydra_reserved_evidenced"
  | .sqliteNamed .. | .remoteNamed .. => some "hydra_resource_reserved"
  | _ => none

private def LaunchLedger.checkOrigin (ledger : LaunchLedger) (origin : Option (String × String)) :
    IO Unit := do
  unless ledger.domain == origin.map Prod.fst do
    throw (IO.userError "managed Nix execution requires the configured launch ledger domain")

private def LaunchLedger.pin (ledger : LaunchLedger) (boundary : Boundary)
    (lineage : Option LedgerLineage) : IO Unit := do
  let origin := lineage.map fun l => (l.domain, l.identity)
  ledger.checkOrigin origin
  match ledger with
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    let some expected := lineage | throw (IO.userError "missing SQLite ledger binding")
    discard <| SQLiteHistory.queryPinned expected executable database "SELECT 1;"
  | .remoteNamed history .. =>
    let some expected := lineage | throw (IO.userError "missing remote launch authority")
    verifyNamedHistory history expected
  | .postgresEvidence service pool slots =>
    (← RecoveryPostgres.detachedEvidence service pool slots origin).verify
  | .postgresEvidenceRouted target pool slots =>
    (← RecoveryPostgres.Routing.detachedEvidence target pool slots origin).verify
  | _ => pure ()
  boundary.pinLedger lineage

/-- Read the recorded launch identity for diagnostics. This alone does
not establish eligibility. SQLite and PostgreSQL evidence reads require
the original worker lineage in the claim transaction.
They cannot provision or rebind the launch journal. -/
public def LaunchLedger.readClaim (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String) := none) : IO (Option Recovery.ManagedPermission) := do
  ledger.checkOrigin origin
  match ledger with
  | .remoteNamed .. => throw (IO.userError "detached launch requires remote authority reader")
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    let some (domain, identity) := origin | throw (IO.userError "missing SQLite ledger binding")
    Recovery.readManagedSQLiteAt domain identity executable database grant.key grant.dispatch
  | .postgresEvidence service pool slots =>
    (← RecoveryPostgres.detachedEvidence service pool slots origin).readClaim grant.key grant.dispatch
  | .postgresEvidenceRouted target pool slots =>
    (← RecoveryPostgres.Routing.detachedEvidence target pool slots origin).readClaim grant.key grant.dispatch
  | .postgres service pool slots =>
    RecoveryPostgres.readClaim service pool slots grant.key grant.dispatch
  | .postgresRouted target pool slots =>
    RecoveryPostgres.SQLiteRoute.readClaim target pool slots grant.key grant.dispatch
  | .postgresRoutedAuthority target pool slots =>
    RecoveryPostgres.Routing.readClaim target pool slots grant.key grant.dispatch

private def LaunchLedger.routedObservation? (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String)) : Option (IO RecoveryPostgres.Routing.LaunchObservation) :=
  match ledger with
  | .postgresRouted target pool slots =>
    some (RecoveryPostgres.Routing.observeLaunch target.routing pool slots grant.key grant.dispatch)
  | .postgresRoutedAuthority target pool slots =>
    some (RecoveryPostgres.Routing.observeLaunch target pool slots grant.key grant.dispatch)
  | .postgresEvidenceRouted target pool slots =>
    some (RecoveryPostgres.Routing.observeEvidenceLaunch target pool slots origin grant.key grant.dispatch)
  | _ => none

private def LaunchLedger.workDescriptor (ledger : LaunchLedger) (descriptor : String) : Except String String :=
  match ledger with
  | .sqliteNamed .. | .remoteNamed .. => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  | _ => pure descriptor

public abbrev Configuration := ExecutionConfig LaunchLedger

private def LaunchLedger.observeClaim (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String)) : IO ClaimObservation := do
  ledger.checkOrigin origin
  if let .postgresEvidence service pool slots := ledger then
    let reader ← RecoveryPostgres.detachedEvidence service pool slots origin
    return .observed (← reader.readLaunchable grant.key grant.dispatch)
  let some observe := ledger.routedObservation? grant origin
    | return .observed (← ledger.readClaim grant origin)
  let deadline := (← IO.monoMsNow) + 60000
  let lastError ← IO.mkRef (none : Option IO.Error)
  let result : Except IO.Error ClaimObservation ← (do
    try
      return .ok <| ← Hydra.Time.pollUntil deadline 250 (fun _ => do
        match ← observe with
        | .pending =>
          lastError.set none
          return none
        | .published (.ok claim) => return some (.observed claim)
        | .published (.error error) =>
          lastError.set (some error)
          return none)
        (IO.userError "routeStillPending")
        (canceled := IO.userError "managed Nix claim observation canceled")
    catch err =>
      if err.toString == "routeStillPending" then
        if let some cause ← lastError.get then return .error cause
        return .ok .routeStillPending
      return .error err)
  IO.ofExcept result

private def LaunchLedger.observeWithReader (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String)) (remote : RemoteReader) (rooted : Bool) :
    IO ClaimObservation := do
  match ledger with
    | .remoteNamed history scope claimant host port timeoutMs =>
      observeNamed remote history scope claimant host port timeoutMs grant origin rooted
    | ledger => ledger.observeClaim grant origin

private def LaunchLedger.executorOptions : LaunchLedger → Array String
  | .postgresRouted .. | .postgresRoutedAuthority .. | .postgresEvidenceRouted .. =>
    #[s!"--property=RestartForceExitStatus={retryRouteExitStatus}", "--property=RestartSec=1s"]
  | _ => #[]

private def ledgerOperations (remote : RemoteReader) : LedgerOperations LaunchLedger :=
  ⟨LaunchLedger.validate, LaunchLedger.pin, LaunchLedger.workDescriptor,
    fun ledger grant origin rooted => ledger.observeWithReader grant origin remote rooted,
    LaunchLedger.executorOptions⟩

/-- Execute an existing detached handoff with the selected provider. -/
public def executeWithReader (request : String) (remote : RemoteReader) : IO ExecutionDisposition :=
  executeWith request (ledgerOperations remote)

/-- Enter an original instance-bound handoff through its protected authority.
Observe the exact occurrence, then compete for the same local decision
as retirement. Neither the read nor a preceding admission reply consumes
that decision on behalf of the detached process. -/
public def executeAdmitted (request : String) (endpoint : AdmissionEndpoint) : IO ExecutionDisposition := do
  let json ← IO.ofExcept (Json.parse request)
  let admitted : AdmittedHandoff LaunchLedger ← IO.ofExcept (fromJson? json)
  unless toJson admitted == json do throw (IO.userError "invalid instance-bound execution handoff")
  let worker ← IO.ofExcept (WorkerInstance.parse admitted.workerInstance)
  let rooted := admitted.execution
  let .remoteNamed .. := rooted.handoff.configuration.launches
    | throw (IO.userError "instance-bound execution requires its remote admission route")
  executeWithReader (toJson rooted).compress (admittedRead worker rooted.handoff.identity endpoint)

/-- Detached execution without any network launch reader. -/
public def execute (request : String) : IO ExecutionDisposition :=
  executeWithReader request fun _ _ _ _ _ _ _ =>
    throw (IO.userError "missing managed launch authority client")

private def openExecutionFor (config : Configuration) (resolve : String → IO NixSelection)
    (protectOutput : Bool) (admitted : Option WorkerInstance) :
    IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) :=
  openExecutionWith (ledgerOperations fun _ _ _ _ _ _ _ =>
    throw (IO.userError "missing managed launch authority client")) config resolve protectOutput admitted

/-- Open the ordinary detached execution adapter. Observe the checked
terminal transcript independently of whether the launch reply was received. -/
public def openExecution (config : Configuration) (resolve : String → IO NixSelection)
    (protectOutput : Bool := false) : IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) :=
  openExecutionFor config resolve protectOutput none

/-- Open the execution adapter for one supervisor lifetime on the same
protected remote route as its admitted managed journal. Call execute
only after that journal acknowledges the fresh claim. -/
public def openAdmittedExecution (config : Configuration) (resolve : String → IO NixSelection)
    (worker : WorkerInstance) : IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) := do
  let .remoteNamed .. := config.launches
    | throw (IO.userError "instance-bound execution requires its remote admission route")
  openExecutionFor config resolve true (some worker)

end Hydra.Agent.NixExecutionBoundary
