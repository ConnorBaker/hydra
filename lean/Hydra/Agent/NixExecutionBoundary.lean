module

public import Hydra.Agent.ExecutionAuthority
public import Hydra.Agent.ExecutionBoundary
public import Hydra.Agent.NixExecutionBoundary.OutputRoot
public import Hydra.Agent.RecoveryPostgres
public import Hydra.Agent.RecoveryPostgres.SQLiteRoute
import Hydra.Agent.Recovery
import Hydra.Completion.SQLiteHistory
import Hydra.Agent.LaunchDescriptor
import Hydra.Agent.LaunchDescriptor.NamedCapacity
import Hydra.Agent.NixExecutionBoundary.Result

/-!
A Linux execution boundary for a prepared local Nix store. The worker hands an
exact consumed claim to an independent systemd service. That service owns
the boundary decision and waits for the separate build service's whole cgroup.
The deployment trusts the local system manager, the configured executable paths,
the protected authority directory, and the isolation of the Nix builders.
-/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion
open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Protocol.WorkerControl.ColdResult (Request)

/-- The exact journal the detached executor uses to confirm a managed claim. -/
public inductive LaunchLedger where
  | sqlite (executable database : System.FilePath)
  | sqliteEvidence (executable database : System.FilePath)
  | sqliteNamed (executable database : System.FilePath)
  | postgres (service : RecoveryPostgres.Service) (pool : String) (slots : UInt64)
  | postgresRouted (target : RecoveryPostgres.SQLiteRoute.Target) (pool : String) (slots : UInt64)
  | postgresRoutedAuthority (target : RecoveryPostgres.Routing.Target) (pool : String) (slots : UInt64)
  deriving FromJson, ToJson

private def LaunchLedger.validate : LaunchLedger → IO Unit
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    unless executable.isAbsolute && database.isAbsolute do
      throw (IO.userError "managed SQLite requires absolute executable and database paths")
  | .postgres service _ _ => service.validate
  | .postgresRouted target _ _ => target.validate
  | .postgresRoutedAuthority target _ _ => target.validate

private def LaunchLedger.domain : LaunchLedger → Option String
  | .sqlite .. => some "hydra_reserved"
  | .sqliteEvidence .. => some "hydra_reserved_evidenced"
  | .sqliteNamed .. => some "hydra_resource_reserved"
  | _ => none

private def LaunchLedger.checkOrigin (ledger : LaunchLedger) (origin : Option (String × String)) :
    IO Unit := do
  unless ledger.domain == origin.map Prod.fst do
    throw (IO.userError "managed Nix execution requires the configured launch ledger domain")

private def LaunchLedger.pin (ledger : LaunchLedger) (boundary : Boundary)
    (lineage : Option LedgerLineage) : IO Unit := do
  ledger.checkOrigin (lineage.map fun l => (l.domain, l.identity))
  match ledger with
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    let some expected := lineage | throw (IO.userError "missing SQLite ledger binding")
    discard <| SQLiteHistory.queryPinned expected executable database "SELECT 1;"
  | _ => pure ()
  boundary.pinLedger lineage

/-- Check the held launch identity at the detached executor's authority.
SQLite reads require the original worker lineage in the claim transaction.
They cannot provision or rebind the launch journal. -/
public def LaunchLedger.readClaim (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String) := none) : IO (Option Recovery.ManagedPermission) := do
  ledger.checkOrigin origin
  match ledger with
  | .sqlite executable database | .sqliteEvidence executable database | .sqliteNamed executable database =>
    let some (domain, identity) := origin | throw (IO.userError "missing SQLite ledger binding")
    Recovery.readManagedSQLiteAt domain identity executable database grant.key grant.dispatch
  | .postgres service pool slots =>
    RecoveryPostgres.readClaim service pool slots grant.key grant.dispatch
  | .postgresRouted target pool slots =>
    RecoveryPostgres.SQLiteRoute.readClaim target pool slots grant.key grant.dispatch
  | .postgresRoutedAuthority target pool slots =>
    RecoveryPostgres.Routing.readClaim target pool slots grant.key grant.dispatch

private def LaunchLedger.routed? : LaunchLedger → Option (RecoveryPostgres.Routing.Target × String × UInt64)
  | .postgresRouted target pool slots => some (target.routing, pool, slots)
  | .postgresRoutedAuthority target pool slots => some (target, pool, slots)
  | _ => none

private def LaunchLedger.workDescriptor (ledger : LaunchLedger) (descriptor : String) : Except String String :=
  match ledger with
  | .sqliteNamed .. => (·.1) <$> LaunchDescriptor.NamedCapacity.interpret descriptor
  | _ => pure descriptor

private inductive ClaimObservation where
  | observed (claim : Option Recovery.ManagedPermission)
  | routeStillPending

private def LaunchLedger.observeClaim (ledger : LaunchLedger) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String)) : IO ClaimObservation := do
  ledger.checkOrigin origin
  let some (target, pool, slots) := ledger.routed? | return .observed (← ledger.readClaim grant origin)
  let deadline := (← IO.monoMsNow) + 60000
  repeat
    if ← IO.checkCanceled then throw (IO.userError "managed Nix claim observation canceled")
    let observed ← RecoveryPostgres.Routing.observeLaunch target pool slots grant.key grant.dispatch
    if ← IO.checkCanceled then throw (IO.userError "managed Nix claim observation canceled")
    let expired := (← IO.monoMsNow) ≥ deadline
    match observed with
    | .pending => if expired then return .routeStillPending
    | .published (.ok claim) => return .observed claim
    | .published (.error error) => if expired then throw error
    IO.sleep 250
  return .observed none

/-- Only a retained pending PostgreSQL route may request a new supervisor
invocation. The executor has yet to enter the exact local admission gate. -/
public inductive ExecutionDisposition where
  /-- The executor finished and checked the build report. -/
  | completed (report : String)
  /-- The launch observation budget expired while the route was still pending. -/
  | retryPendingRoute

/-- Process status requesting a restart of the same owned detached unit. -/
public def retryRouteExitStatus : UInt32 := 75

/-- Local execution authority endpoints. All paths are supplied by the operator
or the Nix package, and must be absolute. -/
public structure Configuration where
  directory : System.FilePath
  nix : System.FilePath
  systemdRun : System.FilePath
  worker : System.FilePath
  launches : LaunchLedger
  deriving FromJson, ToJson

private structure Work where
  originStore : String
  targetStore : String
  storeDir : System.FilePath
  derivationPath : String
  output : String
  expectedPath : Option String
  deriving DecidableEq, FromJson, ToJson

private def Work.ofSelection (selection : NixSelection) : Work :=
  ⟨selection.origin.store, selection.target.store, selection.storeDir, selection.job.drvPath,
    selection.output, (selection.job.outputs.find? (·.1 == selection.output)).bind Prod.snd⟩

private def Work.selection (work : Work) (nixStore : System.FilePath) : NixSelection :=
  ⟨⟨nixStore, work.originStore⟩, ⟨nixStore, work.targetStore⟩, work.storeDir,
    ⟨work.derivationPath, #[(work.output, work.expectedPath)]⟩, work.output⟩

private structure Transcript where
  work : Work
  derivation : String
  report : String
  deriving FromJson, ToJson

private def Transcript.encode (transcript : Transcript) (protectedOutput : Bool) : String :=
  let json := toJson transcript
  if protectedOutput then (json.setObjVal! "protectedOutput" (toJson true)).compress
  else json.compress

private structure JoinedFailure where
  version : Nat
  work : Work
  exitCode : Nat
  deriving FromJson, ToJson

private inductive RetainedCommand where
  | succeeded (transcript : Transcript)
  | joinedFailure (failure : JoinedFailure)

private def decodeRetained (encoded : String) (protectedOutput : Bool) : Option RetainedCommand := do
  let json ← (Json.parse encoded).toOption
  if let .ok (transcript : Transcript) := fromJson? json then
    if transcript.encode protectedOutput == encoded then return .succeeded transcript
  let failure : JoinedFailure ← (fromJson? json).toOption
  if (toJson failure).compress == encoded && failure.version == 1 &&
      failure.exitCode != 0 && failure.exitCode < UInt32.size then
    return .joinedFailure failure
  none

private structure Handoff where
  configuration : Configuration
  scope : String
  origin : Option (String × String)
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  assignment : Authorized.Assignment
  descriptor : String
  work : Work
  deriving FromJson, ToJson

-- A legacy executor must reject a request for protected execution before admission.
private structure ProtectedHandoff where
  handoff : Handoff
  nixStore : System.FilePath
  deriving FromJson, ToJson

private def Handoff.handle (handoff : Handoff) : Handle UInt64 UInt64 String :=
  ⟨⟨handoff.request, handoff.generation⟩,
    ⟨handoff.operation, handoff.claimant, handoff.assignment, handoff.descriptor⟩⟩

private def Configuration.validate (config : Configuration) : IO Unit := do
  unless [config.directory, config.nix, config.systemdRun, config.worker].all System.FilePath.isAbsolute do
    throw (IO.userError "managed Nix execution requires absolute authority and executable paths")
  config.launches.validate

/-- Only builds whose closure was made available in the local store can use
this authority. Delegated realization requires a boundary at its own executor. -/
public def supports (selection : NixSelection) : Bool :=
  selection.origin.store == "local" && selection.target.store == "local" &&
    selection.storeDir == ("/nix/store" : System.FilePath)

private def managerUnitName (identity : Recovery.ExecutionIdentity) (role : String) : String :=
  let scope := identity.boundary.replace "[" "" |>.replace "]" "" |>.replace "," "-"
  s!"hydra-{role}-{scope}-{identity.occurrence}.service"

/-- The transient build unit for a managed execution occurrence. Its manager
reports the separate cgroup and invocation observed by telemetry collectors. -/
public def buildUnitName (identity : Recovery.ExecutionIdentity) : String :=
  managerUnitName identity "build"

private def Handoff.unitName (handoff : Handoff) (role : String) : String :=
  let binding : Binding := ⟨handoff.handle.key, handoff.handle.dispatch⟩
  managerUnitName ⟨handoff.scope, binding.occurrence⟩ role

private def Handoff.runService (handoff : Handoff) (role : String) (options : Array String)
    (program : System.FilePath) (arguments : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := handoff.configuration.systemdRun.toString
    args := #["--quiet", "--wait", "--pipe", "--collect", "--property=Type=exec",
      s!"--unit={handoff.unitName role}"] ++ options ++ #["--", program.toString] ++ arguments
    env := #[("PGPASSWORD", none)]
  }
  unless result.exitCode == 0 do
    throw (IO.userError s!"managed Nix {role} did not complete (exit {result.exitCode})\n{result.stderr}")
  return result.stdout

/-- The transient command always resets the experimental feature set. The
configured Nix client must first accept the derivation in the local store. -/
public inductive BuildMode where
  | standard
  | floating
  deriving DecidableEq

/-- A missing reported path is insufficient. Only a checked declaration for
the selected output can request content-addressed realization. -/
public def BuildMode.ofDeclaration : Evaluator.DerivationJson.Output → BuildMode
  | .floating .. => .floating
  | _ => .standard

/-- The extra feature requires a floating output under the requested name
in the selected entry of the observed derivation document. -/
public theorem BuildMode.floating_requires_declaration
    {storeDir : System.FilePath} {job : Evaluator.Iets.Job} {name : String}
    {request : Evaluator.DerivationEvidence.Request storeDir job name}
    {document : Evaluator.DerivationJson.Document}
    (observed : Evaluator.DerivationEvidence.Observation request document)
    (mode : ofDeclaration observed.declaration = .floating) :
    document.find? request.basename = some observed.derivation ∧
      ∃ algorithm method, (name, .floating algorithm method) ∈ observed.derivation.outputs := by
  refine ⟨observed.documents, ?_⟩
  have declared := observed.declares
  cases h : observed.declaration with
  | floating algorithm method => exact ⟨algorithm, method, h ▸ declared⟩
  | _ => simp [h, ofDeclaration] at mode

private def buildOptions (mode : BuildMode) : Array String := #[
  "--store", "local",
  "--option", "experimental-features",
  if mode == .floating then "nix-command ca-derivations" else "nix-command",
  "--option", "plugin-files", "",
  "--option", "builders", "",
  "--option", "substitute", "false",
  "--option", "substituters", "",
  "--option", "sandbox", "true",
  "--option", "sandbox-fallback", "false",
  "--option", "sandbox-paths", "",
  "--option", "extra-sandbox-paths", "",
  "--option", "allowed-impure-host-deps", "",
  "--option", "pre-build-hook", "",
  "--option", "post-build-hook", "",
  "--option", "diff-hook", "",
  "--option", "use-cgroups", "false",
  "--option", "build-users-group", "nixbld"
]

private structure CommandExit where
  unit : String
  exitCode : Nat
  report : String
  deriving FromJson, ToJson

/-- Main process of the trusted transient build service. The Nix subprocess's
output stays behind a pipe, so only this helper can report its observed exit. -/
public def runBuildCommand (nix : System.FilePath) (unit installable : String)
    (mode : BuildMode := .standard) (outLink : Option System.FilePath := none) : IO String := do
  unless nix.isAbsolute do throw (IO.userError "managed Nix requires an absolute executable path")
  let link ← match outLink with
    | none => pure #["--no-link"]
    | some base => do
      unless base.isAbsolute do throw (IO.userError "managed Nix requires an absolute output root")
      pure #["--out-link", base.toString]
  let result ← IO.Process.output {
    cmd := nix.toString
    args := buildOptions mode ++ #["build"] ++ link ++ #["--json", "--", installable]
  }
  let observed : CommandExit := ⟨unit, result.exitCode.toNat, result.stdout⟩
  return (toJson observed).compress

private def Handoff.joinBuild (handoff : Handoff) (installable : String)
    (mode : BuildMode) (outLink : Option System.FilePath) : IO CommandExit := do
  let unit := handoff.unitName "build"
  let helper := match mode, outLink with
    | .standard, none => "--run-managed-nix-build"
    | .floating, none => "--run-managed-nix-ca-build"
    | .standard, some _ => "--run-managed-nix-rooted-build"
    | .floating, some _ => "--run-managed-nix-rooted-ca-build"
  let args := #[helper, handoff.configuration.nix.toString, unit, installable] ++
    (outLink.map (fun base => #[base.toString])).getD #[]
  let reply ← handoff.runService "build"
    #["--property=ExitType=cgroup", "--property=KillMode=control-group",
      "--property=ProtectControlGroups=yes", "--property=PrivateNetwork=yes",
      "--property=NoNewPrivileges=yes",
      "--property=InaccessiblePaths=-/nix/var/nix/daemon-socket -/run/dbus/system_bus_socket",
      "--property=UnsetEnvironment=PGPASSWORD NIX_CONFIG NIX_REMOTE NIX_STORE_DIR NIX_STATE_DIR NIX_USER_CONF_FILES NIX_CONF_DIR"]
    handoff.configuration.worker args
  let observed : CommandExit ← IO.ofExcept ((Json.parse reply).bind fromJson?)
  unless observed.unit == unit && observed.exitCode < UInt32.size do
    throw (IO.userError "invalid managed Nix command report")
  return observed

/-- Entry point for the trusted detached executor. It verifies the exact
durable claim before entering the separate local gate. The retry disposition
is available only before admission. Ambiguous executor or manager failure
after admission retains the hold. -/
public def execute (request : String) : IO ExecutionDisposition := do
  let json ← IO.ofExcept (Json.parse request)
  let (handoff, nixStore) ←
    if (json.getObjVal? "handoff").isOk || (json.getObjVal? "nixStore").isOk then do
      let rooted : ProtectedHandoff ← IO.ofExcept (fromJson? json)
      unless rooted.nixStore.isAbsolute && toJson rooted == json do
        throw (IO.userError "invalid protected execution handoff")
      pure (rooted.handoff, some rooted.nixStore)
    else pure (← IO.ofExcept (fromJson? (α := Handoff) json), none)
  let config := handoff.configuration
  config.validate
  let boundary ← Boundary.reopen config.directory
  unless boundary.name == handoff.scope do
    throw (IO.userError "managed Nix execution scope changed")
  boundary.requireLedger handoff.origin
  let grant := handoff.handle
  let binding : Binding := ⟨grant.key, grant.dispatch⟩
  let selected := handoff.work.selection (nixStore.getD config.nix)
  unless supports selected do
    throw (IO.userError "managed Nix execution requires the prepared local store")
  let work ← IO.ofExcept (config.launches.workDescriptor handoff.descriptor)
  unless (LaunchDescriptor.resolve (fun _ => some selected) work).isSome do
    throw (IO.userError "the executor selection differs from the exact launch descriptor")
  let installable ← Agent.selectedInstallable selected.storeDir selected.job selected.output
  let request ← IO.ofExcept (Evaluator.DerivationEvidence.request
    selected.storeDir selected.job selected.output)
  let .observed claim ← config.launches.observeClaim grant handoff.origin | return .retryPendingRoute
  let some claim := claim | throw (IO.userError "managed Nix launch permission missing or ineligible")
  unless claim.identity = boundary.identity binding do
    throw (IO.userError "managed Nix launch permission belongs to another execution boundary")
  let some result ← boundary.runRetaining binding (do
    let .ok captured ← (Agent.observeDerivation config.nix selected.target request).toBaseIO
      | return (.error (IO.userError "managed Nix derivation could not be checked"), none)
    let outLink ← nixStore.mapM fun _ => OutputRoot.reserve config.directory claim.identity
    let observed ← handoff.joinBuild installable (.ofDeclaration captured.observation.declaration) outLink
    if observed.exitCode != 0 then
      let failure : JoinedFailure := ⟨1, handoff.work, observed.exitCode⟩
      return (.error (IO.userError s!"managed Nix command exited {observed.exitCode}"),
        some (toJson failure).compress)
    let report := observed.report
    match Agent.interpretRealization selected.target selected.storeDir selected.job selected.output
        captured.json report with
    | .error why => return (.error (IO.userError why), none)
    | .ok bundle =>
      if outLink.isSome then
        let #[(name, path)] := bundle.outputs
          | throw (IO.userError "expected a single protected output")
        OutputRoot.check config.directory claim.identity name path selected.target
      let transcript : Transcript := ⟨handoff.work, captured.json, report⟩
      return (.ok report, some (transcript.encode outLink.isSome)))
    | throw (IO.userError "the execution handoff was already reserved or retired")
  return .completed (← IO.ofExcept result)

private def LaunchLedger.executorOptions : LaunchLedger → Array String
  | .postgresRouted .. | .postgresRoutedAuthority .. =>
    #[s!"--property=RestartForceExitStatus={retryRouteExitStatus}", "--property=RestartSec=1s"]
  | _ => #[]

/-- Open the managed worker adapter. Observe the checked terminal transcript
for the exact handoff independently of whether the launch reply was received. -/
public def openExecution (config : Configuration) (resolve : String → IO NixSelection)
    (protectOutput : Bool := false) :
    IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) := do
  config.validate
  let boundary ← Boundary.reopen config.directory
  let adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle :=
    boundary.managed fun _ => throw (IO.userError "managed Nix requires a detached executor")
  let recoverResult := fun expected (handle : Handle UInt64 UInt64 String) => do
    unless expected = adapter.identity handle do return none
    discard boundary.ledger
    let some encoded ← boundary.recoverResult ⟨handle.key, handle.dispatch⟩ | return none
    let some (.succeeded transcript) := decodeRetained encoded protectOutput | return none
    let selected ← resolve handle.dispatch.descriptor
    unless supports selected do return none
    let request : Request Recovery.ExecutionIdentity Work := ⟨adapter.identity handle, Work.ofSelection selected⟩
    let payload : Result.Payload := ⟨transcript.derivation, transcript.report⟩
    -- The protected lookup supplies the binding for the decoded result.
    return request.checkTranscript ⟨expected, transcript.work, payload⟩ (·.interpret selected)
  let recoverJoinedFailure := fun expected (handle : Handle UInt64 UInt64 String) => do
    unless expected = adapter.identity handle do return false
    discard boundary.ledger
    let some encoded ← boundary.recoverResult ⟨handle.key, handle.dispatch⟩ | return false
    let some (.joinedFailure failure) := decodeRetained encoded protectOutput | return false
    let selected ← resolve handle.dispatch.descriptor
    return supports selected && decide (failure.work = Work.ofSelection selected)
  return { adapter with
    pinLedger := config.launches.pin boundary
    recoverResult := some recoverResult
    recoverJoinedFailure := some recoverJoinedFailure
    execute := fun expected handle => do
      let selected ← resolve handle.dispatch.descriptor
      unless supports selected do
        throw (IO.userError "managed Nix execution requires the prepared local store")
      unless expected = adapter.identity handle do
        throw (IO.userError "managed Nix handoff selected a different occurrence")
      let handoff : Handoff := ⟨config, expected.boundary, ← boundary.ledger,
        handle.key.request, handle.key.generation,
        handle.dispatch.operation, handle.dispatch.claimant, handle.dispatch.assignment,
        handle.dispatch.descriptor, Work.ofSelection selected⟩
      let options := #["--property=UnsetEnvironment=PGPASSWORD"] ++ config.launches.executorOptions
      let payload := if protectOutput then
          toJson (⟨handoff, selected.target.executable⟩ : ProtectedHandoff)
        else toJson handoff
      discard <| handoff.runService "executor" options config.worker
        #["--execute-managed-nix", payload.compress]
      let some recovered ← recoverResult expected handle
        | throw (IO.userError "managed Nix executor returned without an exact checked result")
      return recovered }

end Hydra.Agent.NixExecutionBoundary
