module

public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.NixExecutionBoundary.SystemdUnit
public import HydraManagedBuild.NixExecutionBoundary.Build
public import HydraNixExecution.NixExecutionBoundary.OutputRoot
public import HydraWorker.NamedAuthority.ManagedAdmission
import HydraNixExecution.LaunchDescriptor
import HydraNixExecution.NixExecutionBoundary.Result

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

private inductive ClaimObservation where
  | observed (claim : Option Recovery.ManagedPermission)
  | routeStillPending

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
public structure ExecutionConfig (Ledger : Type) where
  directory : System.FilePath
  nix : System.FilePath
  systemdRun : System.FilePath
  worker : System.FilePath
  launches : Ledger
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

private structure Handoff (Ledger : Type) where
  configuration : ExecutionConfig Ledger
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
private structure ProtectedHandoff (Ledger : Type) where
  handoff : Handoff Ledger
  nixStore : System.FilePath
  deriving FromJson, ToJson

-- The detached manager starts without the worker service's environment.
-- The protected handoff carries the original admitted lifetime explicitly.
private structure AdmittedHandoff (Ledger : Type) where
  workerInstance : String
  execution : ProtectedHandoff Ledger
  deriving FromJson, ToJson

private def Handoff.handle (handoff : Handoff Ledger) : Handle UInt64 UInt64 String :=
  ⟨⟨handoff.request, handoff.generation⟩,
    ⟨handoff.operation, handoff.claimant, handoff.assignment, handoff.descriptor⟩⟩

private def ExecutionConfig.validate (config : ExecutionConfig Ledger) (validate : Ledger → IO Unit) : IO Unit := do
  unless [config.directory, config.nix, config.systemdRun, config.worker].all System.FilePath.isAbsolute do
    throw (IO.userError "managed Nix execution requires absolute authority and executable paths")
  validate config.launches

/-- Only builds whose closure was made available in the local store can use
this authority. Delegated realization requires a boundary at its own executor. -/
public def supports (selection : NixSelection) : Bool :=
  selection.origin.store == "local" && selection.target.store == "local" &&
    selection.storeDir == ("/nix/store" : System.FilePath)

private def Handoff.identity (handoff : Handoff Ledger) : Recovery.ExecutionIdentity :=
  let binding : Binding := ⟨handoff.handle.key, handoff.handle.dispatch⟩
  ⟨handoff.scope, binding.occurrence⟩

private def Handoff.runService (handoff : Handoff Ledger) (role unit : String) (options : Array String)
    (program : System.FilePath) (arguments : Array String) : IO String := do
  let result ← IO.Process.output {
    cmd := handoff.configuration.systemdRun.toString
    args := #["--quiet", "--wait", "--pipe", "--collect", "--property=Type=exec",
      s!"--unit={unit}"] ++ options ++ #["--", program.toString] ++ arguments
    env := #[("PGPASSWORD", none)]
  }
  unless result.exitCode == 0 do
    throw (IO.userError s!"managed Nix {role} did not complete (exit {result.exitCode})\n{result.stderr}")
  return result.stdout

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

deriving instance FromJson, ToJson for CommandExit

/-- Main process of the trusted transient build service. The Nix subprocess's
output stays behind a pipe, so only this helper can report its observed exit. -/
public def runBuildCommand (nix : System.FilePath) (unit installable : String)
    (mode : BuildMode := .standard) (outLink : Option System.FilePath := none) : IO String := do
  return (toJson (← buildCommand nix unit installable mode outLink)).compress

-- The package pins its companion executable. Standalone workers retain
-- the original entry point. Never try another command after invocation.
private def packagedBuildHelper : Option System.FilePath := none

private def Handoff.joinBuild (handoff : Handoff Ledger) (installable : String)
    (mode : BuildMode) (outLink : Option System.FilePath) : IO CommandExit := do
  let unit := buildUnitName handoff.identity
  let helper := match mode, outLink with
    | .standard, none => "--run-managed-nix-build"
    | .floating, none => "--run-managed-nix-ca-build"
    | .standard, some _ => "--run-managed-nix-rooted-build"
    | .floating, some _ => "--run-managed-nix-rooted-ca-build"
  let args := #[helper, handoff.configuration.nix.toString, unit, installable] ++
    (outLink.map (fun base => #[base.toString])).getD #[]
  let reply ← handoff.runService "build" unit
    #["--property=ExitType=cgroup", "--property=KillMode=control-group",
      "--property=ProtectControlGroups=yes", "--property=PrivateNetwork=yes",
      "--property=NoNewPrivileges=yes",
      "--property=InaccessiblePaths=-/nix/var/nix/daemon-socket -/run/dbus/system_bus_socket",
      "--property=UnsetEnvironment=PGPASSWORD NIX_CONFIG NIX_REMOTE NIX_STORE_DIR NIX_STATE_DIR NIX_USER_CONF_FILES NIX_CONF_DIR"]
    (packagedBuildHelper.getD handoff.configuration.worker) args
  let observed : CommandExit ← IO.ofExcept ((Json.parse reply).bind fromJson?)
  unless observed.unit == unit && observed.exitCode < UInt32.size do
    throw (IO.userError "invalid managed Nix command report")
  return observed

/-- Recheck a managed claim at the pinned remote route before local admission. -/
public abbrev RemoteReader :=
  String → String → UInt64 → String → Nat → Nat → Handle UInt64 UInt64 String →
    IO (Option Recovery.ManagedPermission)

private def validateNamedRoute (history scope host : String) (port timeoutMs : Nat) : IO Unit := do
  unless history.length == 64 && scope.length == 64 && !host.isEmpty &&
      0 < port && port < UInt16.size && timeoutMs > 0 do
    throw (IO.userError "invalid remote named launch route")

private def verifyNamedHistory (history : String) (expected : LedgerLineage) : IO Unit := do
  unless expected.identity == history do throw (IO.userError "remote launch history changed")
  expected.verify

private def observeNamed (read : RemoteReader) (history scope : String) (claimant : UInt64)
    (host : String) (port timeoutMs : Nat) (grant : Handle UInt64 UInt64 String)
    (origin : Option (String × String)) (rooted : Bool) : IO ClaimObservation := do
  unless origin == some ("hydra_resource_reserved", history) &&
      grant.dispatch.claimant == claimant && rooted do
    throw (IO.userError "remote managed launch origin changed")
  return .observed (← read history scope claimant host port timeoutMs grant)

/-- Select the instance-bound admission port for the pinned endpoint. -/
public abbrev AdmissionEndpoint :=
  String → UInt16 → Nat → NamedAuthority.ManagedAdmission

private def admittedRead (worker : WorkerInstance) (occurrence : Recovery.ExecutionIdentity)
    (endpoint : AdmissionEndpoint) : RemoteReader :=
  fun history scope claimant host port timeoutMs grant => do
    let authority := endpoint host port.toUInt16 timeoutMs
    let some observed ← authority.readLaunchableAt ⟨history, scope, claimant⟩ worker grant occurrence
      | return none
    return some ⟨observed.val, none⟩

-- Provider operations selected before handing off a detached execution.
private structure LedgerOperations (Ledger : Type) where
  validate : Ledger → IO Unit
  pin : Ledger → Boundary → Option LedgerLineage → IO Unit
  workDescriptor : Ledger → String → Except String String
  observe : Ledger → Handle UInt64 UInt64 String → Option (String × String) →
    Bool → IO ClaimObservation
  executorOptions : Ledger → Array String

/-- Entry point for the trusted detached executor. It verifies the exact
durable claim before entering the separate local gate. The retry disposition
is available only before admission. Ambiguous executor or manager failure
after admission retains the hold. -/
private def executeWith [FromJson Ledger] [ToJson Ledger] (request : String)
    (ops : LedgerOperations Ledger) : IO ExecutionDisposition := do
  let json ← IO.ofExcept (Json.parse request)
  let (handoff, nixStore) ←
    if (json.getObjVal? "handoff").isOk || (json.getObjVal? "nixStore").isOk then do
      let rooted : ProtectedHandoff Ledger ← IO.ofExcept (fromJson? json)
      unless rooted.nixStore.isAbsolute && toJson rooted == json do
        throw (IO.userError "invalid protected execution handoff")
      pure (rooted.handoff, some rooted.nixStore)
    else pure (← IO.ofExcept (fromJson? (α := Handoff Ledger) json), none)
  let config := handoff.configuration
  config.validate ops.validate
  let boundary ← Boundary.reopen config.directory
  unless boundary.name == handoff.scope do
    throw (IO.userError "managed Nix execution scope changed")
  boundary.requireLedger handoff.origin
  let grant := handoff.handle
  let binding : Binding := ⟨grant.key, grant.dispatch⟩
  let selected := handoff.work.selection (nixStore.getD config.nix)
  unless supports selected do
    throw (IO.userError "managed Nix execution requires the prepared local store")
  let work ← IO.ofExcept (ops.workDescriptor config.launches handoff.descriptor)
  unless (LaunchDescriptor.resolve (fun _ => some selected) work).isSome do
    throw (IO.userError "the executor selection differs from the exact launch descriptor")
  let installable ← Agent.selectedInstallable selected.storeDir selected.job selected.output
  let request ← IO.ofExcept (Evaluator.DerivationEvidence.request
    selected.storeDir selected.job selected.output)
  let observation ← ops.observe config.launches grant handoff.origin nixStore.isSome
  let .observed claim := observation | return .retryPendingRoute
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

private def recoverJoined (boundary : Boundary) (resolve : String → IO NixSelection)
    (protectOutput : Bool) (expected : Recovery.ExecutionIdentity) (handle : Handle UInt64 UInt64 String) :
    IO (Option Store.Realization.Bundle) := do
  unless expected = boundary.identity ⟨handle.key, handle.dispatch⟩ do return none
  discard boundary.ledger
  let some encoded ← boundary.recoverResult ⟨handle.key, handle.dispatch⟩ | return none
  let some (.succeeded transcript) := decodeRetained encoded protectOutput | return none
  let selected ← resolve handle.dispatch.descriptor
  unless supports selected do return none
  let request : Request Recovery.ExecutionIdentity Work := ⟨boundary.identity ⟨handle.key, handle.dispatch⟩, Work.ofSelection selected⟩
  let payload : Result.Payload := ⟨transcript.derivation, transcript.report⟩
  -- The protected lookup supplies the binding for the decoded result.
  return request.checkTranscript ⟨expected, transcript.work, payload⟩ (·.interpret selected)

/-- Recover only the protected, joined result of this exact occurrence.
Require a pre-existing ledger binding. There is no launch or pinning port. -/
public def readProtected (directory : System.FilePath) (origin : String × String)
    (resolve : String → IO NixSelection) (expected : Recovery.ExecutionIdentity)
    (handle : Handle UInt64 UInt64 String) : IO (Option Store.Realization.Bundle) := do
  let boundary ← Boundary.reopen directory
  boundary.requireLedger (some origin)
  recoverJoined boundary resolve true expected handle

private def openExecutionWith [ToJson Ledger] (ops : LedgerOperations Ledger)
    (config : ExecutionConfig Ledger) (resolve : String → IO NixSelection)
    (protectOutput : Bool) (admitted : Option WorkerInstance) :
    IO (ManagedExecution UInt64 UInt64 String Store.Realization.Bundle) := do
  config.validate ops.validate
  let boundary ← Boundary.reopen config.directory
  let adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle :=
    boundary.managed fun _ => throw (IO.userError "managed Nix requires a detached executor")
  let recoverResult := recoverJoined boundary resolve protectOutput
  let recoverJoinedFailure := fun expected (handle : Handle UInt64 UInt64 String) => do
    unless expected = adapter.identity handle do return false
    discard boundary.ledger
    let some encoded ← boundary.recoverResult ⟨handle.key, handle.dispatch⟩ | return false
    let some (.joinedFailure failure) := decodeRetained encoded protectOutput | return false
    let selected ← resolve handle.dispatch.descriptor
    return supports selected && decide (failure.work = Work.ofSelection selected)
  return { adapter with
    pinLedger := ops.pin config.launches boundary
    recoverResult := some recoverResult
    recoverJoinedFailure := some recoverJoinedFailure
    execute := fun expected handle => do
      let selected ← resolve handle.dispatch.descriptor
      unless supports selected do
        throw (IO.userError "managed Nix execution requires the prepared local store")
      unless expected = adapter.identity handle do
        throw (IO.userError "managed Nix handoff selected a different occurrence")
      let handoff : Handoff Ledger := ⟨config, expected.boundary, ← boundary.ledger,
        handle.key.request, handle.key.generation,
        handle.dispatch.operation, handle.dispatch.claimant, handle.dispatch.assignment,
        handle.dispatch.descriptor, Work.ofSelection selected⟩
      let options := #["--property=UnsetEnvironment=PGPASSWORD"] ++ ops.executorOptions config.launches
      let rooted : ProtectedHandoff Ledger := ⟨handoff, selected.target.executable⟩
      let (command, payload) := match admitted with
        | some worker => ("--execute-managed-warm-nix", toJson (⟨worker.text, rooted⟩ : AdmittedHandoff Ledger))
        | none => ("--execute-managed-nix", if protectOutput then toJson rooted else toJson handoff)
      discard <| handoff.runService "executor" (executorUnitName expected) options config.worker
        #[command, payload.compress]
      let some recovered ← recoverResult expected handle
        | throw (IO.userError "managed Nix executor returned without an exact checked result")
      return recovered }

end Hydra.Agent.NixExecutionBoundary
