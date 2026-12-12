module

public import Hydra.Evaluator.Profiles.Binding
public import Hydra.Evaluator.InputStaging
public import Hydra.Evaluator.IetsJournal
public import Hydra.Evaluator.ManagedIets.Descriptor
public import Hydra.Evaluator.IetsInventoryProfile
public import Hydra.Evaluator.IetsInventoryLive
import Hydra.Evaluator.NixEvalJobs
import Std.Data.HashMap
import Std.Sync.Mutex

/-! Static evaluation profiles for a trusted worker. A request selects a named
profile and an attempt identity. Configuration supplies every evaluator argument. -/

namespace Hydra.Evaluator.Profiles

open Lean Journal

/-- The worker configures the executable and optional managed boundary.
Both choices are part of the binding checked before Start. -/
public def nixEvalJobsDescriptor (executable : String) (managed := false) : Except String Json := do
  unless (System.FilePath.mk executable).isAbsolute && !executable.contains '\x00' do
    throw "expected an absolute nix-eval-jobs executable"
  let base := if managed then ManagedIets.profileDescriptor else Json.mkObj []
  return base.setObjVal! "nixEvalJobs" (toJson executable)

/-- A staged profile binds exactly the root metadata alongside its provider
and optional managed execution policy. Store routes are never profile data. -/
public def Profile.inputArtifact? (profile : Profile) : Except String (Option InputStaging.Artifact) := do
  let some descriptor := profile.bindingDescriptor | return none
  let .ok raw := descriptor.getObjVal? "inputArtifact" | return none
  let artifact : InputStaging.Artifact ← fromJson? raw
  artifact.validate profile.source
  let managed ← ManagedIets.enabled profile.bindingDescriptor
  let expected ← match descriptor.getObjVal? "nixEvalJobs" with
    | .ok value => do nixEvalJobsDescriptor (← value.getStr?) managed
    | .error _ => pure (if managed then ManagedIets.profileDescriptor else Json.mkObj [])
  unless descriptor == expected.setObjVal! "inputArtifact" (toJson artifact) do
    throw "input staging requires an ordinary evaluator profile"
  return some artifact

/-- Check route agreement now, deferring the actual transfer until a fresh begin. -/
public def Profile.prepareInput (profile : Profile) (route : Option InputStaging.Route) :
    Except String (IO Unit) := do
  match ← profile.inputArtifact?, route with
  | none, none => return pure ()
  | some artifact, some route =>
    route.validate
    unless route.profile == profile.key do throw "input staging route belongs to another profile"
    return route.stage profile.source artifact
  | _, _ => throw "input staging requires both a bound artifact and a configured route"

/-- Legacy profiles without this descriptor continue to use Iets. -/
public def Profile.nixEvalJobs (profile : Profile) : Except String (Option String) := do
  let some descriptor := profile.bindingDescriptor | return none
  let staged := (← profile.inputArtifact?).isSome
  let .ok value := descriptor.getObjVal? "nixEvalJobs" | return none
  let executable ← value.getStr?
  let managed ← ManagedIets.enabled profile.bindingDescriptor
  unless staged || descriptor == (← nixEvalJobsDescriptor executable managed) do
    throw "nix-eval-jobs cannot be combined with another profile descriptor"
  return some executable

/-- Recheck the worker-selected executable at each managed handoff. The
configured default belongs to Iets only. -/
public def Profile.managedProvider (profile : Profile) (executable : String) :
    Except String ManagedIets.Provider := do
  unless ← ManagedIets.enabled profile.bindingDescriptor do throw "expected a managed evaluator profile"
  unless (System.FilePath.mk executable).isAbsolute && !executable.contains '\x00' &&
      !profile.source.trimAscii.isEmpty && !profile.source.startsWith "-" &&
      !profile.source.contains '\x00' && profile.evaluationArgs.all (!·.contains '\x00') do
    throw "invalid managed executable, source or argument"
  let some path ← profile.nixEvalJobs | do
    unless (← profile.inputArtifact?).isSome || profile.bindingDescriptor == some ManagedIets.profileDescriptor do
      throw "unexpected managed evaluator profile fields"
    return .iets
  unless path == executable do throw "managed evaluator differs from the profile executable"
  return .nixEvalJobs

/-- Resolve the alternate executable and exact profile bytes at both endpoints. -/
public def Profile.launchBinding (profile : Profile) (executable : String) :
    Except String (Option String × ByteArray) := do
  let alternate ← profile.nixEvalJobs
  let selected := alternate.getD executable
  if ← ManagedIets.enabled profile.bindingDescriptor then
    discard <| profile.managedProvider selected
  return (alternate, profile.binding selected)

public abbrev CaptureResult := Except Capture.Error (Capture.Result (Except Iets.RunError Unit))

/-- Submit an attributed attempt to its configured independent capture owner.
Only that owner can return a fresh begin and continue into the producer. -/
public abbrev ManagedStart := Attempt → Profile → String → ByteArray → IO BeginResult

private structure MixedProfile where
  mode : IetsInventoryProfile.Mode
  command : IetsInventoryLive.Command mode.geometry

/-- The fixed profile inventory and its local capture tasks. -/
public structure Service where
  private mk ::
  private profiles : Std.HashMap String Profile
  private controlled : Std.HashMap String IetsContext.Launch
  private managed : Std.HashMap String ManagedStart
  private staging : Std.HashMap String (IO Unit)
  private mixed : Std.HashMap String MixedProfile
  private executable : String
  private journal : Store ByteArray ByteArray ByteArray
  private active : Std.Mutex (Array (Task Unit))
  private observeCapture : Attempt → CaptureResult → BaseIO Unit

/-- Build a worker with one immutable profile per key. The observer receives
capture outcomes separately from the begin observation. -/
public def openService (journal : Store ByteArray ByteArray ByteArray) (executable : String)
    (profiles : Array Profile)
    (observeCapture : Attempt → CaptureResult → BaseIO Unit := fun _ _ => pure ())
    (controlledScratch : Option System.FilePath := none)
    (managedIets : Option ManagedStart := none)
    (inputStaging : Array InputStaging.Route := #[]) : IO Service := do
  unless (System.FilePath.mk executable).isAbsolute do
    throw (IO.userError "evaluation profile worker requires an absolute Iets executable path")
  let mut byKey : Std.HashMap String Profile := {}
  let mut controlled : Std.HashMap String IetsContext.Launch := {}
  let mut managed : Std.HashMap String ManagedStart := {}
  let mut staging : Std.HashMap String (IO Unit) := {}
  let mut mixed : Std.HashMap String MixedProfile := {}
  for profile in profiles do
    unless validKey profile.key && !profile.source.trimAscii.isEmpty && !profile.source.startsWith "-" do
      throw (IO.userError "invalid evaluation profile key or source")
    if byKey.contains profile.key then
      throw (IO.userError s!"duplicate evaluation profile {repr profile.key}")
    byKey := byKey.insert profile.key profile
    let route := inputStaging.find? (·.profile == profile.key)
    let prepare ← IO.ofExcept (profile.prepareInput route)
    if route.isSome then staging := staging.insert profile.key prepare
    let (alternate, _) ← IO.ofExcept (profile.launchBinding executable)
    if ← IO.ofExcept (ManagedIets.enabled profile.bindingDescriptor) then
      let some start := managedIets | throw (IO.userError "managed evaluator profile requires managedIets")
      managed := managed.insert profile.key start
    if alternate.isSome then continue
    if let some launch ← IO.ofExcept (IetsContext.fromDescriptor profile.bindingDescriptor profile.source
        executable profile.evaluationArgs controlledScratch) then
      controlled := controlled.insert profile.key launch
      if managed.contains profile.key then
        throw (IO.userError "managed local evaluator profile requires a local-store input")
    if let some mode ← IO.ofExcept (IetsInventoryProfile.ofDescriptor profile.bindingDescriptor) then
      unless !controlled.contains profile.key do
        throw (IO.userError "verified launch profiles do not select mixed Iets capture")
      let command ← IO.ofExcept (IetsInventoryLive.prepareCommand mode.chunk ⟨executable⟩
        (.file profile.source) profile.evaluationArgs)
      mixed := mixed.insert profile.key ⟨mode, command⟩
    else if profile.evaluationArgs.any (fun arg => arg == "--emit-branch-inventory" ||
        arg.startsWith "--emit-branch-inventory=") then
      throw (IO.userError "Iets branch inventory requires a bound profile descriptor")
  unless staging.size == inputStaging.size do throw (IO.userError "unknown or duplicate input staging route")
  return ⟨byKey, controlled, managed, staging, mixed, executable, journal, ← Std.Mutex.new #[], observeCapture⟩

/-- Look up the same immutable bytes checked by Start without beginning a
capture. A missing profile cannot authorize a new journal operation. -/
public def Service.profileBinding? (service : Service) (key : String) : Except String (Option ByteArray) := do
  let some profile := service.profiles[key]? | return none
  return some (← profile.launchBinding service.executable).2

/-- Check any expected binding against the configured profile before touching
the journal, then confirm a local or independently owned begin. Capture starts
a producer only upon `.created`. An exact prior begin supplies no evidence that
the producer started or that it remains alive. An I/O error leaves the effect of
begin uncertain. A new attempt identity is required to replace an abandoned run. -/
public def Service.start (service : Service) (request : Request)
    (expectedBinding : Option ByteArray := none) (operation : Option ByteArray := none) :
    IO (Except Refusal Admission) := do
  let some profile := service.profiles[request.profile]? | return .error .unknownProfile
  let controlled := service.controlled[request.profile]?
  let managed := service.managed[request.profile]?
  let mixed := service.mixed[request.profile]?
  let prepare := service.staging[request.profile]?
  if (controlled.isSome || managed.isSome || mixed.isSome || prepare.isSome) && operation.isNone then
    return .error .invalidOperation
  let (nixEvalJobs, profileBinding) ← IO.ofExcept (profile.launchBinding service.executable)
  if expectedBinding.any (· != profileBinding) then return .error .bindingMismatch
  if let some token := operation then
    unless expectedBinding.isSome && validOperation token do return .error .invalidOperation
    if let some start := managed then
      match ← start request.attempt profile (nixEvalJobs.getD service.executable) token with
      | .created => return .ok .admitted
      | .replayed => return .ok .existing
      | .conflict => return .error .bindingConflict
  let binding := journalBinding profileBinding operation
  let began ← IO.Promise.new (α := Except IO.Error BeginResult)
  let journal := { service.journal with begin := fun attempt binding => do
    let result ← (service.journal.begin attempt binding).toBaseIO
    began.resolve result
    EIO.ofExcept result }
  let task ← BaseIO.asTask (prio := .dedicated) do
    let result ← match mixed with
      | some profile =>
        let invocation := profile.mode.invocation request.attempt binding
        profile.command.capture journal invocation.producer profile.mode.rowLimit
      | none =>
        let arguments := profile.evaluationArgs.push profile.source
        let backend := match nixEvalJobs with
          | some executable => NixEvalJobs.backend executable arguments
          | none => Iets.backend service.executable arguments (controlled := controlled)
        Capture.run journal request.attempt binding { backend with run := fun emit => do
          if let some stage := prepare then
            try stage catch cause => return .error (.prelaunchRejected cause)
          backend.run emit } IetsJournal.encodeReport IetsJournal.observeTerminal
    service.observeCapture request.attempt result
  service.active.atomically do
    let stillRunning ← (← get).filterM (fun active => return !(← IO.hasFinished active))
    set (stillRunning.push task)
  let some result ← IO.wait began.result?
    | throw (IO.userError "evaluation capture ended before reporting begin")
  match ← EIO.ofExcept result with
  | .created => return .ok .admitted
  | .replayed => return .ok .existing
  | .conflict => return .error .bindingConflict

end Hydra.Evaluator.Profiles
