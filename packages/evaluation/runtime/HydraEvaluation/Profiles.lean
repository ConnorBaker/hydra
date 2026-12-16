module

public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluation.InputStaging
public import HydraEvaluation.IetsJournal
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluation.IetsInventoryLive
import HydraEvaluation.NixEvalJobs
import Std.Data.HashMap
import Std.Sync.Mutex
import all Init.System.ST

/-! Static evaluation profiles for a trusted worker. A request selects a named
profile and an attempt identity. Configuration supplies every evaluator argument. -/

namespace Hydra.Evaluator.Profiles

open Lean Journal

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

/-- Price a staged root only for the offered profile binding on this evaluator.
An unstaged profile supplies no estimate. Even a zero estimate leaves the
ordinary post-begin staging and verification requirements in force. -/
public def Profile.estimateInput (profile : Profile) (executable : String) (offered : ByteArray)
    (route : InputStaging.Route) : IO (Option Nat) := do
  let .ok (_, binding) := profile.launchBinding executable | return none
  unless binding == offered && route.profile == profile.key do return none
  let .ok (some artifact) := profile.inputArtifact? | return none
  route.estimate profile.source artifact

/-- A successful quote is for the same root and route that profile
preparation would stage. It provides no authorization to run that action. -/
public theorem Profile.estimateInput_binding {profile : Profile} {executable : String}
    {offered : ByteArray} {route : InputStaging.Route} {s t : ST.Internal.Void IO.RealWorld}
    {bytes : Nat} (ok : profile.estimateInput executable offered route s = .ok (some bytes) t) :
    ∃ alternate artifact,
      profile.launchBinding executable = .ok (alternate, offered) ∧
      profile.inputArtifact? = .ok (some artifact) ∧
      profile.prepareInput (some route) = .ok (route.stage profile.source artifact) ∧
      route.estimate profile.source artifact s = .ok (some bytes) t := by
  cases launch : profile.launchBinding executable with
  | error _ =>
    simp only [estimateInput, launch] at ok
    cases ok
  | ok result =>
    obtain ⟨alt, binding⟩ := result
    simp only [estimateInput, launch] at ok
    split at ok
    case isFalse => cases ok
    rename_i eq
    simp only [Bool.and_eq_true, beq_iff_eq] at eq
    obtain ⟨rfl, key⟩ := eq
    cases found : profile.inputArtifact? with
    | error _ =>
      rw [found] at ok
      cases ok
    | ok value =>
      cases value with
      | none =>
        rw [found] at ok
        cases ok
      | some artifact =>
        simp only [found] at ok
        have valid := (InputStaging.Route.estimate_observed ok).1
        refine ⟨_, _, rfl, rfl, ?_, ok⟩
        simp [prepareInput, found, valid, key, Bind.bind, Except.bind]
        rfl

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
      let command ← IO.ofExcept (IetsInventoryLive.prepareCommand mode.chunk ⟨executable⟩
        (.file profile.source) profile.evaluationArgs controlled[profile.key]?)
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
