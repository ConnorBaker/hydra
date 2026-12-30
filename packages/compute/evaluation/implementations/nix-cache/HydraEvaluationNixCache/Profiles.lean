module

public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCache.InputStaging
public import HydraEvaluationNixCache.IetsJournal
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluationNixCache.IetsInventoryLive
import HydraEvaluationNixCache.IetsBackend
import HydraEvaluationNixCache.NixEvalJobs
import Std.Data.ExtTreeMap
import Std.Sync.Mutex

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

public abbrev CaptureResult := Except Capture.Error (Capture.Result (Except Iets.RunError Unit))

/-- Submit an attributed attempt to its configured independent capture owner.
Only that owner can return a fresh begin and continue into the producer. -/
public abbrev ManagedStart := Attempt → Profile → String → ByteArray → IO BeginResult

private structure MixedProfile where
  mode : IetsInventoryProfile.Mode
  command : IetsInventoryLive.Command mode.geometry

/-- Snapshot of a single evaluator listener's admission fence and local
in-process producer state. -/
public structure ListenerObservation where
  /-- True once this listener has stopped admitting new Starts (including on
  existing HTTP/2 connections). -/
  draining : Bool
  /-- Number of Start requests admitted through the fence whose `begin` result
  has not yet settled into an active producer entry or returned. -/
  pendingStarts : Nat
  /-- Attempts of local in-process capture tasks that have not yet finished. -/
  activeAttempts : Array Attempt
  deriving DecidableEq, Repr

/-- Pure check that no Starts are in flight and no local producers remain active. -/
@[expose] public def ListenerObservation.quiescent (o : ListenerObservation) : Bool :=
  o.pendingStarts == 0 && o.activeAttempts.isEmpty

/-- Pure check that the listener is both fenced against new Starts and quiescent. -/
@[expose] public def ListenerObservation.safeToRemove (o : ListenerObservation) : Bool :=
  o.draining && o.quiescent

private structure LifecycleState where
  draining : Bool := false
  pendingStarts : Nat := 0
  active : Array (Attempt × Task Unit) := #[]

private def pruneActive (entries : Array (Attempt × Task Unit)) : IO (Array (Attempt × Task Unit)) :=
  entries.filterM fun (_, task) => return !(← IO.hasFinished task)

private def observeLifecycle (st : LifecycleState) : ListenerObservation :=
  ⟨st.draining, st.pendingStarts, st.active.map Prod.fst⟩

/-- The fixed profile inventory and its local capture tasks. -/
public structure Service where
  private mk ::
  private profiles : Std.ExtTreeMap String Profile compare
  private controlled : Std.ExtTreeMap String IetsContext.Launch compare
  private managed : Std.ExtTreeMap String ManagedStart compare
  private staging : Std.ExtTreeMap String (IO Unit) compare
  private mixed : Std.ExtTreeMap String MixedProfile compare
  private executable : String
  private journal : Writer ByteArray ByteArray ByteArray
  private lifecycle : Std.Mutex LifecycleState
  private observeCapture : Attempt → CaptureResult → BaseIO Unit

/-- Prepare all startup checks without opening a journal or launching a capture.
The returned service constructor binds the checked profiles to one journal. -/
public def prepareService (executable : String)
    (profiles : Array Profile)
    (observeCapture : Attempt → CaptureResult → BaseIO Unit := fun _ _ => pure ())
    (controlledScratch : Option System.FilePath := none)
    (managedIets : Option ManagedStart := none)
    (inputStaging : Array InputStaging.Route := #[]) : IO (Writer ByteArray ByteArray ByteArray → IO Service) := do
  unless (System.FilePath.mk executable).isAbsolute do
    throw (IO.userError "evaluation profile worker requires an absolute Iets executable path")
  let mut byKey : Std.ExtTreeMap String Profile compare := {}
  let mut controlled : Std.ExtTreeMap String IetsContext.Launch compare := {}
  let mut managed : Std.ExtTreeMap String ManagedStart compare := {}
  let mut staging : Std.ExtTreeMap String (IO Unit) compare := {}
  let mut mixed : Std.ExtTreeMap String MixedProfile compare := {}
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
  return fun journal => do
    return ⟨byKey, controlled, managed, staging, mixed, executable, journal, ← Std.Mutex.new {}, observeCapture⟩

/-- Build a worker with one immutable profile per key. The observer receives
capture outcomes separately from the begin observation. -/
public def openService (journal : Writer ByteArray ByteArray ByteArray) (executable : String)
    (profiles : Array Profile)
    (observeCapture : Attempt → CaptureResult → BaseIO Unit := fun _ _ => pure ())
    (controlledScratch : Option System.FilePath := none)
    (managedIets : Option ManagedStart := none)
    (inputStaging : Array InputStaging.Route := #[]) : IO Service := do
  let build ← prepareService executable profiles observeCapture controlledScratch managedIets inputStaging
  build journal

/-- Read this listener's current drain flag, pending Start count, and active
local producer attempts without changing the fence. -/
public def Service.inspectLifecycle (service : Service) : IO ListenerObservation :=
  service.lifecycle.atomically do
    let cur ← get
    let still ← pruneActive cur.active
    let next := { cur with active := still }
    set next
    return observeLifecycle next

/-- Atomically fence this listener against all new Start requests (including
requests arriving on existing HTTP/2 connections) and return its current
lifecycle observation. Idempotent on retry. -/
public def Service.beginDrain (service : Service) : IO ListenerObservation :=
  service.lifecycle.atomically do
    let cur ← get
    let still ← pruneActive cur.active
    let next := { cur with draining := true, active := still }
    set next
    return observeLifecycle next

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
  let deterministic ← IO.ofExcept (deterministicReports profile.bindingDescriptor)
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
        let encoder := if deterministic then IetsJournal.encodeDeterministicReport else IetsJournal.encodeReport
        Capture.run journal request.attempt binding { backend with run := fun emit => do
          if let some stage := prepare then
            try stage catch cause => return .error (.prelaunchRejected cause)
          backend.run emit } encoder IetsJournal.observeTerminal
    service.observeCapture request.attempt result
  -- Register the producer BEFORE waiting on `began` or returning so any
  -- concurrent drain observes either `pendingStarts > 0` or this attempt.
  service.lifecycle.atomically do
    let cur ← get
    let still ← pruneActive cur.active
    set { cur with active := still.push (request.attempt, task) }
  let some result ← IO.wait began.result?
    | throw (IO.userError "evaluation capture ended before reporting begin")
  match ← EIO.ofExcept result with
  | .created => return .ok .admitted
  | .replayed => return .ok .existing
  | .conflict => return .error .bindingConflict

/-- Run `action` under an admitted Start slot, or return `none` immediately if
this listener has begun draining. -/
public def Service.withStartSlot {α : Type} (service : Service) (action : IO α) :
    IO (Option α) := do
  let entered ← service.lifecycle.atomically do
    let cur ← get
    let still ← pruneActive cur.active
    if cur.draining then
      set { cur with active := still }
      return false
    set { cur with active := still, pendingStarts := cur.pendingStarts + 1 }
    return true
  unless entered do return none
  try
    return some (← action)
  finally
    service.lifecycle.atomically do
      let cur ← get
      let still ← pruneActive cur.active
      set { cur with active := still, pendingStarts := cur.pendingStarts - 1 }

end Hydra.Evaluator.Profiles
