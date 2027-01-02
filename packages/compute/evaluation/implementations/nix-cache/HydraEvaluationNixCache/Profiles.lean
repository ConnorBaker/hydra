module

public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluationNixCache.InputStaging
public import HydraEvaluationNixCache.IetsJournal
public import HydraEvaluation.IetsInventoryProfile
public import HydraEvaluationNixCache.IetsInventoryLive
import HydraEvaluationNixCache.IetsBackend
import HydraEvaluationNixCache.NixEvalJobs
import HydraFoundation.Distinct
import Std.Data.ExtDTreeMap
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

private abbrev LocalCapture := Writer ByteArray ByteArray ByteArray → Attempt → ByteArray → BaseIO CaptureResult

/-- Only a detached owner needs the original profile. Each local producer
closes over the checked command, never a journal, attempt or operation. -/
private inductive Producer (key : String) (binding : ByteArray) where
  | managed (start : ManagedStart) (profile : Profile) (executable : String)
      (named : profile.key = key) (checked : ∃ base alt,
        profile.launchBinding base = .ok (alt, binding) ∧ alt.getD base = executable)
  | direct (attributed : Bool) (capture : LocalCapture) (checked : ∃ (p : Profile), ∃ base alt,
      p.key = key ∧ p.launchBinding base = .ok (alt, binding))

private structure Prepared (key : String) where
  binding : ByteArray
  producer : Producer key binding

private def Profile.prepare (profile : Profile) (executable : String) (scratch : Option System.FilePath)
    (managedIets : Option ManagedStart) (route : Option InputStaging.Route) : Except String (Prepared profile.key) := do
  let stage ← profile.prepareInput route
  let ⟨(alternate, binding), checked⟩ ← MonadAttach.attach (profile.launchBinding executable)
  let direct (attributed : Bool) (capture : LocalCapture) : Prepared profile.key :=
    ⟨binding, .direct attributed capture ⟨profile, executable, alternate, rfl, checked⟩⟩
  let enabled ← ManagedIets.enabled profile.bindingDescriptor
  let managed := if enabled then managedIets else none
  if enabled && managed.isNone then throw "managed evaluator profile requires managedIets"
  let mut controlled := none
  if alternate.isNone then
    controlled ← IetsContext.fromDescriptor profile.bindingDescriptor profile.source
      executable profile.evaluationArgs scratch
    if controlled.isSome && managed.isSome then
      throw "managed local evaluator profile requires a local-store input"
    if let some mode ← IetsInventoryProfile.ofDescriptor profile.bindingDescriptor then
      let command ← IetsInventoryLive.prepareCommand mode.chunk ⟨executable⟩ (.file profile.source)
        profile.evaluationArgs controlled
      return direct true fun journal attempt source =>
        command.capture journal (mode.invocation attempt source).producer mode.rowLimit
    if profile.evaluationArgs.any (fun arg => arg == "--emit-branch-inventory" ||
        arg.startsWith "--emit-branch-inventory=") then
      throw "Iets branch inventory requires a bound profile descriptor"
  if let some start := managed then
    return ⟨binding, .managed start profile (alternate.getD executable) rfl ⟨executable, alternate, checked, rfl⟩⟩
  let arguments := profile.evaluationArgs.push profile.source
  let backend := match alternate with
    | some path => NixEvalJobs.backend path arguments
    | none => Iets.backend executable arguments (controlled := controlled)
  let deterministic ← deterministicReports profile.bindingDescriptor
  let encoder := if deterministic then IetsJournal.encodeDeterministicReport else IetsJournal.encodeReport
  -- Only the fresh branch of Capture.run enters this action. Detached owners stage independently.
  let backend := if route.isNone then backend else { backend with run := fun emit => do
    try stage catch cause => return .error (.prelaunchRejected cause)
    backend.run emit }
  return direct (controlled.isSome || route.isSome) fun journal attempt source =>
    Capture.run journal attempt source backend encoder IetsJournal.observeTerminal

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

/-- The fixed profile inventory and its local capture tasks. -/
public structure Service where
  private mk ::
  private profiles : Std.ExtDTreeMap String Prepared compare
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
  -- First occurrence wins during profile validation. Count matched *profiles*,
  -- not route keys, to reject duplicates or unknowns only after this pass.
  let routes := inputStaging.lookupByKey InputStaging.Route.profile profiles.size
  let mut byKey : Std.ExtDTreeMap String Prepared compare := {}
  let mut staged := 0
  for profile in profiles do
    unless validKey profile.key && !profile.source.trimAscii.isEmpty && !profile.source.startsWith "-" do
      throw (IO.userError "invalid evaluation profile key or source")
    if byKey.contains profile.key then
      throw (IO.userError s!"duplicate evaluation profile {repr profile.key}")
    let route := routes.get profile.key
    let prepared ← IO.ofExcept (profile.prepare executable controlledScratch managedIets route)
    byKey := byKey.insert profile.key prepared
    if route.isSome then staged := staged + 1
  unless staged == inputStaging.size do throw (IO.userError "unknown or duplicate input staging route")
  return fun journal => do
    return ⟨byKey, journal, ← Std.Mutex.new {}, observeCapture⟩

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

/-- Prune finished tasks and apply one lifecycle transition under the same fence. -/
@[inline] private def Service.transition {α : Type} (service : Service) (step : LifecycleState → α × LifecycleState) : IO α :=
  service.lifecycle.atomically do
    let cur ← get
    let active ← cur.active.filterM fun (_, task) => return !(← IO.hasFinished task)
    let (answer, next) := step { cur with active }
    set next
    return answer

private def LifecycleState.observe (st : LifecycleState) : ListenerObservation :=
  ⟨st.draining, st.pendingStarts, st.active.map Prod.fst⟩

/-- Read this listener's current drain flag, pending Start count, and active
local producer attempts without changing the fence. -/
public def Service.inspectLifecycle (service : Service) : IO ListenerObservation :=
  service.transition fun st => (st.observe, st)

/-- Atomically fence this listener against all new Start requests (including
requests arriving on existing HTTP/2 connections) and return its current
lifecycle observation. Idempotent on retry. -/
public def Service.beginDrain (service : Service) : IO ListenerObservation :=
  service.transition fun st =>
    let next := { st with draining := true }
    (next.observe, next)

/-- Look up the same immutable bytes checked by Start without beginning a
capture. A missing profile cannot authorize a new journal operation. -/
public def Service.profileBinding? (service : Service) (key : String) : Except String (Option ByteArray) :=
  .ok ((service.profiles.get? key).map (·.binding))

private def Service.capture (service : Service) (run : LocalCapture) (attempt : Attempt)
    (binding : ByteArray) : IO BeginResult := do
  let began ← IO.Promise.new (α := Except IO.Error BeginResult)
  let journal := { service.journal with begin := fun attempt binding => do
    let result ← (service.journal.begin attempt binding).toBaseIO
    began.resolve result
    EIO.ofExcept result }
  let task ← BaseIO.asTask (prio := .dedicated) do
    service.observeCapture attempt (← run journal attempt binding)
  -- Register the producer BEFORE waiting on `began` or returning so any
  -- concurrent drain observes either `pendingStarts > 0` or this attempt.
  service.transition fun st => ((), { st with active := st.active.push (attempt, task) })
  let some result ← IO.wait began.result?
    | throw (IO.userError "evaluation capture ended before reporting begin")
  EIO.ofExcept result

private def classifyBegin : BeginResult → Except Refusal Admission
  | .created => .ok .admitted
  | .replayed => .ok .existing
  | .conflict => .error .bindingConflict

/-- Check any expected binding against the configured profile before touching
the journal, then confirm a local or independently owned begin. Capture starts
a producer only upon `.created`. An exact prior begin supplies no evidence that
the producer started or that it remains alive. An I/O error leaves the effect of
begin uncertain. A new attempt identity is required to replace an abandoned run. -/
public def Service.start (service : Service) (request : Request)
    (expectedBinding : Option ByteArray := none) (operation : Option ByteArray := none) :
    IO (Except Refusal Admission) := do
  let some prepared := service.profiles.get? request.profile | return .error .unknownProfile
  if operation.isNone then
    let .direct false .. := prepared.producer | return .error .invalidOperation
  if expectedBinding.any (· != prepared.binding) then return .error .bindingMismatch
  if let some token := operation then
    unless expectedBinding.isSome && validOperation token do return .error .invalidOperation
  let result ← match prepared.producer with
    | .managed start profile executable _ _ => do
      let some token := operation | return .error .invalidOperation
      start request.attempt profile executable token
    | .direct _ run _ => service.capture run request.attempt (journalBinding prepared.binding operation)
  return classifyBegin result

/-- Run `action` under an admitted Start slot, or return `none` immediately if
this listener has begun draining. -/
public def Service.withStartSlot {α : Type} (service : Service) (action : IO α) :
    IO (Option α) := do
  let entered ← service.transition fun st =>
    if st.draining then (false, st) else (true, { st with pendingStarts := st.pendingStarts + 1 })
  unless entered do return none
  try
    return some (← action)
  finally
    service.transition fun st => ((), { st with pendingStarts := st.pendingStarts - 1 })

end Hydra.Evaluator.Profiles
