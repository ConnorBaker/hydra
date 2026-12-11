module

public import Hydra.Evaluator.IetsJournal
import Std.Data.HashMap
import Std.Sync.Mutex

/-! Static evaluation profiles for a trusted worker. A request selects a named
profile and an attempt identity. Configuration supplies every Iets argument. -/

namespace Hydra.Evaluator.Profiles

open Lean Journal

/-- The inputs to a single evaluation profile, supplied at service construction. -/
public structure Profile where
  key : String
  source : String
  evaluationArgs : Array String := #[]
  deriving FromJson

/-- The configured profile values recorded by the journal and available through
report pages. The operator supplies a stable executable, source, and evaluation
environment for the intended observation interval. -/
public def Profile.binding (profile : Profile) (executable : String) : ByteArray :=
  (Json.mkObj [
    ("profile", toJson profile.key), ("source", toJson profile.source),
    ("evaluationArgs", toJson profile.evaluationArgs), ("executable", toJson executable)
  ]).compress.toUTF8

/-- The profile and attempt selected by a start caller. -/
public structure Request where
  attempt : Attempt
  profile : String
  deriving DecidableEq, Repr

/-- The meaning of a successful start reply. -/
public inductive Admission where
  /-- The worker observed the first successful journal begin for this binding.
  The capture task can proceed from that begin. -/
  | admitted
  /-- An exact binding was already present. Its producer is not restarted. -/
  | existing
  deriving DecidableEq, Repr

/-- The configured profile did not authorize a new capture under this attempt. -/
public inductive Refusal where
  | unknownProfile
  /-- The caller's expected binding differs from the configured profile. -/
  | bindingMismatch
  /-- The attempt already has another binding in the journal. -/
  | bindingConflict
  deriving DecidableEq, Repr

public abbrev CaptureResult := Except Capture.Error (Capture.Result (Except Iets.RunError Unit))

/-- The fixed profile inventory and its local capture tasks. -/
public structure Service where
  private mk ::
  private profiles : Std.HashMap String Profile
  private executable : String
  private journal : Store ByteArray ByteArray ByteArray
  private active : Std.Mutex (Array (Task Unit))
  private observeCapture : Attempt → CaptureResult → BaseIO Unit

/-- Profile keys are opaque UTF-8 text with a small fixed wire bound. -/
public def validKey (key : String) : Bool :=
  !key.trimAscii.isEmpty && key.utf8ByteSize ≤ 256

/-- Build a worker with one immutable profile per key. The observer receives
capture outcomes separately from the begin observation. -/
public def openService (journal : Store ByteArray ByteArray ByteArray) (executable : String)
    (profiles : Array Profile)
    (observeCapture : Attempt → CaptureResult → BaseIO Unit := fun _ _ => pure ()) : IO Service := do
  unless (System.FilePath.mk executable).isAbsolute do
    throw (IO.userError "evaluation profile worker requires an absolute Iets executable path")
  let mut byKey : Std.HashMap String Profile := {}
  for profile in profiles do
    unless validKey profile.key && !profile.source.trimAscii.isEmpty && !profile.source.startsWith "-" do
      throw (IO.userError "invalid evaluation profile key or source")
    if byKey.contains profile.key then
      throw (IO.userError s!"duplicate evaluation profile {repr profile.key}")
    byKey := byKey.insert profile.key profile
  return ⟨byKey, executable, journal, ← Std.Mutex.new #[], observeCapture⟩

/-- Check any expected binding against the configured profile before touching
the journal, then wait for the capture task's authoritative begin reply. Capture starts a
producer only upon `.created`. An exact prior begin supplies no evidence that
the producer started or that it remains alive. An I/O error leaves the effect of
begin uncertain. A new attempt identity is required to replace an abandoned run. -/
public def Service.start (service : Service) (request : Request)
    (expectedBinding : Option ByteArray := none) : IO (Except Refusal Admission) := do
  let some profile := service.profiles[request.profile]? | return .error .unknownProfile
  let binding := profile.binding service.executable
  if expectedBinding.any (· != binding) then return .error .bindingMismatch
  let began ← IO.Promise.new (α := Except IO.Error BeginResult)
  let journal := { service.journal with begin := fun attempt binding => do
    let result ← (service.journal.begin attempt binding).toBaseIO
    began.resolve result
    EIO.ofExcept result }
  let task ← BaseIO.asTask (prio := .dedicated) do
    let result ← IetsJournal.capture journal request.attempt binding
      service.executable (profile.evaluationArgs.push profile.source)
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
