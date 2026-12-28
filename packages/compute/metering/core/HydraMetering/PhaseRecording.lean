module

public import HydraMetering.PhaseSampler

/-! Which historical measurement can a caller align to a proposed placement?
The caller supplies an independent target and chooses one citation. The
producer supplies the event from which it measured the first reading. -/

namespace Hydra.Usage.PhaseRecording

open Lean PhaseProfile

/-- A placement and a recording must measure from the same event. -/
public inductive Reference where
  /-- Launch of the measured work. -/
  | launch
  /-- A producer marker observed after successful spawn. -/
  | postSpawn
  deriving DecidableEq, Repr, ToJson

public instance : FromJson Reference where
  fromJson?
    | .str "launch" => .ok .launch
    | .str "postSpawn" => .ok .postSpawn
    | _ => .error "expected reference launch or postSpawn"

public section
deriving instance ToJson for PhaseSampler.Stop
end

public instance : FromJson PhaseSampler.Stop where
  fromJson?
    | .str "sampleLimit" => .ok .sampleLimit
    | .str "sourceUnavailable" => .ok .sourceUnavailable
    | .str "clockStalled" => .ok .clockStalled
    | _ => .error "expected stop reason sampleLimit, sourceUnavailable or clockStalled"

/-- One observed prefix. The offset locates the first reading, before the
first interval. No stop reason establishes resource release. -/
public structure Recording where
  /-- Attributed intervals and their measurement contract. -/
  profile : RetainedProfile
  /-- Event on this occurrence from which the observer measures time. -/
  reference : Reference
  /-- Elapsed microseconds from the event to the first reading. -/
  offsetUsec : Nat
  /-- Why the observer stopped collecting intervals. -/
  stopped : PhaseSampler.Stop
  deriving ToJson

/-- Record an elapsed-clock source against an event on the same monotonic
clock. The provider binds the event to this incarnation. A reading before
the event ends collection. No interval means no recording, and elapsed
time up to the first reading carries no measured charge. -/
public def collectFrom (source : PhaseSampler.Source) (reference : Reference)
    (eventUsec limit : Nat) (wait : IO Unit) : IO (Option Recording) := do
  unless source.clock = .elapsed do return none
  let offset ← IO.mkRef (none : Option Nat)
  let read := do
    let some reading ← source.read | return none
    if reading.clockUsec < eventUsec then return none
    if (← offset.get).isNone then offset.set (some (reading.clockUsec - eventUsec))
    return some reading
  let captured ← PhaseSampler.collect { source with read } limit wait
  let some profile := captured.profile | return none
  let some delay ← offset.get | return none
  return some ⟨profile, reference, delay, captured.stopped⟩

/-- Require explicit attribution in this format. A bare legacy profile has
neither a known reference event nor a guaranteed work kind. -/
public instance : FromJson Recording where
  fromJson? json := do
    let obj ← json.getObj?
    let some raw := obj.get? "profile" | throw "property not found: profile"
    let rawObj ← raw.getObj?
    unless rawObj.contains "kind" do throw "property not found: kind"
    return {
      profile := ← fromJson? raw
      reference := ← json.getObjValAs? Reference "reference"
      offsetUsec := ← json.getObjValAs? Nat "offsetUsec"
      stopped := ← json.getObjValAs? PhaseSampler.Stop "stopped"
    }

/-- Require consecutive positive durations on an attributed elapsed clock.
The projector checks the meter population and basis against each metric. -/
public def Recording.validate (recording : Recording) : Except String Unit := do
  let profile := recording.profile
  profile.validate
  unless profile.clock = some .elapsed do throw "recording requires an elapsed clock"
  if profile.scope.isNone then throw "recording requires a measurement scope"
  if profile.points.isEmpty || profile.points.any (·.runningUsec == 0) then
    throw "recording requires one or more positive intervals"

/-- The requested worker, workload class and kind come from the target offer.
The citation and execution identify the chosen historical occurrence. -/
public structure Selection where
  /-- Worker proposed for the target workload. -/
  worker : String
  /-- Target class under the caller's workload comparison policy. -/
  workKey : String
  /-- Kind of work proposed for this placement. -/
  kind : Kind
  /-- Exact historical citation requested by the caller. -/
  profile : Citation
  /-- Expected historical occurrence under the source authority. -/
  execution : Execution
  /-- Event located on the proposed placement's grid. -/
  reference : Reference
  /-- Inclusive maximum age of the recording at the planning cut. -/
  maxAgeMs : Nat
  deriving FromJson, ToJson

/-- Compare recording completion time to a planning cut on the same wall
clock. Reading age, history acquisition and trusted attribution require
separate evidence from the caller. -/
public def Selection.check (selection : Selection) (recording : Recording)
    (cutMs : Nat) : Except String Unit := do
  recording.validate
  let profile := recording.profile
  unless profile.citation = selection.profile do throw "recording citation mismatch"
  unless profile.execution = selection.execution do throw "recording execution mismatch"
  unless profile.citation.worker = selection.worker do throw "recording worker mismatch"
  unless profile.citation.key = selection.workKey do throw "recording workload mismatch"
  unless profile.kind = selection.kind do throw "recording kind mismatch"
  unless recording.reference = selection.reference do throw "recording reference mismatch"
  let recorded := profile.citation.recordedAtMs
  if recorded > cutMs then throw "recording follows planning cut"
  if cutMs - recorded > selection.maxAgeMs then throw "recording exceeds maximum age"

/-- The executable check accepts exactly the requested recording and target
on the closed interval from recording completion to expiry. -/
public theorem Selection.check_ok_iff (s : Selection) (r : Recording) (cutMs : Nat) :
    s.check r cutMs = .ok () ↔
      r.validate = .ok () ∧ r.profile.citation = s.profile ∧
      r.profile.execution = s.execution ∧ r.profile.citation.worker = s.worker ∧
      r.profile.citation.key = s.workKey ∧ r.profile.kind = s.kind ∧
      r.reference = s.reference ∧ r.profile.citation.recordedAtMs ≤ cutMs ∧
      cutMs ≤ r.profile.citation.recordedAtMs + s.maxAgeMs := by
  cases h : r.validate <;>
    simp [Selection.check, h, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  repeat' split
  all_goals simp_all <;> omega

/-- All occurrences in a single observation, grouped before any validation.
Build once on first selection, not for rejected grids or empty offer sets. -/
public structure History where
  private mk ::
  private rows : Thunk (Std.HashMap Citation (List Recording))

public def byCitation (rows : Array Recording) : History :=
  ⟨Thunk.mk fun _ => rows.toList.groupByKey (·.profile.citation)⟩

/-- Reject ambiguous citations even if only one candidate passes the checks. -/
public def Selection.select (selection : Selection) (history : History)
    (cutMs : Nat) : Except String Recording := do
  match history.rows.get[selection.profile]?.getD [] with
  | [recording] =>
    selection.check recording cutMs
    return recording
  | [] => throw "recording citation missing"
  | _ => throw "recording citation ambiguous"

end Hydra.Usage.PhaseRecording
