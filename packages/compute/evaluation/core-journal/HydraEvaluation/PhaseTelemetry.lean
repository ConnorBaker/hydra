module

public import HydraEvaluation.Usage.Execution
public import HydraMetering.PhaseSampler
public import HydraMetering.PhaseRecording

/-! Attribute a provider's live readings to an evaluation execution. The
provider owns the attachment to the incarnation and the meter scope. A
finished execution's CPU total and memory peak supply no phase intervals. -/

namespace Hydra.Evaluator.PhaseTelemetry

open Hydra.Usage.PhaseProfile (Clock Scope)
open Hydra.Usage.PhaseSampler (Reading Source)

/-- Bind the journal authority, invocation, attempt number and physical start
before collecting any samples. The meter incarnation identifies this
attachment independently of the evaluator's execution identifier. -/
public def source (execution : Usage.Execution) (incarnation worker workKey : String)
    (scope : Scope) (clock : Clock) (read : IO (Option Reading)) : Source where
  kind := .evaluation
  execution := ⟨execution.authority,
    s!"{execution.attempt.invocation}/{execution.attempt.number}", execution.id⟩
  incarnation
  worker
  workKey
  scope
  clock
  read

open Hydra.Usage
open Hydra.Usage.PhaseProfile (Point)
open Hydra.Usage.PhaseRecording (Recording)

/-- A marker and independently selected meter on the same worker. The
provider must preserve incarnation identity across observer replacement. -/
public structure Target where
  /-- Evaluation execution identified by the start marker. -/
  execution : Usage.Execution
  /-- Provider identity that distinguishes physical launches on this scope. -/
  incarnation : String
  /-- Worker that owns the metered execution. -/
  worker : String
  /-- Work classification used by the phase profile. -/
  workKey : String
  /-- Meter scope selected independently of the recorded samples. -/
  scope : Scope
  /-- Start marker on the meter's clock, in microseconds. -/
  startedUsec : Nat

@[expose] public def metrics (p : Point) := (p.runningUsec, p.cpuUsec, p.runnableMilli, p.memoryBytes)

-- Replay the same interval function as the collector. A missing CPU
-- increment and a measured zero have distinct projections.
@[expose] public def replay (previous : Reading) : List Reading → List Point → Bool
  | [], [] => true
  | next :: rest, point :: points =>
    if (PhaseSampler.interval previous next).map metrics = some (metrics point) then
      replay next rest points
    else false
  | _, _ => false

/-- Verify the complete profile and offset against a nonempty interval
prefix. This checks attribution and arithmetic independently of publication. -/
@[expose] public def Target.accepts (target : Target) (recording : Recording) (readings : List Reading) : Bool :=
  match readings with
  | [] => false
  | first :: tail =>
    let p := recording.profile
    let expected := source target.execution target.incarnation target.worker target.workKey
      target.scope .elapsed (pure none)
    recording.validate.isOk &&
    decide (p.execution = expected.execution ∧ p.kind = .evaluation ∧
      p.citation.worker = target.worker ∧ p.citation.key = target.workKey ∧
      p.citation.build = target.incarnation ∧ p.scope = some target.scope ∧
      p.clock = some .elapsed ∧ recording.reference = .postSpawn ∧
      first.clockUsec = target.startedUsec + recording.offsetUsec) &&
    !tail.isEmpty && readings.all (·.incarnation == target.incarnation) &&
    replay first tail p.points.toList

end Hydra.Evaluator.PhaseTelemetry
