module

public import HydraEvaluation.Usage.Execution
public import HydraMetering.PhaseSampler
public import HydraMetering.PhaseAccounting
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

private def metrics (p : Point) := (p.runningUsec, p.cpuUsec, p.runnableMilli, p.memoryBytes)

private theorem metrics_eq {p q : Point} (eq : metrics p = metrics q) : p = q := by
  cases p
  cases q
  simp [metrics] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  rfl

-- Replay the same interval function as the collector. A missing CPU
-- increment and a measured zero have distinct projections.
private def replay (previous : Reading) : List Reading → List Point → Bool
  | [], [] => true
  | next :: rest, point :: points =>
    if (PhaseSampler.interval previous next).map metrics = some (metrics point) then
      replay next rest points
    else false
  | _, _ => false

private theorem replay_chain {first : Reading} {tail : List Reading} {points : List Point}
    (ok : replay first tail points) : ∃ last, PhaseAccounting.Chain first tail points last := by
  induction tail generalizing first points with
  | nil =>
    cases points with
    | nil => exact ⟨_, .nil _⟩
    | cons => contradiction
  | cons next tail ih =>
    cases points with
    | nil => contradiction
    | cons point points =>
      simp only [replay] at ok
      split at ok
      · rename_i step
        obtain ⟨last, chain⟩ := ih ok
        refine ⟨last, .cons ?_ chain⟩
        cases h : PhaseSampler.interval first next <;> rw [h] at step
        · contradiction
        exact congrArg some (metrics_eq (Option.some.inj step))
      · contradiction

/-- Verify the complete profile and offset against a nonempty interval
prefix. This checks attribution and arithmetic independently of publication. -/
public def Target.accepts (target : Target) (recording : Recording) (readings : List Reading) : Bool :=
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

variable {target : Target} {recording : Recording} {readings : List Reading}

/-- A checked profile contains consecutive intervals on one meter. The
marker locates both endpoints, including the unmeasured leading offset. -/
public theorem Target.intervals (ok : target.accepts recording readings) :
    ∃ first tail last, readings = first :: tail ∧ tail ≠ [] ∧
      PhaseAccounting.Chain first tail recording.profile.points.toList last ∧
      first.clockUsec = target.startedUsec + recording.offsetUsec ∧
      target.startedUsec + recording.offsetUsec +
        (recording.profile.points.toList.map Point.runningUsec).sum = last.clockUsec ∧
      ∀ r ∈ readings, r.incarnation = target.incarnation := by
  cases readings with
  | nil => contradiction
  | cons first tail =>
    simp only [Target.accepts, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨_, _, _, _, _, _, _, _, _, offset⟩, ne⟩, same⟩, checked⟩ := ok
    obtain ⟨last, chain⟩ := replay_chain checked
    exact ⟨first, tail, last, rfl, ne, chain, offset, offset ▸ chain.elapsed, same⟩

/-- A recording is for this evaluation and workload, with the same meter
and reference event as the independently supplied target. -/
public theorem Target.identity (ok : target.accepts recording readings) :
    let p := recording.profile
    p.execution = (source target.execution target.incarnation target.worker target.workKey
      target.scope .elapsed (pure none)).execution ∧ p.kind = .evaluation ∧
      p.citation.worker = target.worker ∧ p.citation.key = target.workKey ∧
      p.citation.build = target.incarnation ∧ p.scope = some target.scope ∧
      p.clock = some .elapsed ∧ recording.reference = .postSpawn := by
  cases readings with
  | nil => contradiction
  | cons first tail =>
    simp only [Target.accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨a, b, c, d, e, f, g, h, _⟩ := ok.1.1.1.2
    exact ⟨a, b, c, d, e, f, g, h⟩

/-- Physical evidence over the history of a worker, including replacements.
The marker and each returned observation have independent provenance. -/
public structure Provider (Launch : Type) where
  /-- This physical launch produced the execution's start marker. -/
  started : Launch → Usage.Execution → Nat → Prop
  /-- This launch owns the worker, scope and incarnation combination. -/
  owns : Launch → String → Scope → String → Prop
  /-- The reading came from this physical launch's meter. -/
  measured : Launch → Reading → Prop
  /-- A worker, scope and incarnation combination identifies one launch. -/
  unique : ∀ {x y worker scope incarnation},
    owns x worker scope incarnation → owns y worker scope incarnation → x = y

/-- Each reading has a producer. The same physical start need not be
assumed for the readings, even when they came from different observers. -/
public def Provider.evidence {Launch : Type} (provider : Provider Launch)
    (target : Target) (readings : List Reading) : Prop :=
  (∃ x, provider.started x target.execution target.startedUsec ∧
    provider.owns x target.worker target.scope target.incarnation) ∧
  ∀ r ∈ readings, ∃ y, provider.measured y r ∧ provider.owns y target.worker target.scope r.incarnation

/-- Every endpoint of every retained interval belongs to the one marked
physical launch. A retry with the same meter cannot select another launch. -/
public theorem Provider.attached {Launch : Type} {provider : Provider Launch}
    (checked : target.accepts recording readings) (origin : provider.evidence target readings) :
    ∃ x, provider.started x target.execution target.startedUsec ∧
      provider.owns x target.worker target.scope target.incarnation ∧
      (∀ r ∈ readings, provider.measured x r) ∧
      ∀ y, provider.owns y target.worker target.scope target.incarnation → y = x := by
  obtain ⟨⟨x, start, owns⟩, samples⟩ := origin
  obtain ⟨_, _, _, _, _, _, _, _, same⟩ := Target.intervals checked
  refine ⟨x, start, owns, ?_, fun _ other => provider.unique other owns⟩
  intro r mem
  obtain ⟨y, measured, meter⟩ := samples r mem
  rw [same r mem] at meter
  exact provider.unique meter owns ▸ measured

end Hydra.Evaluator.PhaseTelemetry
