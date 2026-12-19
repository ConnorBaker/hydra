module

public import HydraEvaluationLinux.ManagedIets.Telemetry
public import HydraEvaluationLaws.PhaseTelemetry
public import HydraMeteringLaws.PhaseAccounting
public import HydraMeteringLinuxLaws.SystemdTelemetry
import all HydraEvaluationLinux.ManagedIets.Telemetry

namespace Hydra.Evaluator.ManagedIets.Telemetry

open Lean Hydra.Usage

/-- A single marker cannot label two different execution identities, even
if the unit name and manager invocation are reused. -/
public theorem readMarker_unique {x y : Usage.Execution} {wire a b}
    (left : readMarker x wire = some a) (right : readMarker y wire = some b) :
    x = y ∧ a = b := by
  unfold readMarker at left right
  cases h : (Json.parse wire >>= fromJson? (α := Started)).toOption <;>
    rw [h] at left right <;> simp only [Option.bind, Bind.bind] at left right
  · contradiction
  split at left <;> try contradiction
  split at right <;> try contradiction
  rename_i hx hy
  exact ⟨hx.1.symm.trans hy.1, Option.some.inj (left.symm.trans right)⟩

/-- One post-spawn marker cannot certify distinct attributed inputs. -/
public theorem source_unique {wire : String} {a b : ByteArray}
    (first : matchesSource wire a) (second : matchesSource wire b) : a = b := by
  simp only [matchesSource, decide_eq_true_eq] at first second
  apply ByteArray.ext
  simpa [Function.comp_def] using congrArg (Array.map UInt8.ofNat) (Option.some.inj (first.symm.trans second))

/-- Two observers accepted by the same binding and start marker agree on
the journal execution and meter even if neither produced an interval. -/
public theorem retry_binding {saved first later a b x y start stop}
    {p q : SystemdTelemetry.Attachment}
    (original : acceptsBinding saved first a p)
    (retry : acceptsBinding saved later b q)
    (left : readMarker x first = some start) (right : readMarker y later = some stop) :
    x = y ∧ start = stop ∧ a.cgroupRoot = b.cgroupRoot ∧
    a.profile = b.profile ∧ a.worker = b.worker ∧ a.workKey = b.workKey ∧
    p.unit = q.unit ∧ p.invocation = q.invocation ∧ p.cgroup = q.cgroup ∧ p.epoch = q.epoch := by
  simp only [acceptsBinding, decide_eq_true_eq] at original retry
  have same := Option.some.inj (original.1.symm.trans retry.1)
  simp only [binding, Binding.mk.injEq] at same
  obtain ⟨rfl, root, profile, worker, key, unit, invocation, group, epoch⟩ := same
  obtain ⟨execution, started⟩ := readMarker_unique left right
  exact ⟨execution, started, congrArg System.FilePath.mk root, profile, worker, key,
    unit, invocation, congrArg System.FilePath.mk group, epoch⟩

public theorem checked_binding {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings)) :
    readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
    (envelope.getObjValAs? String "unit").toOption = some (commandUnit target.execution.id) ∧
    (fromJson? (α := PhaseRecording.Recording) envelope).toOption = some recording ∧
    target.accepts recording readings := by
  simp only [checked, Bind.bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, parsed, _, unit, _, _, _, _, ok⟩ := ok
  split at ok
  · rename_i validated
    cases ok
    exact ⟨validated.1, validated.2.1 ▸ unit, parsed, validated.2.2⟩
  · contradiction

/-- Two readers accepting the same envelope for a fixed cgroup path
agree on its epoch, including whether the optional observation was made. -/
public theorem checked_epoch {x y : SystemdTelemetry.Attachment}
    {a b : PhaseTelemetry.Target} {first later envelope ra rb xs ys}
    (original : checked a first envelope = some (ra, xs))
    (reopened : checked b later envelope = some (rb, ys))
    (left : a.scope = x.scope) (right : b.scope = y.scope)
    (path : x.cgroup = y.cgroup) : x.epoch = y.epoch := by
  obtain ⟨_, _, parsed, valid⟩ := checked_binding original
  obtain ⟨_, _, again, accepted⟩ := checked_binding reopened
  obtain rfl := Option.some.inj (parsed.symm.trans again)
  obtain ⟨_, _, _, _, _, before, _⟩ := PhaseTelemetry.Target.identity valid
  obtain ⟨_, _, _, _, _, after, _⟩ := PhaseTelemetry.Target.identity accepted
  rw [left] at before
  rw [right] at after
  exact SystemdTelemetry.Attachment.epoch_eq path (Option.some.inj (before.symm.trans after))

/-- An independently attributed recording and each of its measured CPU
increments belong to one physical launch, even under a replacement observer.
A CPU total requires a complete series of known nondecreasing counters. -/
public theorem attached {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    {target : PhaseTelemetry.Target} {wire envelope recording readings}
    (ok : checked target wire envelope = some (recording, readings))
    (origin : provider.evidence target readings) :
    readMarker target.execution wire = some (target.incarnation, target.startedUsec) ∧
    (envelope.getObjValAs? String "unit").toOption = some (commandUnit target.execution.id) ∧
    ∃ launch first tail last,
      provider.started launch target.execution target.startedUsec ∧
      provider.owns launch target.worker target.scope target.incarnation ∧
      (∀ r ∈ readings, provider.measured launch r) ∧
      (∀ y, provider.owns y target.worker target.scope target.incarnation → y = launch) ∧
      readings = first :: tail ∧
      PhaseAccounting.Chain first tail recording.profile.points.toList last ∧
      ∀ n, PhaseAccounting.cpuTotal recording.profile.points.toList = some n ↔
        recording.profile.points.toList ≠ [] ∧ (first :: tail).IsChain PhaseAccounting.Advances ∧
        ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) := by
  obtain ⟨binding, unit, _, verified⟩ := checked_binding ok
  obtain ⟨x, started, owner, samples, unique⟩ := PhaseTelemetry.Provider.attached verified origin
  obtain ⟨first, tail, last, rows, _, chain, _⟩ := PhaseTelemetry.Target.intervals verified
  exact ⟨binding, unit, x, first, tail, last, started, owner, samples, unique, rows, chain, chain.cpu_exact⟩

/-- Rereading the same private marker after replacing the observer preserves
physical ownership when worker and meter scope are unchanged. The two
prefixes can overlap and their sums require reconciliation. -/
public theorem reread {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    {a b : PhaseTelemetry.Target} {wire left right ra rb xs ys}
    (first : checked a wire left = some (ra, xs)) (later : checked b wire right = some (rb, ys))
    (worker : a.worker = b.worker) (scope : a.scope = b.scope)
    (before : provider.evidence a xs) (after : provider.evidence b ys) :
    a.execution = b.execution ∧ a.startedUsec = b.startedUsec ∧
    ∃ launch, provider.started launch a.execution a.startedUsec ∧
      ∀ r ∈ xs ++ ys, provider.measured launch r := by
  obtain ⟨ea, _, _, va⟩ := checked_binding first
  obtain ⟨eb, _, _, vb⟩ := checked_binding later
  obtain ⟨execution, same⟩ := readMarker_unique ea eb
  obtain ⟨incarnation, clock⟩ := Prod.mk.inj same
  obtain ⟨x, started, _, leftSamples, unique⟩ := PhaseTelemetry.Provider.attached va before
  obtain ⟨y, _, owns, rightSamples, _⟩ := PhaseTelemetry.Provider.attached vb after
  rw [← worker, ← scope, ← incarnation] at owns
  obtain rfl := unique y owns
  refine ⟨execution, clock, _, started, ?_⟩
  intro r mem
  exact (List.mem_append.mp mem).elim (leftSamples r) (rightSamples r)

end Hydra.Evaluator.ManagedIets.Telemetry
