module

public import HydraPlacementLaws.Planning.Binding
public import HydraQueueNix.Planning.WorkerLocality
public import HydraQueue.Planning.WorkerLocality.Config
public import HydraQueue.Planning.WorkerLocality.Observation
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraPlanning.Planning
public import HydraPlanning.Locality
public import HydraPlanningLaws.Forecast.Locality.Coverage
public import HydraCompletionApi.Reserved
public import HydraFoundationProof.WP
public import HydraQueueNixLaws.DurableQueue.RealizationEligibility
import all HydraQueueNix.Planning.WorkerLocality
import all HydraPlanning.Planning
import all HydraPlanning.Locality
import all HydraPlanning.PhaseAdvice
import Std.Data.HashMap.Lemmas

/-! Locality probe observations, finish specification, and additive replanning traces.
A changed worker placement requires the two actual planner calls and
a complete set of observed estimates on one capture. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.GrantProposal (Call)
open Hydra.WP Std.WP

/-- A successful observation of exactly one captured call with the
provisioned route and the scope expected for that worker. -/
public def Observed (offers : Capture) (policy : Policy) (observe : Observe)
    (deadline : Nat) (choice : Snapshot.Selection) (bytes : Nat) : Prop :=
  ∃ target : Target offers policy, choice = target.choice ∧
    ∃ s t : World, observe target.route target.scope target.grant.val deadline s = .ok (some bytes) t

section
set_option experimental.vcgen true

/-- No absent response contributes even a zero to the placement score.
Each reported amount came from an observer invocation for that precise
capture, descriptor, claimant and scope under the same deadline. -/
private theorem collect_observed {offers : Capture} {policy : Policy} (clock : IO Nat)
    (observe : Observe) (deadline last : Nat) (batch : List (Target offers policy))
    (s t : World) {cut : Nat} {estimate : Std.HashMap Snapshot.Selection Nat}
    (ok : collect clock observe deadline last batch s = .ok (some (cut, estimate)) t)
    {choice : Snapshot.Selection} {bytes : Nat} (hit : estimate[choice]? = some bytes) :
    Observed offers policy observe deadline choice bytes := by
  induction batch generalizing last s cut estimate with
  | nil =>
    rw [collect] at ok
    obtain ⟨hEq, rfl⟩ := EIO.pure_ok ok
    cases hEq
    simp at hit
  | cons target rest ih =>
    apply Triple.of_ok ok
    rw [collect]
    vcgen
    all_goals subst_vars
    all_goals try grind
    · cases ‹some _ = some (cut, estimate)›
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, eq_comm (a := target.choice)] at hit
      split at hit
      · cases hit
        exact ⟨target, by assumption, _, _, by assumption⟩
      · exact ih _ _ (by assumption) hit

private theorem probe_observed {offers : Capture} {policy : Policy} (clock : IO Nat)
    (observe : Observe) (deadline last : Nat) (batch : List (Target offers policy))
    (s t : World) {cut : Nat} {estimate : Locality.Estimate}
    (ok : probe clock observe deadline last batch s = .ok (some (cut, estimate)) t)
    {choice : Snapshot.Selection} {bytes : Nat} (hit : estimate choice = some bytes) :
    Observed offers policy observe deadline choice bytes := by
  rw [probe, EIO.map_ok_iff] at ok
  obtain ⟨rows, collected, result⟩ := ok
  obtain ⟨⟨_, _⟩, rfl, same⟩ := Option.map_eq_some_iff.mp result
  cases same
  exact collect_observed _ _ _ _ _ _ _ collected hit

end

variable {clock : IO Nat} {config : Config} {policy : Policy} {observe : Observe}
  {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Snapshot.Plan)} {offers : Capture}
  {incumbent result : Snapshot.Plan} {s t : World}

/-- Every estimate hit refers to a successful observation of that exact
hard offer. The comparison covers even alternatives in neither plan. -/
@[expose] public def Improvement (offers : Capture) (policy : Policy) (observe : Observe)
    (deadline : Nat) (estimate : Locality.Estimate) (incumbent result : Snapshot.Plan) : Prop :=
  (∀ choice bytes, estimate choice = some bytes →
    Observed offers policy observe deadline choice bytes) ∧
  (∀ chosen ∈ incumbent.selected,
    ∃ request, offers.snapshot.requests.find? (·.id == chosen.requestId) = some request ∧
      ∀ offer ∈ request.alternatives,
        ∃ bytes, estimate ⟨request.id, request.kind, offer⟩ = some bytes) ∧
  result.selected.map Snapshot.Selection.requestId =
    incumbent.selected.map Snapshot.Selection.requestId ∧
  offers.snapshot.validate result = .ok () ∧
  ∃ old new, incumbent.selected.toList.mapM estimate = some old ∧
    result.selected.toList.mapM estimate = some new ∧ new.sum < old.sum

/-- The second planner invocation lies between a complete probe and the
last lineage check. The result uses this exact answer and estimate table. -/
@[expose] public def Compared (clock : IO Nat) (config : Config) (policy : Policy)
    (observe : Observe) (authority : LedgerLineage)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) (offers : Capture)
    (incumbent result : Snapshot.Plan) (s t : World) : Prop :=
  ∃ start batch last estimate grid comparison projected before plan after a b c d e f,
    let deadline := start + config.timeoutMs
    clock s = .ok start a ∧ authority.verify a = .ok () b ∧
    probe clock observe deadline start (offers := offers) (policy := policy) batch b =
      .ok (some (last, estimate)) c ∧
    Locality.forecast estimate incumbent = some grid ∧
    ∃ prepared : PhaseAdvice.prepare offers.snapshot incumbent grid = .ok comparison,
      comparison.projection = some projected ∧
      clock c = .ok before d ∧ planner projected d = .ok (.ok plan) e ∧
      authority.verify e = .ok () f ∧ clock f = .ok after t ∧
      start ≤ before ∧ last ≤ before ∧ before ≤ after ∧ after < deadline ∧
      projected.validate plan = .ok () ∧
      result = (finish estimate comparison ⟨grid, prepared⟩ (some plan)
        start before after deadline).result.1 ∧
      Improvement offers policy observe deadline estimate incumbent result

private theorem compared {authority : LedgerLineage}
    {advice : PhaseAdvice.Advice offers.snapshot incumbent}
    {decide : Array (Target offers policy) → Locality.Estimate → Nat → Nat →
      PhaseAdvice.Advice offers.snapshot incumbent → IO (PhaseAdvice.Advice offers.snapshot incumbent)}
    (ok : comparePlacement clock config policy observe authority planner offers incumbent decide s =
      .ok advice t)
    (kept : ∀ batch estimate after deadline proposal u,
      decide batch estimate after deadline proposal u = .ok advice t → advice = proposal)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ u, Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      ∃ start batch estimate after a,
        clock s = .ok start a ∧ start ≤ after ∧ after < start + config.timeoutMs ∧
        targets config policy offers incumbent = some batch ∧
        (∃ b c last, authority.verify a = .ok () b ∧
          probe clock observe (start + config.timeoutMs) start batch.toList b =
            .ok (some (last, estimate)) c) ∧
        Improvement offers policy observe (start + config.timeoutMs) estimate incumbent advice.result.1 ∧
        decide batch estimate after (start + config.timeoutMs) advice u = .ok advice t := by
  apply Triple.of_ok ok
  unfold comparePlacement
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind [PhaseAdvice.Advice.unavailable_plan])
  subst_vars
  have unchanged := kept _ _ _ _ _ _ ‹decide _ _ _ _ _ _ = EST.Out.ok _ _›
  cases unchanged
  unfold finish at changed
  split at changed
  case isFalse => exact absurd PhaseAdvice.Advice.unavailable_plan changed
  rename_i window
  let estimate := ‹Locality.Estimate›
  have prepared := ‹PhaseAdvice.prepare offers.snapshot incumbent _ = .ok _›
  obtain ⟨plan, rfl, admissible, _⟩ :=
    PhaseAdvice.Advice.compared_changed prepared ‹_› (Locality.prefer_changed changed)
  obtain ⟨same, hard, costs⟩ := Locality.prefer_spec _ (.compared _ ⟨_, prepared⟩ (some plan)) valid
  obtain ⟨old, new, was, now, less⟩ := costs changed
  obtain ⟨xs, prior, rfl⟩ := Locality.total_sum was
  obtain ⟨ys, next, rfl⟩ := Locality.total_sum now
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  have improvement : Improvement offers policy observe (start + config.timeoutMs) estimate incumbent
      (finish estimate _ ⟨_, prepared⟩ (some plan) start before after (start + config.timeoutMs)).result.1 := by
    rw [finish, ite_eq_left window]
    exact ⟨fun _ _ => probe_observed _ _ _ _ _ _ _ ‹probe _ _ _ _ _ _ = EST.Out.ok (some _) _›,
      fun _ => Locality.coverage ‹_› prepared ‹_›, same, hard, xs, ys, prior, next, less⟩
  obtain ⟨early, ordered, late⟩ := window
  exact ⟨_, ⟨start, _, _, _, _, _, _, before, plan, after, _, _, _, _, _, _,
      ‹clock s = EST.Out.ok start _›, by assumption, by assumption, by assumption, by assumption,
      by assumption, ‹clock _ = EST.Out.ok before _›, by assumption, by assumption,
      ‹clock _ = EST.Out.ok after _›, early, by grind, ordered, late, admissible, rfl, improvement⟩,
    start, _, _, after, _, ‹clock s = EST.Out.ok start _›, Nat.le_trans early ordered, late, by assumption,
    ⟨_, _, _, by assumption, ‹probe _ _ _ _ _ _ = EST.Out.ok (some _) _›⟩, improvement, by assumption⟩

/-- A changed `attempt` result necessarily had a lineage authority and ran `compare`. -/
public theorem attempt_changed {config : Config} {policy : Policy}
    {lineage : Option LedgerLineage}
    {compare : LedgerLineage → (offers : Capture) → (incumbent : Snapshot.Plan) →
      IO (PhaseAdvice.Advice offers.snapshot incumbent)}
    {offers : Capture} {incumbent : Snapshot.Plan}
    {advice : PhaseAdvice.Advice offers.snapshot incumbent} {s t : World}
    (ok : attempt config policy lineage compare offers incumbent s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority, lineage = some authority ∧
      compare authority offers incumbent s = .ok advice t := by
  apply Triple.of_ok ok; unfold attempt
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind [PhaseAdvice.Advice.result, PhaseAdvice.Advice.unavailable_plan])
  subst_vars; exact ⟨_, rfl, ‹compare _ offers incumbent s = EST.Out.ok _ _›⟩

/-- A changed refinement always has an authority and an actual completed
second solve. An exception cannot supply this evidence. -/
public theorem refine_changed {advice : PhaseAdvice.Advice offers.snapshot incumbent}
    (ok : refine clock config policy observe lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority, lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s t := by
  obtain ⟨authority, pin, run⟩ := attempt_changed ok changed
  obtain ⟨_, trace, _, _, _, _, _, _, _, _, _, _, _, endAt⟩ :=
    compared (decide := fun _ _ _ _ a => pure a) run
      (by intros; rename_i hp; rw [EIO.pure_eq] at hp; cases hp; rfl) valid changed
  rw [EIO.pure_eq] at endAt; cases endAt
  exact ⟨authority, pin, trace⟩

/-- Each hard offer in reply order retained its original local call. -/
@[expose] public def Bound (offers : Capture) (result : Snapshot.Plan)
    (calls : Array (Hydra.GrantProposal.Call UInt64 UInt64 String)) : Prop :=
  Planning.Bound offers result calls

/-- For an actual successful queue invocation, the returned calls are
bound in plan order. Either this is the first plan, or the same planner
answered a strictly improving comparison on those captured offers. -/
public theorem candidates_trace {watch : Option (Observer UInt64 UInt64 String String)}
    {calls : Array (Hydra.GrantProposal.Call UInt64 UInt64 String)}
    (ok : (candidates offers planner watch
      (some (refine clock config policy observe lineage pool planner)) s).val = .ok calls) :
    let first := if watch.isSome then (IO.monoMsNow s).state else s
    ∃ incumbent result u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧ Bound offers result calls ∧
      (result = incumbent ∨ ∃ authority t, lineage = some authority ∧
        Compared clock config policy observe authority planner offers incumbent result u t) := by
  intro first
  obtain ⟨incumbent, result, u, solved, valid, _, bound, _, advice, _, compared, samePlan⟩ :=
    candidates_bound ok
  refine ⟨incumbent, result, u, solved, valid, bound, ?_⟩
  rw [← samePlan]
  by_cases same : advice.result.1 = incumbent
  · exact .inl same
  obtain ⟨authority, pin, trace⟩ := refine_changed compared valid same
  exact .inr ⟨authority, _, pin, trace⟩

end Hydra.Controller.Planning.WorkerLocality
