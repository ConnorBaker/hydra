module

public import Hydra.Controller.Planning.WorkerLocality
public import Hydra.Scheduler.Locality.Coverage
import all Hydra.Controller.Planning
import all Hydra.Controller.Planning.WorkerLocality
import all Hydra.Scheduler.Locality
import all Hydra.Scheduler.PhaseAdvice
import Hydra.EST
import all Init.System.IO
import all Init.System.ST

/-! A changed worker placement requires the two actual planner calls and
a complete set of observed estimates on one capture. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {clock : IO Nat} {config : Config} {policy : Policy} {observe : Observe}
  {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Snapshot.Plan)} {offers : Capture}
  {incumbent result : Snapshot.Plan} {s t : Token}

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

private theorem accepted {estimate : Locality.Estimate} {grid : PhaseAdvice.Forecast}
    {comparison : PhaseAdvice.Comparison} {projected : Snapshot}
    {reply : Except String Snapshot.Plan} {start before after deadline : Nat}
    (prepared : PhaseAdvice.prepare offers.snapshot incumbent grid = .ok comparison)
    (sent : comparison.projection = some projected)
    (changed : (finish estimate (.compared comparison ⟨grid, prepared⟩ reply.toOption)
      start before after deadline).result.1 ≠ incumbent) :
    ∃ plan, reply = .ok plan ∧ projected.validate plan = .ok () := by
  have same : comparison.incumbent = incumbent := by
    unfold PhaseAdvice.prepare at prepared
    split at prepared <;> cases prepared
    rfl
  suffices keep : PhaseAdvice.finish comparison reply.toOption ≠ comparison.incumbent by
    cases reply with
    | error => exact False.elim (keep (PhaseAdvice.finish_none comparison))
    | ok plan =>
      cases valid : projected.validate plan with
      | error message =>
        exact False.elim (keep (PhaseAdvice.finish_rejected comparison projected plan message sent valid))
      | ok => exact ⟨plan, rfl, valid⟩
  intro rejected
  apply changed
  unfold finish
  split
  · unfold Locality.prefer
    dsimp only
    have eq : (PhaseAdvice.Advice.compared comparison ⟨grid, prepared⟩ reply.toOption).result.1 =
        incumbent := by
      unfold PhaseAdvice.Advice.result
      split
      · rfl
      · exact rejected.trans same
    split
    · rename_i reported
      exact False.elim ((PhaseAdvice.Advice.changed_iff _).mp reported eq)
    · exact eq
  · exact PhaseAdvice.Advice.unavailable_plan

/-- The second planner invocation lies between a complete probe and the
last lineage check. The result uses this exact answer and estimate table. -/
@[expose] public def Compared (clock : IO Nat) (config : Config) (policy : Policy)
    (observe : Observe) (authority : LedgerLineage)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) (offers : Capture)
    (incumbent result : Snapshot.Plan) (s t : Token) : Prop :=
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
      result = (finish estimate (.compared comparison ⟨grid, prepared⟩ (some plan))
        start before after deadline).result.1 ∧
      Improvement offers policy observe deadline estimate incumbent result

private abbrev Returns {α : Type} (act : IO α) (s : Token) (x : α) (t : Token) : Prop :=
  act s = .ok x t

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
  unfold comparePlacement at ok
  obtain ⟨start, a, first, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨_, b, verify, rest⟩ := EST.bind_ok.mp rest
  cases batched : targets config policy offers incumbent <;> rw [batched] at rest
  case none => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  obtain ⟨response, c, probed, rest⟩ := EST.bind_ok.mp rest
  cases response with
  | none => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some answer =>
    obtain ⟨last, estimate⟩ := answer
    dsimp only at rest
    cases built : Locality.forecast estimate incumbent <;> rw [built] at rest
    case none => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    dsimp only at rest
    rename_i grid
    change Returns _ c advice t at rest
    split at rest
    case h_1 => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i comparison prepared
    unfold Returns at rest
    cases sent : comparison.projection <;> rw [sent] at rest
    case none => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    obtain ⟨before, d, timed, rest⟩ := EST.bind_ok.mp rest
    split at rest
    case isFalse => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i timely
    obtain ⟨reply, e, solved, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨_, f, again, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨after, u, final, done⟩ := EST.bind_ok.mp rest
    have unchanged := kept _ _ _ _ _ u done
    subst advice
    obtain ⟨plan, rfl, admissible⟩ := accepted prepared sent changed
    obtain ⟨same, hard, costs⟩ := finish_spec estimate
      (.compared comparison ⟨grid, prepared⟩ (some plan)) start before after
      (start + config.timeoutMs) valid
    obtain ⟨early, ordered, late, old, new, was, now, less⟩ := costs changed
    obtain ⟨xs, prior, rfl⟩ := Locality.total_sum was
    obtain ⟨ys, next, rfl⟩ := Locality.total_sum now
    simp only [Bool.and_eq_true, decide_eq_true_eq] at timely
    have improvement : Improvement offers policy observe (start + config.timeoutMs)
        estimate incumbent (finish estimate (.compared comparison ⟨grid, prepared⟩ (some plan))
          start before after (start + config.timeoutMs)).result.1 :=
      ⟨fun _ _ => probe_observed _ _ _ _ _ _ _ probed,
       fun _ => Locality.coverage built prepared sent, same, hard, xs, ys, prior, next, less⟩
    refine ⟨u, ?_, start, _, estimate, after, a, first, Nat.le_trans early ordered, late,
      rfl, ⟨b, c, last, verify, probed⟩, improvement, done⟩
    exact ⟨start, _, last, estimate, grid, comparison, _, before, plan, after,
      a, b, c, d, e, f, first, verify, probed, built, prepared, sent, timed,
      solved, again, final, early, timely.1, ordered, late, admissible, rfl, improvement⟩

/-- A changed refinement always has an authority and an actual completed
second solve. An exception cannot supply this evidence. -/
public theorem refine_changed {advice : PhaseAdvice.Advice offers.snapshot incumbent}
    (ok : refine clock config policy observe lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority, lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s t := by
  unfold refine attempt at ok
  split at ok
  · cases ok
    exact False.elim (changed (by simp [PhaseAdvice.Advice.result]))
  split at ok
  case isFalse => cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  split at ok
  case isTrue => cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  cases lineage with
  | none => cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some authority =>
    change EST.tryCatch (comparePlacement clock config policy observe authority planner offers incumbent)
      (fun _ => pure .unavailable) s = _ at ok
    unfold EST.tryCatch at ok
    split at ok
    · cases ok
      obtain ⟨_, trace, _, _, _, _, _, _, _, _, _, _, _, endAt⟩ :=
        compared (decide := fun _ _ _ _ a => pure a) (by assumption)
          (by intros; rename_i h; cases h; rfl) valid changed
      cases endAt
      exact ⟨authority, rfl, trace⟩
    · cases ok
      exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)

private abbrev Calls := Array (Hydra.GrantProposal.Call UInt64 UInt64 String)

private def bindSelection (offers : Capture) (choice : Snapshot.Selection) :
    Except (Error String) (BoundSelection UInt64 UInt64 String) :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => .error (.missingBinding choice.requestId choice.alternative.id)
  | some call => .ok ⟨choice, call.val, call.property⟩

private def recover (offers : Capture)
    (reply : Except IO.Error (Except (Error String) (Snapshot.Plan × Option PhaseAdvice.Effect))) :
    Except (Error String) Calls :=
  let interpreted : Except (Error String) (Array (BoundSelection UInt64 UInt64 String)) := do
    let (plan, _) ← (reply.mapError Error.plannerIO).bind id
    (offers.snapshot.validate plan).mapError .invalidPlan
    plan.selected.mapM (bindSelection offers)
  interpreted.map (·.map BoundSelection.call)

private theorem returned {watch : Option (Observer UInt64 UInt64 String String)}
    {refiner : OfferedRefinement UInt64 UInt64 String} {calls : Calls}
    (run : (candidates offers planner watch (some refiner) s).val = .ok calls) :
    let first := if watch.isSome then (IO.monoMsNow s).state else s
    recover offers ((invoke offers planner (some refiner)).toBaseIO first).val = .ok calls := by
  dsimp only
  cases watch <;> simp only [candidates, recover, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte] at run ⊢
  all_goals
    rw [← run]
    simp only [Bind.bind, Pure.pure]
    congr 2
    funext answer
    congr 1
    funext _
    congr 1
    funext sel
    unfold bindSelection
    cases offers.callFor sel.requestId sel.alternative.id <;> rfl

/-- Each hard offer in reply order retained its original local call. -/
@[expose] public def Bound (offers : Capture) (result : Snapshot.Plan)
    (calls : Array (Hydra.GrantProposal.Call UInt64 UInt64 String)) : Prop :=
  List.Forall₂ (fun choice call =>
    (offers.callFor choice.requestId choice.alternative.id).map Subtype.val = some call)
    result.selected.toList calls.toList

private theorem recovered {effect : Option PhaseAdvice.Effect} {calls : Calls}
    (ok : recover offers (.ok (.ok (result, effect))) = .ok calls) :
    Bound offers result calls := by
  unfold recover at ok
  cases valid : offers.snapshot.validate result with
  | error => simp [valid, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
  | ok =>
    cases bound : result.selected.mapM (bindSelection offers) with
    | error => simp [valid, bound, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
    | ok rows =>
      simp [valid, bound, Except.mapError, Except.bind, Except.map, Bind.bind] at ok
      subst calls
      rw [Array.mapM_eq_mapM_toList] at bound
      cases mapped : result.selected.toList.mapM (bindSelection offers) <;>
        rw [mapped] at bound <;> cases bound
      unfold Bound
      rw [Array.toList_map, List.toList_toArray, List.forall₂_map_right_iff]
      refine List.Forall₂.imp ?_ (List.mapM_eq_ok_iff_forall₂.mp mapped)
      intro sel item found
      unfold bindSelection at found
      split at found
      · cases found
      · rename_i target got
        cases found
        simp [got]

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
  have got := returned ok
  change recover offers ((invoke offers planner _).toBaseIO first).val = .ok calls at got
  unfold EIO.toBaseIO at got
  cases invoked : invoke offers planner
      (some (refine clock config policy observe lineage pool planner)) first with
  | error => rw [invoked] at got; cases got
  | ok reply t =>
    rw [invoked] at got
    cases reply with
    | error => cases got
    | ok pair =>
      obtain ⟨result, effect⟩ := pair
      have bound := recovered (result := result) (effect := effect) got
      unfold invoke at invoked
      obtain ⟨response, u, solved, rest⟩ := EST.bind_ok.mp invoked
      cases response with
      | error => cases rest
      | ok incumbent =>
        dsimp only at rest
        cases valid : offers.snapshot.validate incumbent <;> rw [valid] at rest
        case error => cases rest
        obtain ⟨advice, _, compared, done⟩ := EST.bind_ok.mp rest
        refine ⟨incumbent, result, u, solved, valid, bound, ?_⟩
        have samePlan := congrArg Prod.fst (Except.ok.inj (EST.Out.ok.inj done).1)
        change advice.result.1 = result at samePlan
        rw [← samePlan]
        by_cases same : advice.result.1 = incumbent
        · exact .inl same
        obtain ⟨authority, pin, trace⟩ := refine_changed compared valid same
        exact .inr ⟨authority, _, pin, trace⟩

end Hydra.Controller.Planning.WorkerLocality
