module

public import HydraPlacementLaws.Planning.Binding
public import HydraQueueNix.Planning.WorkerLocality
public import HydraPlanningLaws.Forecast.Locality.Coverage
import all HydraPlanning.Planning
import all HydraQueueNix.Planning.WorkerLocality
import all HydraPlanning.Locality
import all HydraPlanning.PhaseAdvice
import HydraFoundationProof.WP
public import HydraQueueNixLaws.Planning.WorkerLocality

/-! A changed worker placement requires the two actual planner calls and
a complete set of observed estimates on one capture. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem tryCatch_ok {ε α : Type} {x : EIO ε α} {f : ε → EIO ε α} {a : α} {s t : Token} :
    (tryCatch x f) s = .ok a t ↔
      x s = .ok a t ∨ ∃ e u, x s = .error e u ∧ f e u = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen <;> grind
  · rintro (hx | ⟨e, u, hx, hf⟩)
    · apply Triple.ok_of; vcgen <;> grind
    · apply Triple.ok_of; vcgen <;> grind

end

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
  obtain ⟨start, a, first, rest⟩ := bind_ok.mp ok
  obtain ⟨_, b, verify, rest⟩ := bind_ok.mp rest
  cases batched : targets config policy offers incumbent <;> rw [batched] at rest
  case none => dsimp only at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  obtain ⟨response, c, probed, rest⟩ := bind_ok.mp rest
  cases response with
  | none => dsimp only at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some answer =>
    obtain ⟨last, estimate⟩ := answer
    dsimp only at rest
    cases built : Locality.forecast estimate incumbent <;> rw [built] at rest
    case none => dsimp only at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    dsimp only at rest
    rename_i grid
    change Returns _ c advice t at rest
    split at rest
    case h_1 => unfold Returns at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i comparison prepared
    unfold Returns at rest
    cases sent : comparison.projection <;> rw [sent] at rest
    case none => dsimp only at rest; rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    obtain ⟨before, d, timed, rest⟩ := bind_ok.mp rest
    split at rest
    case isFalse => rw [pure_apply] at rest; cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i timely
    obtain ⟨reply, e, solved, rest⟩ := bind_ok.mp rest
    obtain ⟨_, f, again, rest⟩ := bind_ok.mp rest
    obtain ⟨after, u, final, done⟩ := bind_ok.mp rest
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
  · rw [pure_apply] at ok
    cases ok
    exact False.elim (changed (by simp [PhaseAdvice.Advice.result]))
  split at ok
  case isFalse => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  split at ok
  case isTrue => rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  cases lineage with
  | none => dsimp only at ok; rw [pure_apply] at ok; cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some authority =>
    rcases tryCatch_ok.mp ok with h | ⟨e, u, _, h⟩
    · obtain ⟨_, trace, _, _, _, _, _, _, _, _, _, _, _, endAt⟩ :=
        compared (decide := fun _ _ _ _ a => pure a) h
          (by intros; rename_i hp; rw [pure_apply] at hp; cases hp; rfl) valid changed
      rw [pure_apply] at endAt
      cases endAt
      exact ⟨authority, rfl, trace⟩
    · rw [pure_apply] at h
      cases h
      exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)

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
