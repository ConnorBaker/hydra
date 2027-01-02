module

public import HydraPlanningLaws.Forecast.Locality.Coverage
public import HydraPlacementLaws.Planning.Binding
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
public import HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
public import HydraQueueNix.Planning.WorkerLocality.Roster
public import HydraFoundationProof.WP
import all HydraQueue.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueueNixLaws.Planning.WorkerLocality.Roster.Selection
import all HydraPlanningLaws.Forecast.Locality.Coverage
import HydraPlanning.PhaseAdvice

/-! Roster observation compatibility, timed readers, and bounded window execution laws. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Hydra.Completion Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request} {r : Accepted q}

/-- A successful read came from this exact provider invocation in the
given monotonic comparison window. A missing reply cannot supply rows. -/
private theorem readTimed_some {clock : IO Nat} {provider : Provider} {start deadline : Nat}
    {s t : World} {after : Nat} (ok : readTimed clock provider q start deadline s = .ok (some (r, after)) t) :
    ∃ before a b, clock s = .ok before a ∧ provider q deadline a = .ok (some r.val) b ∧
      clock b = .ok after t ∧ start ≤ before ∧ before ≤ after ∧ after < deadline := by
  apply Triple.of_ok ok
  unfold readTimed
  vcgen
  all_goals subst_vars
  all_goals try grind
  · simp_all [check, Option.bind_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq]
    grind

end

section Window

variable {clock : IO Nat} {config : Config} {policy : Policy} {budget : Nat}
  {acquire : Acquire} {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Plan)} {offers : Capture}
  {inc result : Plan} {s t : World} {window : Window}

/-- The provider returned the complete rows of this capture, in order.
The last check inside the window succeeds after pricing. -/
private def Priced (clock : IO Nat) (config : Config) (policy : Policy)
    (offers : Capture) (inc : PhaseAdvice.Incumbent offers.snapshot) (result : Plan) (budget : Nat) (window : Window)
    (opened deadline priced : Nat) (s t : World) : Prop :=
  ∃ q, ∃ rows : Accepted q, ∃ before measured a b c d,
    request? config policy offers inc window.invocation window.cut = some q ∧
    clock s = .ok before a ∧ window.provider q deadline a = .ok (some rows.val) b ∧
    clock b = .ok measured c ∧ selectPlan rows inc config.maxOffers budget = some result ∧
    clock c = .ok priced d ∧ window.current d = .ok true t ∧
    opened ≤ before ∧ before ≤ measured ∧ measured ≤ priced ∧ priced < deadline

private theorem priced_ok {inc : PhaseAdvice.Incumbent offers.snapshot} {groups : Choices} {opened deadline priced : Nat}
    (built : choices offers.snapshot inc config.maxOffers budget = some groups)
    (done : priceWindow clock config policy offers inc groups window opened deadline s =
      .ok (some (result, priced)) t) :
    Priced clock config policy offers inc result budget window opened deadline priced s t := by
  apply Triple.of_ok done
  unfold priceWindow
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals try grind
  · rename_i q hMade u rows measured winner hChosen c hTick hFin _ hEq hRead hCur
    cases hEq
    obtain ⟨before, a, b, first, provided, last, lo, order, _⟩ := readTimed_some hRead
    have same := congrArg Scope.snapshot (captured hMade rows).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hFin
    refine ⟨q, rows, before, measured, a, b, u, c, hMade, first, provided, last, ?_,
      hTick, hCur, lo, order, hFin⟩
    unfold selectPlan
    rw [(congrArg (fun s => choices s inc config.maxOffers budget) same).trans built]
    exact (choose_eq rows groups _).symm.trans hChosen

/-- A comparison that passed both ledger checks, released its acquired
window and was still timely at the final clock reading. -/
public def Compared (clock : IO Nat) (config : Config) (policy : Policy)
    (budget : Nat) (acquire : Acquire) (authority : LedgerLineage)
    (offers : Capture) (inc result : Plan) (s t : World) : Prop :=
  ∃ start opened window priced closed a b c d e f g,
    let deadline := start + config.timeoutMs
    clock s = .ok start a ∧ authority.verify a = .ok () b ∧
    inc.selected.size ≤ config.maxOffers ∧
    preflight offers.snapshot inc config.maxOffers budget ∧
    clock b = .ok opened c ∧ acquire deadline c = .ok (some window) d ∧
    (∃ valid, Priced clock config policy offers ⟨inc, valid⟩ result budget window opened deadline priced d e) ∧
    window.release e = .ok () f ∧ authority.verify f = .ok () g ∧ clock g = .ok closed t ∧
    start ≤ opened ∧ priced ≤ closed ∧ closed < deadline

private theorem compared_ok {authority : LedgerLineage} {inc : PhaseAdvice.Incumbent offers.snapshot}
    {advice : PhaseAdvice.Advice offers.snapshot inc}
    (ok : compareWindow clock config policy budget acquire authority offers inc s = .ok advice t)
    (changed : advice.result.1 ≠ inc) :
    Compared clock config policy budget acquire authority offers inc advice.result.1 s t := by
  have nonempty : inc.val.selected.isEmpty = false := by
    by_contra! h
    exact changed (by simp [PhaseAdvice.Advice.result, h])
  apply Triple.of_ok ok
  unfold compareWindow
  set_option experimental.vcgen true in vcgen
  all_goals subst_vars
  all_goals try exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  rename_i a hTick _ b hPin hLimit groups hBuilt c hBefore hTimely
    d w f plan priced' _ g hVer _ hLast hFin hAcq hUse
  obtain ⟨e, selected, released⟩ := EIO.tryFinally_ok hUse
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hTimely hFin
  rw [PhaseAdvice.Advice.direct_result plan nonempty] at changed ⊢
  split at changed <;> rename_i accepted
  · rw [ite_eq_left accepted]
    exact ⟨start, opened, w, priced', closed, a, b, c, d, e, f, g, hTick, hPin, hLimit,
      by simp [preflight, hBuilt], hBefore, hAcq, ⟨inc.property, priced_ok hBuilt selected⟩,
      released, hVer, hLast, hTimely.1, hFin⟩
  · exact False.elim (changed rfl)

/-- Failure of the provider, recheck, cleanup or either ledger verification
cannot explain a change of the incumbent. -/
private theorem refine_changed {inc : PhaseAdvice.Incumbent offers.snapshot}
    {advice : PhaseAdvice.Advice offers.snapshot inc}
    (ok : refine clock config policy budget acquire lineage pool planner offers inc s = .ok advice t)
    (changed : advice.result.1 ≠ inc) :
    ∃ authority, lineage = some authority ∧
      Compared clock config policy budget acquire authority offers inc advice.result.1 s t := by
  obtain ⟨authority, pin, run⟩ := attempt_changed ok changed
  exact ⟨authority, pin, compared_ok run changed⟩

/-- At the queue boundary every proposal retains its captured call. If the
ordered placement differs, it came from one checked and released window. -/
public theorem candidates_trace {watch : Option (Observer UInt64 UInt64 String String)}
    {calls : Array (Hydra.GrantProposal.Call UInt64 UInt64 String)}
    (ok : (candidates offers planner watch
      (some (refine clock config policy budget acquire lineage pool planner)) s).val = .ok calls) :
    let first := if watch.isSome then (IO.monoMsNow s).state else s
    ∃ incumbent result u,
      planner offers.snapshot first = .ok (.ok incumbent) u ∧
      offers.snapshot.validate incumbent = .ok () ∧ offers.snapshot.validate result = .ok () ∧
      Planning.Bound offers result calls ∧
      (result = incumbent ∨ result ≠ incumbent ∧ ∃ authority t, lineage = some authority ∧
        Compared clock config policy budget acquire authority offers incumbent result u t) := by
  intro first
  obtain ⟨incumbent, result, u, solved, valid, hard, bound, _, advice, _, compared, samePlan⟩ :=
    candidates_bound ok
  refine ⟨incumbent, result, u, solved, valid, hard, bound, ?_⟩
  rw [← samePlan]
  by_cases same : advice.result.1 = incumbent
  · exact .inl same
  obtain ⟨authority, pin, trace⟩ := refine_changed compared same
  exact .inr ⟨same, authority, _, pin, trace⟩

end Window

end Hydra.Controller.Planning.WorkerLocality.Roster
