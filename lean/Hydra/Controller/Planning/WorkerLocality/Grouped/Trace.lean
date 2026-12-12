module

public import Hydra.Controller.Planning.WorkerLocality.Grouped
public import Hydra.Controller.Planning.WorkerLocality.Trace
import all Hydra.Controller.Planning.WorkerLocality
import all Hydra.Controller.Planning.WorkerLocality.Grouped
import all Hydra.Controller.Planning.WorkerLocality.Trace
import Hydra.EST
import all Init.System.IO
import all Init.System.ST

/-! Acceptance requires a strict grouped improvement inside the same
budget as the additive solve. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Scheduler.Locality.Grouped (improves)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {offers : Capture} {policy : Policy} {incumbent : Snapshot.Plan}
  {clock : IO Nat} {group : ObserveGroup} {s t : Token}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent}

private theorem checked {authority : LedgerLineage} {batch : Array (Target offers policy)}
    {estimate : Locality.Estimate} {after deadline : Nat}
    {proposal : PhaseAdvice.Advice offers.snapshot incumbent}
    (ok : decideChange clock group authority batch estimate after deadline proposal s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    advice = proposal ∧
    ∃ last changes a b final,
      costs clock group deadline after batch estimate incumbent advice.result.1 s =
        .ok (some (last, changes)) a ∧ improves changes = true ∧
      authority.verify a = .ok () b ∧ clock b = .ok final t ∧
      after ≤ last ∧ last ≤ final ∧ final < deadline := by
  unfold decideChange at ok
  dsimp only at ok
  split at ok
  case isFalse =>
    rename_i same
    cases ok
    rw [advice.changed_iff.mpr changed] at same
    exact False.elim (same rfl)
  obtain ⟨response, a, priced, rest⟩ := EST.bind_ok.mp ok
  cases response with
  | none => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
  | some result =>
    obtain ⟨last, changes⟩ := result
    dsimp only at rest
    split at rest
    case isFalse => cases rest; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    obtain ⟨_, b, verify, rest⟩ := EST.bind_ok.mp rest
    obtain ⟨final, _, timed, done⟩ := EST.bind_ok.mp rest
    split at done
    case isFalse => cases done; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    rename_i bounds
    cases done
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact ⟨rfl, last, changes, a, b, final, priced, by assumption, verify, timed,
      bounds.1.1, bounds.1.2, bounds.2⟩

/-- A move requires the actual additive comparison and a strict decrease
in the checked joint readings for those two plans. Recheck lineage and
the original exclusive deadline after pricing the changed groups. -/
public theorem refine_changed {config : Config} {observe : Observe}
    {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)}
    (ok : refine clock config policy observe group lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority u start a b batch estimate cut c after last changes x y final,
      let deadline := start + config.timeoutMs
      lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      clock s = .ok start a ∧ authority.verify a = .ok () b ∧
      probe clock observe deadline start (offers := offers) (policy := policy) batch b =
        .ok (some (cut, estimate)) c ∧
      Improvement offers policy observe deadline estimate incumbent advice.result.1 ∧
      costs clock group deadline after batch.toArray estimate incumbent advice.result.1 u =
        .ok (some (last, changes)) x ∧ improves changes = true ∧
      authority.verify x = .ok () y ∧ clock y = .ok final t ∧
      start ≤ after ∧ after ≤ last ∧ last ≤ final ∧ final < deadline := by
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
    dsimp only at ok
    split at ok
    case isFalse => cases ok; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)
    change EST.tryCatch (comparePlacement clock config policy observe authority planner offers incumbent
      (decideChange clock group authority)) (fun _ => pure .unavailable) s = _ at ok
    unfold EST.tryCatch at ok
    split at ok
    · rename_i result
      cases ok
      obtain ⟨u, trace, start, batch, estimate, after, a, first, early, _, _,
        ⟨b, c, cut, verify, probed⟩, improvement, done⟩ :=
        compared result (fun _ _ _ _ _ _ h => (checked h changed).1) valid changed
      obtain ⟨_, last, changes, x, y, final, priced, strict, again, timed, bounds⟩ :=
        checked done changed
      exact ⟨authority, u, start, a, b, batch.toList, estimate, cut, c, after, last,
        changes, x, y, final, rfl, trace, first, verify, probed, improvement,
        by simpa using priced, strict, again, timed, early, bounds⟩
    · cases ok
      exact False.elim (changed PhaseAdvice.Advice.unavailable_plan)

end Hydra.Controller.Planning.WorkerLocality.Grouped
