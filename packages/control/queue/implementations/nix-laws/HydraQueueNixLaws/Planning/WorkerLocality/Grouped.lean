module

public import HydraFoundationProof.WP
public import HydraPlanningLaws.Forecast.Locality.Coverage
public import HydraQueueNix.Planning.WorkerLocality.Grouped
public import HydraQueueNixLaws.Planning.WorkerLocality
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueueNix.Planning.WorkerLocality.Grouped
import all HydraQueueNixLaws.Planning.WorkerLocality
import HydraFoundationProof.Distinct
import Std.Data.HashSet.Lemmas

/-! Coverage, budget trace, and joint inventory cost decrease for grouped worker locality. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Scheduler.Locality.Grouped (Change Reading Inventory coverage improves improves_cost)
open Hydra.WP Std.WP

variable {offers : Capture} {policy : Policy} {clock : IO Nat} {observe : ObserveGroup}
  {deadline last cut : Nat} {s t : World} {estimate : Locality.Estimate}

section
set_option experimental.vcgen true

variable {incumbent : Snapshot.Plan} {group : ObserveGroup}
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
  apply Triple.of_ok ok
  unfold decideChange
  vcgen
  all_goals subst_vars
  all_goals try rfl
  all_goals try (exfalso; exact changed PhaseAdvice.Advice.unavailable_plan)
  all_goals try (exfalso; rw [proposal.changed_iff.mpr changed] at *; exact ‹¬ _ = true› (by decide))
  · rename_i _ _ _ last changes hImp u _ hVer _ hClk hBounds hCosts
    cases u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
    exact ⟨last, changes, _, _, _, hCosts, hImp, hVer, hClk,
      hBounds.1.1, hBounds.1.2, hBounds.2⟩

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
  obtain ⟨authority, pin, run⟩ := attempt_changed ok changed
  apply Triple.of_ok run; vcgen
  all_goals try (subst_vars; exact False.elim (changed PhaseAdvice.Advice.unavailable_plan))
  subst_vars
  rename_i hcp
  obtain ⟨u, trace, start, batch, estimate, after, a, first, early, _, _,
    ⟨b, c, cut, verify, probed⟩, improvement, done⟩ :=
    compared hcp (fun _ _ _ _ _ _ h => (checked h changed).1) valid changed
  obtain ⟨_, last, changes, x, y, final, priced, strict, again, timed, bounds⟩ :=
    checked done changed
  exact ⟨authority, u, start, a, b, batch.toList, estimate, cut, c, after, last,
    changes, x, y, final, rfl, trace, first, verify, probed, improvement,
    by simpa using priced, strict, again, timed, early, bounds⟩

end

/-- Interpret a selection through its original named proposal. The default
outside this domain is irrelevant for every captured probe target. -/
public def destination (offers : Capture) (choice : Snapshot.Selection) : UInt64 × String :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => default
  | some grant =>
    match Agent.LaunchDescriptor.NamedCapacity.interpret grant.val.request.descriptor with
    | .ok (_, expected) => (grant.val.request.claimant, expected.derivationPath)
    | .error _ => default

/-- The cost function names exactly the store and root used for the probe. -/
public theorem destination_target (target : Target offers policy) :
    destination offers target.choice =
      (target.route.claimant, target.selection.expected.derivationPath) := by
  simp [destination, target.captured, target.selection.decoded, target.claimant]

end Hydra.Controller.Planning.WorkerLocality.Grouped
