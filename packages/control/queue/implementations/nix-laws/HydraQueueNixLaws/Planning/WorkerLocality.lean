module

public import HydraQueueNix.Planning.WorkerLocality
public import HydraQueue.Planning.WorkerLocality.Config
public import HydraQueue.Planning.WorkerLocality.Observation
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraPlanning.Planning
public import HydraPlanning.Locality
public import HydraCompletionApi.Reserved
public import HydraFoundationProof.WP
import all HydraQueueNix.Planning.WorkerLocality
public import HydraQueueNixLaws.DurableQueue.RealizationEligibility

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

/-- No absent response contributes even a zero to the placement score.
Each reported amount came from an observer invocation for that precise
capture, descriptor, claimant and scope under the same deadline. -/
public theorem probe_observed {offers : Capture} {policy : Policy} (clock : IO Nat)
    (observe : Observe) (deadline last : Nat) (batch : List (Target offers policy))
    (s t : World) {cut : Nat} {estimate : Locality.Estimate}
    (ok : probe clock observe deadline last batch s = .ok (some (cut, estimate)) t)
    {choice : Snapshot.Selection} {bytes : Nat} (hit : estimate choice = some bytes) :
    Observed offers policy observe deadline choice bytes := by
  induction batch generalizing last s cut estimate with
  | nil =>
    rw [probe] at ok
    rw [EIO.pure_eq] at ok
    cases ok
    cases hit
  | cons target rest ih =>
    rw [probe] at ok
    obtain ⟨now, u, _, step⟩ := EIO.bind_ok ok
    split at step
    case isFalse => rw [EIO.pure_eq] at step; cases step
    obtain ⟨answer, v, seen, next⟩ := EIO.bind_ok step
    cases answer with
    | none => dsimp only at next; rw [EIO.pure_eq] at next; cases next
    | some amount =>
      obtain ⟨reply, w, later, done⟩ := EIO.bind_ok next
      cases reply with
      | none => dsimp only at done; rw [EIO.pure_eq] at done; cases done
      | some pair =>
        rcases pair with ⟨time, tail⟩
        dsimp only at done
        change (pure _ : IO _) w = _ at done
        rw [EIO.pure_eq] at done
        cases done
        dsimp only at hit
        split at hit
        · cases hit
          exact ⟨target, by assumption, u, v, seen⟩
        · exact ih _ _ later hit

/-- A change requires an in-window second solve and a strictly smaller
reported sum across the complete plan. The original hard check and selected
work order hold for every result, including late and malformed replies. -/
public theorem finish_spec {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Locality.Estimate) (candidate : PhaseAdvice.Advice snapshot incumbent)
    (start before after deadline : Nat) (valid : snapshot.validate incumbent = .ok ()) :
    let result := (finish estimate candidate start before after deadline).result.1
    result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
    snapshot.validate result = .ok () ∧
    (result ≠ incumbent → start ≤ before ∧ before ≤ after ∧ after < deadline ∧
      ∃ old new, Locality.total estimate incumbent = some old ∧
        Locality.total estimate result = some new ∧ new < old) := by
  unfold finish
  split
  · rename_i window
    obtain ⟨work, hard, cheaper⟩ := Locality.prefer_spec estimate candidate valid
    exact ⟨work, hard, fun changed => ⟨window.1, window.2.1, window.2.2, cheaper changed⟩⟩
  · simp [PhaseAdvice.Advice.unavailable_plan, valid]

end Hydra.Controller.Planning.WorkerLocality
