module

public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraDeliveryNix.NamedDelivery.Publication.Managed
public import HydraDeliveryNix.NamedRetention
public import HydraElasticityPostgres.Managed
public import HydraNixExecution.NixExecutionBoundary.Retained
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
public import HydraDeliveryFiles.NamedDelivery.Files
import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Observation

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Lean Hydra.Agent Hydra.Completion Hydra.Store

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

local notation "Proposal" => ResourceReservedPostgres.Decision.Call

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {s t : World}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : World} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

end

/-- Each successful lookup saw retirement, the exact original claim and
its drain evidence and read the worker instance for this same identity. -/
public theorem retired_read {pool h actor quiet s t}
    (ok : retired pool h s = .ok (actor, quiet) t) :
    ∃ u journal claim v,
      pool.journal.read h.key h.dispatch s = .ok .retiredClaimed u ∧
      pool.journal.managed = some journal ∧ journal.read h.key h.dispatch u = .ok (some claim) v ∧
      quiet.identity = claim.identity ∧ claim.quiescence = some quiet.evidence ∧
      pool.readInstance h.key h.dispatch claim.identity v = .ok (some actor) t := by
  unfold retired at ok
  obtain ⟨state, u, read, ok⟩ := eioBindOk ok
  split at ok
  case h_2 =>
    split at ok
    · exact eioThrowAbsurd ok
    · obtain ⟨_, _, err, _⟩ := eioBindOk ok
      exact eioThrowAbsurd err
  rename_i journal managed
  split at ok
  case isFalse =>
    obtain ⟨_, _, err, _⟩ := eioBindOk ok
    exact eioThrowAbsurd err
  rename_i same
  obtain ⟨_ | claim, v, seen, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  cases observed : claim.quiescence with
  | none => rw [observed] at ok; exact eioThrowAbsurd ok
  | some evidence =>
    rw [observed] at ok
    obtain ⟨_ | instanceId, _, original, ok⟩ := eioBindOk ok
    · exact eioThrowAbsurd ok
    obtain ⟨heq, rfl⟩ := eioPureEq ok
    cases heq
    exact ⟨u, journal, claim, v, by simpa [eq_of_beq same] using read,
      managed, seen, rfl, observed, original⟩

/-- Tie the original scheduled trigger, enrolled child and exact terminal
receipt to retirement on the same key, generation, assignment and offer. -/
public theorem original_read {reader trigger pool s o t}
    (ok : original reader trigger pool s = .ok o t) :
    o.assignment = 0 ∧
    ∃ g u v, Successor.Observation.Associated reader trigger g o.item o.proposal s u ∧
      ManagedObservation.Recorded (fun h b => NativeResult.read h b .named)
        reader.results o.item o.proposal o.assignment u o.receipt v ∧
      retired pool (ManagedObservation.dispatch o.proposal o.assignment) v = .ok (o.actor, o.quiet) t := by
  unfold original at ok
  obtain ⟨_ | ⟨g, _ | ⟨i, c⟩⟩, _, seen, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨_ | r, _, read, ok⟩ := eioBindOk ok
  · exact eioThrowAbsurd ok
  dsimp only at ok
  obtain ⟨⟨actor, quiet⟩, _, got, ok⟩ := eioBindOk ok
  obtain ⟨heq, rfl⟩ := eioPureEq ok
  cases heq
  exact ⟨rfl, _, _, _, Successor.Observation.inspected seen, ManagedObservation.recorded read, got⟩

-- Both entry points recover only the original protected occurrence. The
-- caller has already joined the offer to the checked receipt and worker.

end Hydra.Controller.NamedDelivery.Postgres.Managed
