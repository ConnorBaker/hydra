module

public import HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraFoundationProof.WP
import all HydraDeliveryPostgres.NamedDelivery.Managed.PlacementSet
public import HydraDeliveryPostgresLaws.NamedDelivery.Managed
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.Result

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Hydra.Agent Hydra.Completion NamedEvaluationMaterialization

open NamedRealizationConsumer.Postgres.ManagedObservation

open DurableQueue.PostgresAdmission

open RealizationHandoff (SelectedIntent)
open Hydra.WP Std.WP

local notation "Tx" => Sql.Postgres.Transaction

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

/-- The winning dispatch indexes both the checked receipt and the original
retired launch, including after unused retirement and replanning. -/
public theorem retiredPlacement_read {tx c history scope r item key o s t}
    (ok : readRetiredPlacement tx c history scope r item key s = .ok (some o) t) :
    let call := o.result.grant.row.call
    let a := o.result.grant.row.assignment
    let h := dispatch call a
    let read := fun sql => tx sql true
    ∃ u v pool w x journal claim y,
      Observed read c history scope r item key o.group s u ∧
      call = callAt (o.group.inputs o.result.index).call a ∧ call.key = key ∧
      Recorded (fun h b => NativeResult.read h b .named) (resultReader read c)
        item call a u o.result.evidence v ∧
      WarmPool.Postgres.Managed.reopen tx (originalFleet c history scope o.group)
        call.request.claimant v = .ok pool w ∧
      pool.journal.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      pool.journal.managed = some journal ∧ journal.read h.key h.dispatch x = .ok (some claim) y ∧
      o.quiet.identity = claim.identity ∧ claim.quiescence = some o.quiet.evidence ∧
      pool.readInstance h.key h.dispatch claim.identity y = .ok (some o.actor) t := by
  unfold readRetiredPlacement at ok
  obtain ⟨⟨group, _ | result⟩, v, read, ok⟩ := eioBindOk ok
  · obtain ⟨hnone, _⟩ := eioPureEq ok
    cases hnone
  obtain ⟨pool, w, reopened, ok⟩ := eioBindOk ok
  obtain ⟨⟨actor, quiet⟩, _, retiredOk, ok⟩ := eioBindOk ok
  obtain ⟨hsome, rfl⟩ := eioPureEq ok
  cases hsome
  obtain ⟨u, observed, same, address, _, _, receipt⟩ := placementResult_read read
  obtain ⟨x, journal, claim, y, state, managed, seen, identity, evidence, instanceId⟩ :=
    retired_read retiredOk
  exact ⟨u, v, pool, w, x, journal, claim, y, observed, same, address,
    receipt, reopened, state, managed, seen, identity, evidence, instanceId⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
