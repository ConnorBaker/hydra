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
  obtain ⟨⟨group, _ | result⟩, v, read, ok⟩ := EIO.bind_ok ok
  · obtain ⟨hnone, _⟩ := EIO.pure_ok ok
    cases hnone
  obtain ⟨pool, w, reopened, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨actor, quiet⟩, _, retiredOk, ok⟩ := EIO.bind_ok ok
  obtain ⟨hsome, rfl⟩ := EIO.pure_ok ok
  cases hsome
  obtain ⟨u, observed, same, address, _, _, receipt⟩ := placementResult_read read
  obtain ⟨x, journal, claim, y, state, managed, seen, identity, evidence, instanceId⟩ :=
    retired_read retiredOk
  exact ⟨u, v, pool, w, x, journal, claim, y, observed, same, address,
    receipt, reopened, state, managed, seen, identity, evidence, instanceId⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
