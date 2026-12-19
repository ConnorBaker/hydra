module

public import HydraElasticityPostgres.Managed.Intake
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.ResourceReservation
public import HydraElasticity.WarmPool.Host
public import HydraElasticityPostgres.Managed
public import HydraElasticityPostgres.WarmPool
public import HydraWorkerRecovery.WorkerInstance
public import HydraSqlPostgres.Transaction
import all HydraElasticityPostgres.Managed
import all HydraElasticityPostgres.WarmPool
public import HydraSqlApi.Batch
import HydraFoundationProof.WP
import all HydraElasticityPostgres.Managed.Intake
public import HydraElasticityLaws.WarmPool.Host

namespace Hydra.Controller.WarmPool.Postgres.Managed.Intake

open Hydra.Completion

open Hydra.Agent (WorkerInstance)

open Hydra.Sql.Postgres (Transaction)

open Hydra.WP Std.WP

set_option experimental.vcgen true

private theorem eioBindOk {α β : Type} {x : IO α} {f : α → IO β} {b : β}
    {s t : ST.Internal.Void IO.RealWorld}
    (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  vcgen
  rename_i a u hx _ _ hf hb ht
  subst hb ht
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (h : (pure a : IO α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  vcgen
  · assumption
  · assumption

-- All variable-width fields are hex, UUIDs or decimal integers.

/-- Every successful scheduler attachment keeps the exact original receipt
reader, held inventory, settlement and capacity observation. Its grant is
from a second opening for the same configured fleet and claimant. -/
public theorem preserves {tx c who a b result}
    (ok : attach tx c who a = .ok result b) :
    ∃ original u stamped v bound,
      Managed.reopen tx c who a = .ok original u ∧
      Managed.reopen stamped c who v = .ok bound b ∧
      result.1 = {original.store with grant := bound.store.grant} ∧
      result.2 = original.capacity := by
  unfold attach at ok
  obtain ⟨original, u, first, rest⟩ := eioBindOk ok
  obtain ⟨stamped, v, _, rest⟩ := eioBindOk rest
  obtain ⟨bound, w, second, done⟩ := eioBindOk rest
  obtain ⟨eqRes, rfl⟩ := eioPureEq done
  cases eqRes
  exact ⟨original, u, stamped, v, bound, first, second, rfl, rfl⟩

end Hydra.Controller.WarmPool.Postgres.Managed.Intake
