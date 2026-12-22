module

public import HydraRegistryStorage.RealizationRegistration
public import HydraRegistryPostgres.RealizationRegistration
import all HydraRegistryPostgres.RealizationRegistration
public import HydraFoundationProof.WP

namespace Hydra.Controller.RealizationInventory

open Hydra.Completion (Key)
open Hydra.Evaluator.Journal (Attempt)
open Hydra.Controller.RegistrationSql
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.WP Std.WP

local notation "Port" => Registry Attempt (List String) String ByteArray
variable {s t u v : World} {initial last : UInt64} {port : Port}
    {rows : Array (RealizationHandoff.SelectedIntent × Key)}

/-- The PostgreSQL observation is one read-only call on the supplied
transaction port, followed by the unsigned request decoder. -/
public theorem postgres_read {execute : Hydra.Sql.Postgres.Transaction}
    (opened : PostgresRealizationRegistration.openWith execute initial last s = .ok port t)
    (read : port.observe u = .ok rows v) :
    ∃ answer w, execute "SELECT concat(invocation, ':', attempt, ':', encode(name, 'hex'), ':',
      encode(selection, 'hex'), ':', ordinal, ':', encode(evidence, 'hex'), ':', request_id)
    FROM hydra_realization_registration.bindings ORDER BY request_id;" true u = .ok answer w ∧
      decodeInventory decodeUInt64 answer w = .ok rows v := by
  have hport : port = {
      ensure := PostgresRealizationRegistration.ensureUsing execute
      ensureBatch? := some (PostgresRealizationRegistration.ensureBatchUsing execute)
      observe := PostgresRealizationRegistration.observe execute
    } := by
    apply Triple.of_ok opened
    unfold PostgresRealizationRegistration.openWith
    set_option experimental.vcgen true in
    vcgen
    subst_vars; rfl
  subst hport
  apply Triple.of_ok read
  simp only [PostgresRealizationRegistration.observe, PostgresRealizationRegistration.selections,
    String.reduceAppend]
  set_option experimental.vcgen true in
  vcgen
  subst_vars
  exact ⟨_, _, by assumption, by assumption⟩

end Hydra.Controller.RealizationInventory
