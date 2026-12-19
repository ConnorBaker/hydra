module

public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Enrollment
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres Hydra.WP Std.WP

open NamedEvaluationMaterialization

open RealizationHandoff (SelectedIntent)

namespace Enrollment

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Input" => PlacementSet.Discovery.Input

/-- The operation group and the exact transaction accepted by its writer. -/
public def RetainedGroup (tx : Tx) (c : Identity.Config) (r : Rule) (item : SelectedIntent)
    (key : Key) (rows : Fin r.placements.size → Input) (u v : ST.Internal.Void IO.RealWorld) : Prop :=
    let s := Identity.scope tx tx c .managedWarm
    ∃ d : PlacementSet.Discovery r c.limits item item, ∃ a sql,
      PostgresEnrollment.lookup (Identity.read tx c) key none u = .ok (some (.realization item)) a ∧
      PlacementSet.discover r c.limits item item = .ok d ∧ d.inputs key = .ok rows ∧
      (groupStatement s r item key rows >>= Identity.command c) = .ok sql ∧
      ledger (Identity.ledger tx s) s sql false a = .ok "retained" v

/-- A reported success ties the complete input function to the registered
intent observed at the supplied key and to the reply of the guarded writer.
SQL execution and durability are assumptions on that writer. -/
public theorem retainedGroup {tx : Tx} {c : Identity.Config} {r : Rule} {item key rows u v}
    (ok : retainRegistered tx c r item key u = .ok rows v) :
    RetainedGroup tx c r item key rows u v := by
  unfold RetainedGroup
  apply Triple.of_ok ok
  unfold retainRegistered
  set_option experimental.vcgen true in vcgen
  let disc : PlacementSet.Discovery r c.limits item _ := by assumption
  have heq := disc.exact
  cases heq
  subst_vars
  exact ⟨_, _, _, by assumption, by assumption, by assumption, by assumption, by grind⟩

end Enrollment

end Hydra.Controller.DurableQueue.PostgresAdmission
