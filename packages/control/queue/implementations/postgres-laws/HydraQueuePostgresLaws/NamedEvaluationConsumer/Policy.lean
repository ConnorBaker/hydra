module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraQueue.NamedEvaluationConsumer
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Completion RemoteEvaluationWork Hydra.WP Std.WP

local notation "Token" => World

/-- Successful policy selection inspected the exact raw binding returned by
the guarded enrollment read. The mode cannot substitute a current default. -/
public theorem policy_selected {source writer : Hydra.Sql.Postgres.Transaction}
    {c : DurableQueue.PostgresAdmission.Identity.Config} {call assignment mode selected} {s t : Token}
    (ok : policyAt source writer c call assignment mode s = .ok selected t) :
    ∃ item scope request binding attempt u,
      DurableQueue.PostgresAdmission.Identity.checkedEnrollment source writer c call s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      (mode = .legacy ∧ FailureRule.read binding = .ok none ∧ selected.isNone ∨
        ∃ rule, mode = .retained ∧ FailureRule.read binding = .ok (some rule) ∧ selected = some rule.port) := by
  apply Triple.of_ok ok
  unfold policyAt
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind)
  all_goals
    subst_vars
    exact ⟨_, _, _, _, _, _, by assumption, by assumption, by grind⟩

end Hydra.Controller.NamedEvaluationConsumer.Postgres
