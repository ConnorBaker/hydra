module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import all HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import all HydraQueuePostgres.NamedEvaluationMaterialization.Early
import all HydraCompletionPostgres.ResourceReserved
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
public import HydraWorker.ReservationScope.Core
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Group
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Early
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Enrollment

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres

open Hydra.Completion Hydra.Evaluator DurableQueue RemoteEvaluationWork Checkpoint

open RealizationHandoff (SelectedIntent)

open ManagedWarm (GroupLink)

open Std.Do Hydra.WP

set_option experimental.vcgen true

namespace Reconcile

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Exact registration and queue checks following a checkpoint repair. -/
public def RepairedGroup (l : GroupLink) (render : Render) (scope : String)
    (token : ByteArray) (placement : EvaluationEnrollment.Placement) (id : JournalAuthority.Id)
    (s t : Token) : Prop :=
  ∃ link a trigger b g x item key y rows z decision,
    verifiedGroup l s = .ok link a ∧
    triggerAt link.evaluator scope token placement a = .ok trigger b ∧
    originalGrant link trigger id placement.claimant b = .ok g x ∧
    g.assignment = 0 ∧ g.authority = id.val ∧
    restoreWith link render g (ManagedWarm.validateGroup link) x = .ok (item, key, ()) y ∧
    PostgresAdmission.Enrollment.RetainedGroup link.destination.writer
      link.destination.config link.rule item key rows y z ∧
    NamedRealizationConsumer.Postgres.ManagedObservation.Observed (link.destination.writer · true)
      link.destination.config link.route.history link.route.scope link.rule item key decision z t

/-- A completed checkpoint alone cannot yield success. Repair also needs
the exact group write receipt and the grouped observation for this child. -/
public theorem repairedGroup {l render scope token placement id s t}
    (ok : recoverGroup l render scope token placement id s = .ok () t) :
    RepairedGroup l render scope token placement id s t := by
  apply Triple.of_ok ok
  unfold recoverGroup restoreGroup ManagedWarm.confirmGroup
  vcgen
  subst_vars
  have grant := original_granted (by assumption)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    by assumption, by assumption, by assumption, grant.1, grant.2.1, by assumption,
    PostgresAdmission.Enrollment.retainedGroup (by assumption),
    NamedRealizationConsumer.Postgres.ManagedObservation.observedGroup (by assumption)⟩

-- A positive probe only permits a full recheck. If the first enrollment
-- transaction was interrupted, repair without consulting the producer.

end Reconcile

end Hydra.Controller.NamedEvaluationMaterialization.Postgres
