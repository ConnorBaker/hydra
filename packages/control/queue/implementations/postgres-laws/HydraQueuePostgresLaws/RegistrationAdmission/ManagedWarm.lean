module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.Identity

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion Hydra.Agent Hydra.WP Std.WP

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Even after reservation, a returned grant result requires the retained
expectation, original point check and route observation, in order. This
says nothing about the route remaining available through the grant. -/
public theorem Target.granted {target : Target} {source writer c limit}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {call : Call} {a b result}
    (ok : ((target.port source writer c limit).guardedUsing store).grant
      call.key call.operation call.request a = .ok result b) :
    let s := Identity.scope source writer c .managedWarm
    let tx := Identity.ledger writer s
    target.accepts call ∧ ∃ item u v ready w,
      Enrollment.recover tx s call a = .ok (some item) u ∧ item.worker = target.worker ∧
      (PostgresAdmission.port tx s (Identity.read source c) limit (fun _ => some item)).check
        call u = .ok true v ∧ target.available v = .ok ready w ∧ ready call ∧
      store.grant call.key call.operation call.request w = .ok result b := by
  obtain ⟨w, checked, sent⟩ := RegistrationAdmission.Port.grantedUsing (call := call) ok
  apply Triple.of_ok checked
  simp only [port]
  set_option experimental.vcgen true in vcgen
  all_goals try (exfalso; grind)
  · grind
  · simp only [beq_iff_eq] at *
    subst_vars
    exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, sent⟩

-- Both admission profiles recover the same protected caller before
-- attaching the fleet-wide store and reading its resource vector.

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
