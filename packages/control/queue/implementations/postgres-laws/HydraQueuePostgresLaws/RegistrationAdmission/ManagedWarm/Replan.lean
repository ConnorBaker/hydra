module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.LaunchRecovery
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraFoundationProof.WP
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Replan
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraQueuePostgresLaws.RegistrationAdmission
public import HydraQueuePostgresLaws.RegistrationAdmission.ManagedWarm

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization

open NamedRealizationConsumer.Postgres

open RealizationHandoff (SelectedIntent)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A replacement grant at `nextAssign` is returned only after observing a
pending held grant on `targetClaimant`, atomically fencing it as `.unused` in
the launch journal, releasing its held slot, checking `admissible fallback`,
and committing `store.grant` with `expected := some a` at `nextAssign = a + 1`. -/
public theorem replanned_after_unused_retirement
    {writer config history scope rule item key targetClaimant fallback admissible openPool}
    {nextClaimant op nextAssign s t}
    (ok : retireAndReplan writer config history scope rule item key targetClaimant
      fallback admissible openPool s = .ok (.replanned nextClaimant op nextAssign) t) :
    fallback = some nextClaimant ∧
    ∃ o winIdx grant u journal store v w x y nextIdx,
      ManagedObservation.Observed (writer · true) config history scope rule item key o s u ∧
      o.winner = some (winIdx, grant) ∧
      o.entry = .pending (some grant.row.assignment) ∧
      grant.held = true ∧
      grant.row.call.request.claimant = targetClaimant ∧
      openPool targetClaimant u = .ok (journal, store) v ∧
      journal.retire key
        ⟨grant.row.call.operation, targetClaimant, grant.row.assignment, grant.row.call.request.descriptor⟩ v =
        .ok .unused w ∧
      store.release key grant.row.assignment w = .ok true x ∧
      nextIdx ≠ winIdx ∧
      (o.inputs nextIdx).call.request.claimant = nextClaimant ∧
      (o.inputs nextIdx).call.operation = op ∧
      admissible nextClaimant x = .ok true y ∧
      store.grant key op {(o.inputs nextIdx).call.request with expected := some grant.row.assignment} y =
        .ok (.grant (.recorded (.granted nextAssign))) t ∧
      nextAssign = grant.row.assignment + 1 := by
  apply Triple.of_ok ok
  unfold retireAndReplan
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · obtain ⟨rfl, rfl, rfl⟩ := Outcome.replanned.inj (by assumption)
    subst_vars
    have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp (by assumption)).1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, ManagedObservation.observedGroup (by assumption),
      by assumption, by grind, by grind, by grind, by assumption, by assumption, by assumption,
      hfound.1, hfound.2, rfl, by assumption, by assumption, by grind⟩

/-- A replacement grant after vanished-Pod loss is issued only after observing
a pending held grant on `targetClaimant`, confirming the exact recorded worker
instance equals `vanishedActor`, retiring the claim as `.claimed`
(`retired-claimed`), recording external quiescence `evidence`, releasing the
held slot, checking `admissible fallback`, and granting `nextAssign = a + 1`. -/
public theorem replanned_after_claimed_loss {Actor : Type} [BEq Actor] [LawfulBEq Actor]
    {writer config history scope rule item key targetClaimant} {vanishedActor : Actor}
    {evidence fallback admissible openPool}
    {nextClaimant op nextAssign s t}
    (ok : retireClaimedAndReplan writer config history scope rule item key targetClaimant
      vanishedActor evidence fallback admissible openPool s =
        .ok (.replanned nextClaimant op nextAssign) t) :
    fallback = some nextClaimant ∧
    ∃ o winIdx grant u journal store readInstance managed perm
      v₁ v₂ v₃ v₄ v₅ v₆ v₇ nextIdx,
      ManagedObservation.Observed (writer · true) config history scope rule item key o s u ∧
      o.winner = some (winIdx, grant) ∧
      o.entry = .pending (some grant.row.assignment) ∧
      grant.held = true ∧
      grant.row.call.request.claimant = targetClaimant ∧
      openPool targetClaimant u = .ok (journal, store, readInstance) v₁ ∧
      journal.managed = some managed ∧
      let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
        ⟨grant.row.call.operation, targetClaimant, grant.row.assignment, grant.row.call.request.descriptor⟩
      managed.read key d v₁ = .ok (some perm) v₂ ∧
      readInstance key d perm.identity v₂ = .ok (some vanishedActor) v₃ ∧
      journal.retire key d v₃ = .ok .claimed v₄ ∧
      managed.recordQuiet key d ⟨perm.identity, evidence⟩ v₄ = .ok true v₅ ∧
      store.release key grant.row.assignment v₅ = .ok true v₆ ∧
      nextIdx ≠ winIdx ∧
      (o.inputs nextIdx).call.request.claimant = nextClaimant ∧
      (o.inputs nextIdx).call.operation = op ∧
      admissible nextClaimant v₆ = .ok true v₇ ∧
      store.grant key op {(o.inputs nextIdx).call.request with expected := some grant.row.assignment} v₇ =
        .ok (.grant (.recorded (.granted nextAssign))) t ∧
      nextAssign = grant.row.assignment + 1 := by
  apply Triple.of_ok ok
  unfold retireClaimedAndReplan
  vcgen
  all_goals try (exfalso; grind)
  · grind
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_false] at *
    obtain ⟨rfl, rfl, rfl⟩ := ClaimedLossOutcome.replanned.inj (by assumption)
    subst_vars
    have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp (by assumption)).1
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ManagedObservation.observedGroup (by assumption), by assumption, by grind, by grind, by grind,
      by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, hfound.1, hfound.2, rfl, by assumption, by assumption, by grind⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan
