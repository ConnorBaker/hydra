module

public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public meta import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraFoundationProof.WP
public import HydraWorkerRecovery.WorkerInstance
import all HydraElasticitySchedulerPostgres.WarmPool.HostGroupActivation
import HydraFoundationProof.Distinct
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-! Pure safety and configuration validation laws for the multi-host
PostgreSQL warm-pool group lifecycle controller (`PostgresHostGroup`). -/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.Agent (WorkerInstance)

/-- A held claimant slot is never closed by member reconciliation. -/
public theorem held_never_closed
    (allowReopen allowDrain drainRequested : Bool)
    (admitted live : Option WorkerInstance)
    (directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain drainRequested admitted true live directoryMatches ≠
      .closeIdle := by
  unfold decideMemberAction; cases admitted <;> cases live <;> simp; split <;> simp

private theorem validate_ok {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    c.members.allDistinctBy (·.claimant) = true := by
  unfold GroupHostConfig.validate at ok
  repeat (first | (split at ok; · cases ok) | cases ok)
  simp_all

/-- Duplicate member claimants are rejected by `GroupHostConfig.validate`. -/
public theorem duplicate_member_claimants_rejected (c : GroupHostConfig)
    (hdup : ¬ (c.members.toList.map (·.claimant)).Nodup) :
    ∃ msg, c.validate = .error msg := by
  cases hv : c.validate with
  | error msg => exact ⟨msg, rfl⟩
  | ok _ => exact absurd ((Array.allDistinctBy_eq_true_iff_nodup c.members (·.claimant)).mp (validate_ok hv)) hdup

/-- When reopening is enabled and the member is unheld and not draining, a
confirmed live invocation reopens a closed gate or replaces an idle mismatched
gate (supporting first boot and drained diskless replacement under election). -/
public theorem reopen_admits_verified_worker (allowDrain : Bool) (admitted : Option WorkerInstance)
    (actor : WorkerInstance) (directoryMatches : Bool) (hne : admitted ≠ some actor) :
    decideMemberAction true allowDrain false admitted false (some actor) directoryMatches =
      .reopen := by
  unfold decideMemberAction; cases admitted with
  | none => simp
  | some a => simp [show a ≠ actor from fun h => hne (by simp [h])]

/-- Without a confirmed live instance, reconciliation never reopens a gate. -/
public theorem unconfirmed_live_never_reopens
    (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance)
    (held directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain drainRequested admitted held none directoryMatches ≠
      .reopen := by
  unfold decideMemberAction; cases held <;> cases drainRequested <;> cases admitted <;> simp; split <;> simp

private theorem mintActivationToken_seq_inj (claimant : UInt64) (actor : WorkerInstance)
    {n₁ n₂ : Nat}
    (h : mintActivationToken claimant n₁ actor = mintActivationToken claimant n₂ actor) :
    n₁ = n₂ := by
  have noDash : ∀ fuel n (acc : List Char), '-' ∉ acc → '-' ∉ Nat.toDigitsCore 10 fuel n acc := by
    intro fuel; induction fuel with
    | zero => exact fun _ _ h => h
    | succ f ih =>
      intro n acc hacc; unfold Nat.toDigitsCore; dsimp only
      have hd : Nat.digitChar (n % 10) ≠ '-' :=
        (by decide : ∀ d < 10, Nat.digitChar d ≠ '-') (n % 10) (Nat.mod_lt n (by decide))
      split
      · simp [List.mem_cons, hd.symm, hacc]
      · exact ih (n / 10) _ (by simp [hd.symm, hacc])
  have natNoDash : ∀ n : Nat, '-' ∉ (toString n).toList := fun n => by
    change '-' ∉ (String.ofList (Nat.toDigits 10 n)).toList
    rw [String.toList_ofList]; exact noDash (n + 1) n [] (by simp)
  have takeAppend : ∀ (l r : List Char), '-' ∉ l → (l ++ '-' :: r).takeWhile (· != '-') = l := by
    intro l; induction l with
    | nil => simp
    | cons c cs ih =>
      intro r hno; simp [show c ≠ '-' from fun h => hno (by simp [h]), ih r (fun h => hno (by simp [h]))]
  unfold mintActivationToken at h
  have hlist := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hlist
  have h4 := congrArg (List.takeWhile (· != '-'))
    (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hlist)))
  rw [(by decide : (toString ("-" : String)).toList = ['-'])] at h4
  simp only [List.singleton_append] at h4
  rw [takeAppend _ _ (natNoDash n₁), takeAppend _ _ (natNoDash n₂)] at h4
  exact Option.some.inj (by simpa [Nat.toString_eq_repr, Nat.toNat?_repr] using congrArg String.toNat? (String.toList_inj.mp h4))

/-- Closing and reopening a gate (even with the same actor, zero grants, and
unchanged directory revision) strictly advances `openingSeq`, clears `activated`,
and invalidates every prior opening's activation token. -/
public theorem close_reopen_advances_seq_and_invalidates_token
    (s : ActivationState) (claimant : UInt64) (actor : WorkerInstance) :
    let s' := s.close.reopen claimant actor
    s'.openingSeq = s.openingSeq + 1 ∧
      s'.activated = false ∧
      s'.admitted = some actor ∧
      ∀ oldSeq, oldSeq ≤ s.openingSeq →
        s'.activationToken ≠ some (mintActivationToken claimant oldSeq actor) := by
  unfold ActivationState.close ActivationState.reopen
  simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, true_and]
  intro oldSeq hle heq
  have hseq : s.openingSeq + 1 = oldSeq :=
    mintActivationToken_seq_inj claimant actor (Option.some.inj heq)
  omega

/-- Fresh activation succeeds iff the gate is open to `actor`, not yet activated,
and `(activationToken, currentGeneration, currentRevision)` match exactly. -/
public theorem activateFresh_isSome_iff
    (s : ActivationState) (actor : WorkerInstance)
    (host : String) (port generation revision : Nat) (token : String)
    (currentGeneration currentRevision : Nat) :
    (s.activateFresh actor host port generation revision token
        currentGeneration currentRevision).isSome = true ↔
      s.admitted = some actor ∧
      s.activated = false ∧
      s.activationToken = some token ∧
      currentGeneration = generation ∧
      currentRevision = revision := by
  unfold ActivationState.activateFresh
  by_cases h :
      (s.admitted == some actor && !s.activated && s.activationToken == some token &&
        currentGeneration == generation && currentRevision == revision) = true
  · simp only [h, ↓reduceIte, Option.isSome_some, true_iff]
    simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] using h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] using h

/-- After a fresh activation succeeds, authoritative lost-reply readback succeeds
for that exact binding even when `currentGeneration` has subsequently advanced. -/
public theorem replayActivated_after_generation_advance
    (s s' : ActivationState) (actor : WorkerInstance)
    (host : String) (port generation revision : Nat) (token : String)
    (currentGeneration currentRevision : Nat)
    (hAct : s.activateFresh actor host port generation revision token
        generation currentRevision = some s')
    (hRev : currentRevision = revision)
    (hGen : generation ≤ currentGeneration) :
    s'.replayActivated actor host port generation revision token
        currentGeneration currentRevision = true := by
  unfold ActivationState.activateFresh at hAct
  split at hAct
  · rename_i hCond; cases hAct
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hCond
    unfold ActivationState.replayActivated; rw [hRev]; simp [hCond, hGen]
  · cases hAct

/-- Authoritative lost-reply readback fails after `close` or `close`+`reopen`. -/
public theorem replayActivated_false_after_close_reopen
    (s : ActivationState) (claimant : UInt64) (actor : WorkerInstance)
    (host : String) (port generation revision : Nat) (token : String)
    (currentGeneration currentRevision : Nat) :
    s.close.replayActivated actor host port generation revision token
        currentGeneration currentRevision = false ∧
      (s.close.reopen claimant actor).replayActivated actor host port generation revision token
        currentGeneration currentRevision = false := by
  unfold ActivationState.replayActivated ActivationState.close ActivationState.reopen
  simp

section ActivationRefinement

open Hydra.WP Std.WP

set_option experimental.vcgen true

/-- Any successful `activateGroupMemberOutcome` has passed barrier compatibility,
fleet identity, claimant membership, endpoint match, drain-clear, expected-worker
compatibility, and field bounds, and bound both the warm fleet and executor
directory pin before executing one write transaction whose returned metadata
matches the binding. -/
public theorem activateGroupMemberOutcome_refines
    {svc : Hydra.Sql.Postgres.Service} {fleet : WarmPool.Postgres.Config}
    {configuredBarrier : Option Bool} {memberHost : String} {memberPort : Nat}
    {memberDrainRequested : Bool} {memberExpectedWorker : Option WorkerInstance}
    {binding : ActivationBinding} {out : ActivationOutcome} {s t : World}
    (ok : activateGroupMemberOutcome svc fleet configuredBarrier memberHost memberPort
      memberDrainRequested memberExpectedWorker binding s = .ok out t) :
    binding.pool = fleet.pool ∧
    binding.history = fleet.history ∧
    binding.wireHistory = fleet.wireHistory ∧
    binding.scope = fleet.scope ∧
    fleet.claimants.contains binding.claimant = true ∧
    binding.host = memberHost ∧
    binding.port = memberPort ∧
    memberDrainRequested = false ∧
    memberExpectedWorker.any (· != binding.actor) = false ∧
    0 < binding.port ∧ binding.port < UInt16.size ∧
    binding.generation < 2^63 ∧ binding.directoryRevision < 2^63 ∧
    out.pool = fleet.pool ∧
    out.history = fleet.history ∧
    out.wireHistory = fleet.wireHistory ∧
    out.scope = fleet.scope ∧
    out.claimant = binding.claimant ∧
    out.actor = binding.actor ∧
    out.host = binding.host ∧
    out.port = binding.port ∧
    out.activatedGeneration = binding.generation ∧
    out.directoryRevision = binding.directoryRevision ∧
    out.activationToken = binding.activationToken ∧
    ∃ u1 u2 b pinPred,
      checkBarrierCompat svc.transaction configuredBarrier s = .ok true u1 ∧
      WarmPool.Postgres.bind fleet .managedWarm u1 = .ok b u2 ∧
      ExecutorDirectory.Postgres.pinMatchSql
        ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩ = .ok pinPred := by
  apply Triple.of_ok ok; unfold activateGroupMemberOutcome throwHostGroup; vcgen
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at *
    subst out; subst_vars
    first | rfl | assumption | (exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›⟩) | (by_cases h : memberDrainRequested <;> simp_all)

end ActivationRefinement

end Hydra.Controller.SchedulerPostgresHost.Group
