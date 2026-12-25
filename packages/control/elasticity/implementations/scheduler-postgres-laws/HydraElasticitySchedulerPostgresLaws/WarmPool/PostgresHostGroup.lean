module

public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public meta import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraWorkerRecovery.WorkerInstance
import HydraFoundationProof.Distinct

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
  unfold decideMemberAction
  cases admitted <;> cases live <;> simp
  split <;> simp

private theorem bool_eq_false {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases b <;> simp_all

private theorem bool_not_eq_true {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp_all

private theorem validate_ok {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    c.members.isEmpty = false ∧
    c.claimants.isEmpty = false ∧
    c.claimants.allDistinct = true ∧
    c.members.allDistinctBy (·.claimant) = true ∧
    c.quietMs ≠ 0 ∧
    c.members.all (fun m =>
      Hydra.Transport.Grpc.validClientHost m.host && 0 < m.port && m.port < UInt16.size) = true ∧
    c.members.all (fun m => c.claimants.contains m.claimant) = true := by
  unfold GroupHostConfig.validate at ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  split at ok; · cases ok
  rename_i h1 h2 h3 h4 h5 h6 h7
  refine ⟨bool_eq_false h1, bool_eq_false h2, bool_not_eq_true h3,
    bool_not_eq_true h4, ?_, bool_not_eq_true h6, bool_not_eq_true h7⟩
  intro hq
  apply h5
  simp [hq]

private theorem validate_ok_members_nodup {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    (c.members.toList.map (·.claimant)).Nodup :=
  (Array.allDistinctBy_eq_true_iff_nodup c.members (·.claimant)).mp (validate_ok ok).2.2.2.1

/-- Duplicate member claimants are rejected by `GroupHostConfig.validate`. -/
public theorem duplicate_member_claimants_rejected (c : GroupHostConfig)
    (hdup : ¬ (c.members.toList.map (·.claimant)).Nodup) :
    ∃ msg, c.validate = .error msg := by
  cases hv : c.validate with
  | error msg => exact ⟨msg, rfl⟩
  | ok u =>
    cases u
    exact absurd (validate_ok_members_nodup hv) hdup

/-- When reopening is enabled and the member is unheld and not draining, a
confirmed live invocation reopens a closed gate or replaces an idle mismatched
gate (supporting first boot and drained diskless replacement under election). -/
public theorem reopen_admits_verified_worker (allowDrain : Bool) (admitted : Option WorkerInstance)
    (actor : WorkerInstance) (directoryMatches : Bool) (hne : admitted ≠ some actor) :
    decideMemberAction true allowDrain false admitted false (some actor) directoryMatches =
      .reopen := by
  unfold decideMemberAction
  cases admitted with
  | none => simp
  | some a =>
    have hne' : a ≠ actor := fun h => hne (by simp [h])
    simp [hne']

/-- Without a confirmed live instance, reconciliation never reopens a gate. -/
public theorem unconfirmed_live_never_reopens
    (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance)
    (held directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain drainRequested admitted held none directoryMatches ≠
      .reopen := by
  unfold decideMemberAction
  cases held <;> cases drainRequested <;> cases admitted <;> simp
  split <;> simp

#guard Id.run do
  let raw := "{\"postgres\":{\"serviceFile\":\"/etc/hydra-pg.conf\",\"service\":\"managed\"},\"history\":\"h1\",\"wireHistory\":\"w1\",\"scope\":\"s1\",\"pool\":\"p1\",\"resourceLimits\":[{\"name\":\"cpu\",\"maximum\":1}],\"claimants\":[\"19\"],\"members\":[{\"claimant\":\"19\",\"host\":\"worker1\",\"port\":50051}]}"
  let .ok json := Lean.Json.parse raw | return false
  let .ok (cfg : GroupHostConfig) := Lean.fromJson? json | return false
  cfg.quietMs == 1000 && cfg.allowDrain == true && cfg.allowReopen == true &&
    cfg.members.size == 1 &&
    match cfg.members[0]? with
    | some m => m.drainRequested == false && m.expectedWorker.isNone
    | none => false

#guard Id.run do
  let raw := "{\"postgres\":{\"serviceFile\":\"/etc/hydra-pg.conf\",\"service\":\"managed\"},\"history\":\"h1\",\"wireHistory\":\"w1\",\"scope\":\"s1\",\"pool\":\"p1\",\"resourceLimits\":[{\"name\":\"cpu\",\"maximum\":1}],\"claimants\":[\"19\"],\"members\":[{\"claimant\":\"19\",\"host\":\"worker1\",\"port\":50051,\"drainRequested\":\"nope\"}]}"
  let .ok json := Lean.Json.parse raw | return false
  match (Lean.fromJson? json : Except String GroupHostConfig) with
  | .error msg => Nat.blt 1 (msg.splitOn "members[0]: drainRequested").length
  | .ok _ => false

end Hydra.Controller.SchedulerPostgresHost.Group
