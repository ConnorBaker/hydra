module

public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public meta import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraWorkerRecovery.WorkerInstance
import HydraFoundation.Distinct
import Std.Data.HashSet
import Std.Data.HashSet.Lemmas

/-! Pure safety and configuration validation laws for the multi-host
PostgreSQL warm-pool group lifecycle controller (`PostgresHostGroup`). -/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.Agent (WorkerInstance)

private theorem allDistinctByGo_eq_true_iff {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) (i : Nat) (seen : Std.HashSet β) :
    Array.allDistinctByGo xs key i seen = true ↔
      ((xs.toList.drop i).map key).Nodup ∧
        ∀ x ∈ (xs.toList.drop i).map key, x ∉ seen := by
  fun_induction Array.allDistinctByGo xs key i seen with
  | case1 i seen h k hmem =>
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    constructor
    · intro hfalse; cases hfalse
    · rintro ⟨_, hnotmem⟩
      exfalso
      apply hnotmem k _ (Std.HashSet.mem_iff_contains.mpr hmem)
      rw [hdrop, List.map_cons]
      exact .head _
  | case2 i seen h k hmem ih =>
    rw [ih]
    have hdrop : xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
      have h' : i < xs.toList.length := by simpa using h
      simpa using List.drop_eq_getElem_cons h'
    rw [hdrop, List.map_cons, List.nodup_cons]
    simp only [List.mem_cons, forall_eq_or_imp, Std.HashSet.mem_insert, beq_iff_eq, not_or]
    have hk : k ∉ seen := by
      intro hm
      have hc := Std.HashSet.mem_iff_contains.mp hm
      simp [hmem] at hc
    constructor
    · rintro ⟨hnodup, hnotmem⟩
      refine ⟨⟨fun hm => (hnotmem k hm).1 rfl, hnodup⟩, hk, fun x hx => (hnotmem x hx).2⟩
    · rintro ⟨⟨hkm, hnodup⟩, _, hnotmem⟩
      refine ⟨hnodup, fun x hx => ⟨fun heq => hkm ?_, hnotmem x hx⟩⟩
      rw [← heq] at hx
      exact hx
  | case3 i seen h =>
    have hlen : xs.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
    simp [List.drop_eq_nil_of_le hlen]

private theorem allDistinctBy_eq_true_iff_nodup {α : Type u} {β : Type v}
    [BEq β] [LawfulBEq β] [Hashable β] [LawfulHashable β]
    (xs : Array α) (key : α → β) :
    xs.allDistinctBy key = true ↔ (xs.toList.map key).Nodup := by
  unfold Array.allDistinctBy
  rw [allDistinctByGo_eq_true_iff]
  simp [Std.HashSet.mem_iff_contains, Std.HashSet.contains_emptyWithCapacity]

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

/-- An already-matching directory entry never triggers redundant advertisement. -/
public theorem matching_directory_never_advertises
    (allowReopen allowDrain drainRequested : Bool)
    (admitted : Option WorkerInstance)
    (held : Bool)
    (live : Option WorkerInstance) :
    decideMemberAction allowReopen allowDrain drainRequested admitted held live true ≠
      .advertise := by
  unfold decideMemberAction
  cases held <;> cases drainRequested <;> cases live <;> cases admitted <;> simp
  all_goals first | (split <;> simp) | (split <;> (first | simp | (split <;> simp)))

/-- An admitted live instance whose directory entry already matches never triggers
`advertise` or `closeIdle` when not draining. -/
public theorem matching_serving_never_advertises_or_closes
    (allowReopen allowDrain : Bool)
    (held : Bool)
    (actor : WorkerInstance) :
    let act := decideMemberAction allowReopen allowDrain false (some actor) held (some actor) true
    act ≠ .advertise ∧ act ≠ .closeIdle := by
  unfold decideMemberAction
  cases held <;> simp

/-- Closing an idle slot is impossible when draining is disabled. -/
public theorem closeIdle_impossible_when_drain_disabled
    (allowReopen drainRequested : Bool)
    (admitted : Option WorkerInstance)
    (held : Bool)
    (live : Option WorkerInstance)
    (directoryMatches : Bool) :
    decideMemberAction allowReopen false drainRequested admitted held live directoryMatches ≠
      .closeIdle := by
  cases held
  · cases drainRequested <;> cases allowReopen <;> cases live <;> cases admitted <;>
      cases directoryMatches <;> simp [decideMemberAction]
    all_goals split <;> simp
  · exact held_never_closed allowReopen false drainRequested admitted live directoryMatches

/-- Closing an idle slot requires an explicit drain request. -/
public theorem closeIdle_requires_drainRequested
    (allowReopen allowDrain : Bool)
    (admitted : Option WorkerInstance)
    (held : Bool)
    (live : Option WorkerInstance)
    (directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain false admitted held live directoryMatches ≠
      .closeIdle := by
  cases held
  · cases allowReopen <;> cases live <;> cases admitted <;> cases directoryMatches <;>
      simp [decideMemberAction]
    all_goals split <;> simp
  · exact held_never_closed allowReopen allowDrain false admitted live directoryMatches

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

/-- Validated group configurations have pairwise distinct member claimants. -/
public theorem validate_ok_members_nodup {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    (c.members.toList.map (·.claimant)).Nodup :=
  (allDistinctBy_eq_true_iff_nodup c.members (·.claimant)).mp (validate_ok ok).2.2.2.1

/-- Duplicate member claimants are rejected by `GroupHostConfig.validate`. -/
public theorem duplicate_member_claimants_rejected (c : GroupHostConfig)
    (hdup : ¬ (c.members.toList.map (·.claimant)).Nodup) :
    ∃ msg, c.validate = .error msg := by
  cases hv : c.validate with
  | error msg => exact ⟨msg, rfl⟩
  | ok u =>
    cases u
    exact absurd (validate_ok_members_nodup hv) hdup

/-- Validated group configurations only reference configured claimants. -/
public theorem validate_ok_claimants_known {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    ∀ m ∈ c.members, m.claimant ∈ c.claimants := by
  intro m hm
  have hall := (validate_ok ok).2.2.2.2.2.2
  exact Array.contains_iff_mem.mp ((Array.all_eq_true_iff_forall_mem.mp hall) m hm)

/-- Any member whose claimant is outside `c.claimants` is rejected by
`GroupHostConfig.validate`. -/
public theorem unknown_member_claimant_rejected (c : GroupHostConfig) {m : HostMember}
    (hm : m ∈ c.members) (hunknown : m.claimant ∉ c.claimants) :
    ∃ msg, c.validate = .error msg := by
  cases hv : c.validate with
  | error msg => exact ⟨msg, rfl⟩
  | ok u =>
    cases u
    exact absurd (validate_ok_claimants_known hv m hm) hunknown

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

/-- A held slot never reopens to a different live instance. -/
public theorem held_slot_blocks_replacement
    (allowReopen allowDrain drainRequested : Bool)
    (admitted live : Option WorkerInstance)
    (directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain drainRequested admitted true live directoryMatches ≠
      .reopen := by
  unfold decideMemberAction
  cases admitted <;> cases live <;> simp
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
