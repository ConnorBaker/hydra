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

/-- Legacy `prejoin_recoveries` row created before `prejoin_incidents` existed. -/
public structure LegacyRecoveryRow where
  claimant : UInt64
  mode : String
  evidence : String
  operation : UInt64
  deriving DecidableEq, Repr

/-- Recorded incident row in `prejoin_incidents`. -/
public structure PrejoinIncidentRow where
  claimant : UInt64
  mode : String
  evidence : String
  neverAdmitted : Bool
  observedWorker : Option WorkerInstance
  closedIdleGate : Bool
  reconciledOps : List UInt64
  deriving DecidableEq, Repr

/-- Minimal state observed by the pre-join replay guard (Step A and Step A2). -/
public structure PrejoinGuardState where
  incidents : List PrejoinIncidentRow
  legacyRecoveries : List LegacyRecoveryRow
  admittedWorker : Option WorkerInstance
  heldGrants : List UInt64
  deriving DecidableEq, Repr

/-- Outcome returned by the pre-join replay guard. -/
public inductive PrejoinGuardResult where
  | replayed (retired reconciled : List UInt64) (closedIdleGate : Bool) (state : PrejoinGuardState)
  | proceedNewIncident
  | conflictRefused
  deriving DecidableEq, Repr

/-- Pure model of Step A (`prejoin_incidents`) and Step A2 (legacy
`prejoin_recoveries` fallback) in `recoverPrejoinHost`. -/
@[expose] public def evalPrejoinReplayGuard (s : PrejoinGuardState)
    (claimant : UInt64) (mode evidence : String) (neverAdmitted : Bool) : PrejoinGuardResult :=
  if s.incidents.any (fun r => r.claimant == claimant && r.evidence == evidence &&
      (r.mode != mode || r.neverAdmitted != neverAdmitted)) then
    .conflictRefused
  else
    match s.incidents.find? (fun r => r.claimant == claimant && r.mode == mode &&
        r.evidence == evidence && r.neverAdmitted == neverAdmitted) with
    | some inc => .replayed [] inc.reconciledOps false s
    | none =>
      if s.legacyRecoveries.any (fun r => r.claimant == claimant && r.evidence == evidence &&
          r.mode != mode) then
        .conflictRefused
      else
        let legacyOps :=
          (s.legacyRecoveries.filter fun r =>
            r.claimant == claimant && r.mode == mode && r.evidence == evidence).map (·.operation)
        if legacyOps.isEmpty then
          .proceedNewIncident
        else
          let migrated : PrejoinIncidentRow :=
            { claimant, mode, evidence, neverAdmitted
              observedWorker := none, closedIdleGate := false, reconciledOps := legacyOps }
          .replayed [] legacyOps false { s with incidents := migrated :: s.incidents }

/-- When `prejoin_incidents` lacks `(claimant, mode, evidence)` but
`prejoin_recoveries` records it with no conflicting mode, replay migrates the
incident and returns `([], legacyOps, false)` without modifying the admitted
replacement worker gate or any later held grant. -/
public theorem legacy_replay_migrates_and_preserves_gate_and_grants
    (s : PrejoinGuardState) (claimant : UInt64) (mode evidence : String) (neverAdmitted : Bool)
    (hNoIncConflict : s.incidents.any (fun r => r.claimant == claimant && r.evidence == evidence &&
        (r.mode != mode || r.neverAdmitted != neverAdmitted)) = false)
    (hNoIncMatch : s.incidents.find? (fun r => r.claimant == claimant && r.mode == mode &&
        r.evidence == evidence && r.neverAdmitted == neverAdmitted) = none)
    (hNoLegacyConflict : s.legacyRecoveries.any (fun r => r.claimant == claimant &&
        r.evidence == evidence && r.mode != mode) = false)
    (legacyOps : List UInt64)
    (hOps : (s.legacyRecoveries.filter fun r =>
        r.claimant == claimant && r.mode == mode && r.evidence == evidence).map (·.operation) =
      legacyOps)
    (hNonEmpty : legacyOps.isEmpty = false) :
    let migrated : PrejoinIncidentRow :=
      { claimant, mode, evidence, neverAdmitted
        observedWorker := none, closedIdleGate := false, reconciledOps := legacyOps }
    let s' : PrejoinGuardState := { s with incidents := migrated :: s.incidents }
    evalPrejoinReplayGuard s claimant mode evidence neverAdmitted =
        .replayed [] legacyOps false s' ∧
      s'.admittedWorker = s.admittedWorker ∧
      s'.heldGrants = s.heldGrants ∧
      evalPrejoinReplayGuard s' claimant mode evidence neverAdmitted =
        .replayed [] legacyOps false s' ∧
      evalPrejoinReplayGuard s' claimant mode evidence (!neverAdmitted) = .conflictRefused := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · unfold evalPrejoinReplayGuard
    simp [hNoIncConflict, hNoIncMatch, hNoLegacyConflict, hOps, hNonEmpty]
  · unfold evalPrejoinReplayGuard
    have hConflict' :
        ({ claimant, mode, evidence, neverAdmitted
           observedWorker := none, closedIdleGate := false, reconciledOps := legacyOps }
          :: s.incidents).any (fun r => r.claimant == claimant && r.evidence == evidence &&
            (r.mode != mode || r.neverAdmitted != neverAdmitted)) = false := by
      simp [hNoIncConflict]
    simp [hConflict']
  · unfold evalPrejoinReplayGuard
    simp

/-- A conflicting mode in `prejoin_recoveries` on the same `(claimant, evidence)`
is refused when no `prejoin_incidents` row exists yet. -/
public theorem legacy_conflicting_mode_refused
    (s : PrejoinGuardState) (claimant : UInt64) (mode evidence : String) (neverAdmitted : Bool)
    (hNoIncConflict : s.incidents.any (fun r => r.claimant == claimant && r.evidence == evidence &&
        (r.mode != mode || r.neverAdmitted != neverAdmitted)) = false)
    (hNoIncMatch : s.incidents.find? (fun r => r.claimant == claimant && r.mode == mode &&
        r.evidence == evidence && r.neverAdmitted == neverAdmitted) = none)
    (hConflict : s.legacyRecoveries.any (fun r => r.claimant == claimant &&
        r.evidence == evidence && r.mode != mode) = true) :
    evalPrejoinReplayGuard s claimant mode evidence neverAdmitted = .conflictRefused := by
  unfold evalPrejoinReplayGuard
  simp [hNoIncConflict, hNoIncMatch, hConflict]

/-- Distinct evidence for a claimant proceeds to Step B even when older legacy
rows exist for that claimant under different evidence. -/
public theorem legacy_distinct_evidence_proceeds
    (s : PrejoinGuardState) (claimant : UInt64) (mode evidence : String) (neverAdmitted : Bool)
    (hNoInc : ∀ r ∈ s.incidents, r.claimant ≠ claimant ∨ r.evidence ≠ evidence)
    (hNoLegacy : ∀ r ∈ s.legacyRecoveries, r.claimant ≠ claimant ∨ r.evidence ≠ evidence) :
    evalPrejoinReplayGuard s claimant mode evidence neverAdmitted = .proceedNewIncident := by
  unfold evalPrejoinReplayGuard
  have hIncAny : s.incidents.any (fun r => r.claimant == claimant && r.evidence == evidence &&
      (r.mode != mode || r.neverAdmitted != neverAdmitted)) = false := by
    rw [List.any_eq_false]
    intro r hr
    cases hNoInc r hr with
    | inl h => simp [h]
    | inr h => simp [h]
  have hIncFind : s.incidents.find? (fun r => r.claimant == claimant && r.mode == mode &&
      r.evidence == evidence && r.neverAdmitted == neverAdmitted) = none := by
    rw [List.find?_eq_none]
    intro r hr
    cases hNoInc r hr with
    | inl h => simp [h]
    | inr h => simp [h]
  have hLegAny : s.legacyRecoveries.any (fun r => r.claimant == claimant &&
      r.evidence == evidence && r.mode != mode) = false := by
    rw [List.any_eq_false]
    intro r hr
    cases hNoLegacy r hr with
    | inl h => simp [h]
    | inr h => simp [h]
  have hLegFilter : s.legacyRecoveries.filter (fun r => r.claimant == claimant &&
      r.mode == mode && r.evidence == evidence) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    cases hNoLegacy r hr with
    | inl h => simp [h]
    | inr h => simp [h]
  simp [hIncAny, hIncFind, hLegAny, hLegFilter]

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
