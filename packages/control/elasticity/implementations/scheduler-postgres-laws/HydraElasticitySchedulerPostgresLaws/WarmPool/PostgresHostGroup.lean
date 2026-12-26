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

private theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : Nat.digitChar a = Nat.digitChar b) : a = b := by
  have : ∀ x < 10, ∀ y < 10, Nat.digitChar x = Nat.digitChar y → x = y := by decide
  exact this a ha b hb h

private theorem toDigitsCore_append_eq (base fuel n : Nat) (ds : List Char) :
    Nat.toDigitsCore base fuel n ds = Nat.toDigitsCore base fuel n [] ++ ds := by
  induction fuel generalizing n ds with
  | zero => simp [Nat.toDigitsCore]
  | succ f ih =>
    unfold Nat.toDigitsCore
    dsimp only
    split
    · simp
    · rw [ih (n / base) (Nat.digitChar (n % base) :: ds), ih (n / base) [Nat.digitChar (n % base)]]
      simp [List.append_assoc]

private theorem toDigitsCore_eq_nil_iff (base fuel n : Nat) :
    Nat.toDigitsCore base fuel n [] = [] ↔ fuel = 0 := by
  cases fuel with
  | zero => simp [Nat.toDigitsCore]
  | succ f =>
    unfold Nat.toDigitsCore
    dsimp only
    split
    · simp
    · rw [toDigitsCore_append_eq]
      simp

private theorem toDigitsCore_10_fuel_irrel {f1 f2 n : Nat} (h1 : n < f1) (h2 : n < f2) :
    Nat.toDigitsCore 10 f1 n [] = Nat.toDigitsCore 10 f2 n [] := by
  induction f1 generalizing f2 n with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold Nat.toDigitsCore
      dsimp only
      split
      · rfl
      · rw [toDigitsCore_append_eq 10 f1 (n / 10) [Nat.digitChar (n % 10)],
            toDigitsCore_append_eq 10 f2 (n / 10) [Nat.digitChar (n % 10)]]
        congr 1
        exact ih (by omega) (by omega)

private theorem toDigits_10_inj_aux (f : Nat) : ∀ {a b : Nat},
    a < f → b < f → Nat.toDigitsCore 10 f a [] = Nat.toDigitsCore 10 f b [] → a = b := by
  induction f with
  | zero => intro a _ ha; omega
  | succ f ih =>
    intro a b ha hb h
    unfold Nat.toDigitsCore at h
    dsimp only at h
    split at h <;> split at h
    · rename_i ha0 hb0
      simp only [List.cons.injEq, and_true] at h
      have hda := digitChar_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) h
      omega
    · rename_i ha0 hb0
      rw [toDigitsCore_append_eq] at h
      have hne : Nat.toDigitsCore 10 f (b / 10) [] ≠ [] := by
        intro he
        have := (toDigitsCore_eq_nil_iff 10 f (b / 10)).mp he
        subst this
        omega
      cases hd : Nat.toDigitsCore 10 f (b / 10) [] with
      | nil => exact absurd hd hne
      | cons x xs =>
        rw [hd] at h
        simp only [List.cons_append, List.cons.injEq] at h
        cases xs <;> simp at h
    · rename_i ha0 hb0
      rw [toDigitsCore_append_eq] at h
      have hne : Nat.toDigitsCore 10 f (a / 10) [] ≠ [] := by
        intro he
        have := (toDigitsCore_eq_nil_iff 10 f (a / 10)).mp he
        subst this
        omega
      cases hd : Nat.toDigitsCore 10 f (a / 10) [] with
      | nil => exact absurd hd hne
      | cons x xs =>
        rw [hd] at h
        simp only [List.cons_append, List.cons.injEq] at h
        cases xs <;> simp at h
    · rename_i ha0 hb0
      rw [toDigitsCore_append_eq 10 f (a / 10) [Nat.digitChar (a % 10)],
          toDigitsCore_append_eq 10 f (b / 10) [Nat.digitChar (b % 10)]] at h
      have hinit : Nat.toDigitsCore 10 f (a / 10) [] = Nat.toDigitsCore 10 f (b / 10) [] :=
        List.append_inj_left' h (by simp)
      have hlast : [Nat.digitChar (a % 10)] = [Nat.digitChar (b % 10)] :=
        List.append_inj_right' h (by simp)
      have hlast' : Nat.digitChar (a % 10) = Nat.digitChar (b % 10) := by
        simpa using hlast
      have hmod := digitChar_inj (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide)) hlast'
      have hdiv := ih (by omega) (by omega) hinit
      omega

private theorem nat_repr_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have hl : Nat.toDigits 10 a = Nat.toDigits 10 b := by
    have := congrArg String.toList h
    change (String.ofList (Nat.toDigits 10 a)).toList = (String.ofList (Nat.toDigits 10 b)).toList at this
    simpa [String.toList_ofList] using this
  change Nat.toDigitsCore 10 (a + 1) a [] = Nat.toDigitsCore 10 (b + 1) b [] at hl
  let f := max a b + 1
  have ha : Nat.toDigitsCore 10 (a + 1) a [] = Nat.toDigitsCore 10 f a [] :=
    toDigitsCore_10_fuel_irrel (by omega) (by omega)
  have hb : Nat.toDigitsCore 10 (b + 1) b [] = Nat.toDigitsCore 10 f b [] :=
    toDigitsCore_10_fuel_irrel (by omega) (by omega)
  rw [ha, hb] at hl
  exact toDigits_10_inj_aux f (by omega) (by omega) hl

private theorem toDigitsCore_no_dash (fuel n : Nat) (acc : List Char)
    (hacc : '-' ∉ acc) : '-' ∉ Nat.toDigitsCore 10 fuel n acc := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ f ih =>
    unfold Nat.toDigitsCore
    dsimp only
    have hd : Nat.digitChar (n % 10) ≠ '-' := by
      have : ∀ d < 10, Nat.digitChar d ≠ '-' := by decide
      exact this (n % 10) (Nat.mod_lt n (by decide))
    split
    · simp [List.mem_cons, hd.symm, hacc]
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) (by simp [hd.symm, hacc])

private theorem nat_toString_no_dash (n : Nat) : '-' ∉ (toString n).toList := by
  change '-' ∉ (String.ofList (Nat.toDigits 10 n)).toList
  rw [String.toList_ofList]
  exact toDigitsCore_no_dash (n + 1) n [] (by simp)

private theorem takeWhile_ne_dash_append (l r : List Char) (hno : '-' ∉ l) :
    (l ++ '-' :: r).takeWhile (· != '-') = l := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc : c ≠ '-' := fun h => hno (by simp [h])
    have hcs : '-' ∉ cs := fun h => hno (by simp [h])
    simp [hc, ih hcs]

private theorem mintActivationToken_seq_inj (claimant : UInt64) (actor : WorkerInstance)
    {n₁ n₂ : Nat}
    (h : mintActivationToken claimant n₁ actor = mintActivationToken claimant n₂ actor) :
    n₁ = n₂ := by
  unfold mintActivationToken at h
  have hlist :
      ("act-" ++ toString claimant ++ "-" ++ toString n₁ ++ "-" ++
          Vir.sha256 (s!"{actor.text}:{n₁}").toUTF8).toList =
      ("act-" ++ toString claimant ++ "-" ++ toString n₂ ++ "-" ++
          Vir.sha256 (s!"{actor.text}:{n₂}").toUTF8).toList :=
    congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hlist
  have h1 := List.append_cancel_left hlist
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := congrArg (List.takeWhile (· != '-')) h3
  have hd : ("-" : String).toList = ['-'] := by decide
  rw [hd] at h4
  simp only [List.singleton_append] at h4
  rw [takeWhile_ne_dash_append _ _ (nat_toString_no_dash n₁),
      takeWhile_ne_dash_append _ _ (nat_toString_no_dash n₂)] at h4
  exact nat_repr_inj (String.toList_inj.mp h4)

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
  · rename_i hCond
    cases hAct
    have hParts :
        s.admitted = some actor ∧
        s.activated = false ∧
        s.activationToken = some token ∧
        generation = generation ∧
        currentRevision = revision := by
      simpa [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, and_assoc] using hCond
    unfold ActivationState.replayActivated
    simp [hParts.1, hParts.2.2.1, hRev, hGen]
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
    {tx : Hydra.Sql.Postgres.Transaction} {fleet : WarmPool.Postgres.Config}
    {configuredBarrier : Option Bool} {memberHost : String} {memberPort : Nat}
    {memberDrainRequested : Bool} {memberExpectedWorker : Option WorkerInstance}
    {binding : ActivationBinding} {out : ActivationOutcome} {s t : World}
    (ok : activateGroupMemberOutcome tx fleet configuredBarrier memberHost memberPort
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
      checkBarrierCompat tx configuredBarrier s = .ok true u1 ∧
      WarmPool.Postgres.bind fleet .managedWarm u1 = .ok b u2 ∧
      ExecutorDirectory.Postgres.pinMatchSql
        ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩ = .ok pinPred := by
  apply Triple.of_ok ok
  unfold activateGroupMemberOutcome throwHostGroup
  vcgen
  all_goals
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true'] at *
    subst out
    subst_vars
    first
      | rfl
      | assumption
      | (exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›⟩)
      | (by_cases h : memberDrainRequested <;> simp_all)

/-- JSON wrapper corollary: successful `activateGroupMemberCore` produces the
exact `Lean.toJson` encoding of a refined `ActivationOutcome`. -/
public theorem activateGroupMemberCore_refines
    {tx : Hydra.Sql.Postgres.Transaction} {fleet : WarmPool.Postgres.Config}
    {configuredBarrier : Option Bool} {memberHost : String} {memberPort : Nat}
    {memberDrainRequested : Bool} {memberExpectedWorker : Option WorkerInstance}
    {binding : ActivationBinding} {json : Lean.Json} {s t : World}
    (ok : activateGroupMemberCore tx fleet configuredBarrier memberHost memberPort
      memberDrainRequested memberExpectedWorker binding s = .ok json t) :
    ∃ out : ActivationOutcome,
      activateGroupMemberOutcome tx fleet configuredBarrier memberHost memberPort
        memberDrainRequested memberExpectedWorker binding s = .ok out t ∧
      json = Lean.toJson out := by
  unfold activateGroupMemberCore at ok
  rw [map_eq_pure_bind] at ok
  obtain ⟨out, u, hout, hpure⟩ := EIO.bind_ok ok
  rw [EIO.pure_eq] at hpure
  cases hpure
  exact ⟨out, hout, rfl⟩

end ActivationRefinement

end Hydra.Controller.SchedulerPostgresHost.Group
