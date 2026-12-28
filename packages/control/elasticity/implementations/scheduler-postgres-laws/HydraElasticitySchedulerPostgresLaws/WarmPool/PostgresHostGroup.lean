module

public import HydraElasticitySchedulerPostgres.GroupFleet.Runtime
public import HydraElasticitySchedulerPostgresLaws.WarmPool.Incident
public import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public meta import HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
public import HydraFoundationProof.WP.Guard
public import HydraWorkerRecovery.WorkerInstance
import all HydraElasticitySchedulerPostgres.WarmPool.HostGroupActivation
import all HydraElasticitySchedulerPostgres.WarmPool.PostgresHostGroup
import HydraFoundationProof.Distinct
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-! Safety of the elected warm-pool controller. The open specifications below
require a retained writer; client traces alone cannot establish commit. -/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.Agent (WorkerInstance)

/-- A held claimant slot is never closed by member reconciliation. -/
public theorem held_never_closed
    (allowReopen allowDrain drainRequested : Bool)
    (admitted live : Option WorkerInstance)
    (directoryMatches : Bool) :
    decideMemberAction allowReopen allowDrain drainRequested admitted true live directoryMatches ≠
      .closeIdle := by
  unfold decideMemberAction; grind

private theorem validate_ok {c : GroupHostConfig} (ok : c.validate = .ok ()) :
    c.members.allDistinctBy (·.claimant) = true := by
  simp only [GroupHostConfig.validate] at ok
  grind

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
  unfold decideMemberAction; grind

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
  simp [ActivationState.activateFresh, apply_ite Option.isSome, and_assoc]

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

open Hydra.WP Std.WP
open Lean (Json toJson)
open Hydra.Completion ResourceReservedPostgres
open Hydra.Agent.Recovery
open Hydra.Agent.Control (DispatchHandle)

section Election
set_option experimental.vcgen true

private theorem required_member {cfg : GroupHostConfig} {who m s t} (ok : cfg.requireMember who s = .ok m t) :
    cfg.validate = .ok () ∧ cfg.members.find? (·.claimant == who) = some m := by
  apply Triple.of_ok ok; unfold GroupHostConfig.requireMember; vcgen <;> grind

/-- Both sides of the election hook agree on gate, grant count, directory
revision and actor. Success required an instance probe, not mere reachability. -/
public theorem registered_under_election {psql cfg who actor advertise hook s result t}
    (ok : registerGroupMemberWithHook psql cfg who actor advertise hook s = .ok result t) :
    let fleet := cfg.toWarmFleet
    let role := ExecutorDirectory.Role.realization who
    ∃ m : HostMember, ∃ provider x i obs p q a before b pre scaler c u v demand w after z,
      cfg.validate = .ok () ∧
      ExecutorDirectory.Postgres.openWith (cfg.postgres.connection psql).transaction
        ⟨"hydra_resource_reserved", cfg.wireHistory, cfg.scope⟩ x = .ok provider p ∧
      WarmPool.Postgres.Managed.installation fleet p = .ok i q ∧
      i.inspect (cfg.postgres.connection psql).transaction q = .ok obs a ∧
      (∃ row, obs.find? (fun o => o.1 == who) = some row ∧ row.2.2 = demand) ∧
      provider.read a = .ok before b ∧ provider.read w = .ok after z ∧
      after.revision role = before.revision role ∧
      (after.lookup role).map (·.worker) = (before.lookup role).map (·.worker) ∧
      cfg.members.find? (·.claimant == who) = some m ∧ m.drainRequested = false ∧
      m.expectedWorker.any (· != actor) = false ∧
      Hydra.Agent.Grpc.RouteCheck.clientInstance
        ⟨m.host, m.port.toUInt16, m.timeoutMs.getD 5000⟩ (fleet.route who) actor b = .ok true pre ∧
      hook pre = .ok () c ∧
      WarmPool.Postgres.Managed.Election.acquire (cfg.postgres.connection psql).transaction
        fleet cfg.quietMs c = .ok (some scaler) u ∧
      scaler.checkUsable u = .ok () v ∧
      scaler.ledger.observe who v = .ok demand w ∧ demand.charged = false ∧
      demand.admitted.any (· != actor) = false := by
  unfold registerGroupMemberWithHook at ok
  obtain ⟨m, _, found, ok⟩ := EIO.bind_ok ok
  obtain ⟨drain, ok⟩ := EIO.if_throw_ok ok
  obtain ⟨expected, ok⟩ := EIO.if_throw_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, directory, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, installed, ok⟩ := EIO.bind_ok ok
  obtain ⟨obs, _, inspected, ok⟩ := EIO.bind_ok ok
  cases hp : obs.find? (fun inv => inv.1 == who) with
  | none => rw [hp] at ok; exact (EIO.throw_ok_absurd ok).elim
  | some row =>
    obtain ⟨_, _, prev⟩ := row
    rw [hp] at ok
    obtain ⟨prevHeld, ok⟩ := EIO.if_throw_ok ok
    obtain ⟨_, ok⟩ := EIO.if_throw_ok ok
    obtain ⟨_, ok⟩ := EIO.if_throw_ok ok
    obtain ⟨before, _, preRead, ok⟩ := EIO.bind_ok ok
    obtain ⟨yes, _, live, ok⟩ := EIO.bind_ok ok
    obtain ⟨rfl, ok⟩ := EIO.unless_throw_ok ok
    obtain ⟨_, _, pause, ok⟩ := EIO.bind_ok ok
    obtain ⟨elected, _, acquired, ok⟩ := EIO.bind_ok ok
    cases elected with
    | none => exact (EIO.throw_ok_absurd ok).elim
    | some owner =>
      obtain ⟨_, _, usable, ok⟩ := EIO.bind_ok ok
      obtain ⟨demand, _, read, ok⟩ := EIO.bind_ok ok
      obtain ⟨held, ok⟩ := EIO.if_throw_ok ok
      obtain ⟨same, ok⟩ := EIO.if_throw_ok ok
      obtain ⟨dir, _, postRead, ok⟩ := EIO.bind_ok ok
      cases hd : dir.observation (.realization who) with
      | mk hist rev entry =>
        rw [hd] at ok
        obtain ⟨stable, _⟩ := EIO.if_throw_ok ok
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at stable
        simp only [ExecutorDirectory.Snapshot.observation, ExecutorDirectory.Observation.mk.injEq] at hd
        have eq : prev = demand := by
          cases prev; cases demand; grind
        exact ⟨m, _, _, _, _, _, _, _, before, _, _, owner, _, _, _, demand, _, dir, _, (required_member found).1,
          directory, installed, inspected, ⟨_, hp, eq⟩, preRead, postRead,
          hd.2.1.trans stable.1.2, hd.2.2 ▸ stable.2, (required_member found).2, Bool.eq_false_iff.mpr drain,
          Bool.eq_false_iff.mpr expected, live, pause, acquired, usable, read,
          Bool.eq_false_iff.mpr held, Bool.eq_false_iff.mpr same⟩

/-- A targeted drain must win election, observe an idle claimant and respect
any expected invocation before proceeding. No peer probe is on this path. -/
public theorem drained_under_election {psql cfg who s result t}
    (ok : drainGroupMember psql cfg who s = .ok result t) :
    let tx := (cfg.postgres.connection psql).transaction
    ∃ m : HostMember, ∃ a has b scaler u v demand w,
      cfg.validate = .ok () ∧ cfg.members.find? (·.claimant == who) = some m ∧ cfg.allowDrain = true ∧
      checkBarrierCompat tx cfg.workerActivationBarrier a = .ok has b ∧
      WarmPool.Postgres.Managed.Election.acquire tx cfg.toWarmFleet cfg.quietMs b = .ok (some scaler) u ∧
      scaler.checkUsable u = .ok () v ∧ scaler.ledger.observe who v = .ok demand w ∧
      demand.charged = false ∧ ∀ actor, demand.admitted = some actor → m.expectedWorker.any (· != actor) = false := by
  unfold drainGroupMember at ok
  obtain ⟨m, _, found, ok⟩ := EIO.bind_ok ok
  obtain ⟨allows, ok⟩ := EIO.unless_throw_ok ok
  obtain ⟨_, _, compat, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, barrier, done⟩ := EIO.bind_ok compat
  obtain ⟨_, rfl⟩ := EIO.pure_ok done
  obtain ⟨acquired, _, elected, ok⟩ := EIO.bind_ok ok
  cases acquired with
  | none => exact (EIO.throw_ok_absurd ok).elim
  | some scaler =>
    obtain ⟨_, _, usable, ok⟩ := EIO.bind_ok ok
    obtain ⟨demand, _, seen, ok⟩ := EIO.bind_ok ok
    obtain ⟨idle, ok⟩ := EIO.if_throw_ok ok
    refine ⟨m, _, _, _, scaler, _, _, _, _, (required_member found).1, (required_member found).2,
      allows, barrier, elected, usable, seen, Bool.eq_false_iff.mpr idle, ?_⟩
    intro actor adm
    cases h : m.expectedWorker with
    | none => rfl
    | some expected =>
      rw [h, adm] at ok
      obtain ⟨agrees, _⟩ := EIO.if_throw_ok ok
      have eq : actor = expected := not_not.mp (bne_iff_ne.not.mp agrees)
      simp [eq]

/-- In the routine pass the comparison happens after inspection. A missed
comparison returns immediately at that boundary, without a gate command. -/
public theorem routine_election_cut {psql cfg s reply t} (ok : runGroupElection psql cfg s = .ok reply t) :
    let tx := (cfg.postgres.connection psql).transaction
    ∃ inst obs a b c f elected z,
      WarmPool.Postgres.Managed.installation cfg.toWarmFleet a = .ok inst b ∧
      inst.inspect tx b = .ok obs c ∧
      WarmPool.Postgres.Managed.Election.acquire tx cfg.toWarmFleet cfg.quietMs f = .ok elected z ∧
      (elected = none → t = z ∧ reply = Json.mkObj [("status", .str "not_elected"),
        ("outcomeClass", .str "election_missed"), ("elected", toJson false),
        ("reason", .str "contested_or_superseded"), ("pool", .str cfg.pool), ("history", .str cfg.history)]) := by
  unfold runGroupElection at ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  unfold reconcileGroup at ok
  obtain ⟨_, _, installed, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, inspected, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨_, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨⟨_, _⟩, _, _, ok⟩ := EIO.bind_ok ok
  obtain ⟨elected, _, election, ok⟩ := EIO.bind_ok ok
  refine ⟨_, _, _, _, _, _, _, _, installed, inspected, election, ?_⟩
  rintro rfl
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
  exact ⟨rfl, rfl⟩

/-- Even the cold-reservation path cannot treat a pending opening as dormant. -/
public theorem pending_route_disabled {route f p gate rev w h port d r s t}
    (ok : GroupFleet.parseGroupRouteStatusRow route f p gate rev w h port d "0" s = .ok r t) :
    r.1 = .disabled := by
  apply Triple.of_ok ok; unfold GroupFleet.parseGroupRouteStatusRow; vcgen <;> grind

end Election

/-- Attempted mutation dominates even an apparent pre-write or election refusal. -/
public theorem attempted_write_uncertain (err : IO.Error) :
    classifyHostGroupError true err = .uncertainGateWrite err.toString := by
  simp [classifyHostGroupError]

/-- Distinguish the same refusal before and after dispatch. -/
public theorem refusal_depends_on_dispatch (err : IO.Error)
    (certain : err.toString.contains "uncertain warm gate write" = false)
    (noTag : err.toString.contains "[election_missed]" = false)
    (noPrefix : err.toString.startsWith "[election_missed]" = false) :
    (classifyHostGroupError false err).tag = "known_refusal" ∧
    (classifyHostGroupError true err).tag = "uncertain_gate_write" := by
  simp [classifyHostGroupError, certain, noTag, noPrefix]
  exact ⟨rfl, rfl⟩

/-- Same actor, revision and grant count do not rescue a stale opening. The
new token works in precisely the situation where the old one fails. -/
public theorem reopen_requires_new_token (s : ActivationState) (who : UInt64)
    (actor : WorkerInstance) (host : String) (port generation revision : Nat) :
    let next := s.close.reopen who actor
    let activate := fun tok => next.activateFresh actor host port generation revision tok generation revision
    activate (mintActivationToken who s.openingSeq actor) = none ∧
      (activate (mintActivationToken who (s.openingSeq + 1) actor)).isSome := by
  have h := (close_reopen_advances_seq_and_invalidates_token s who actor).2.2.2 _ (Nat.le_refl _)
  dsimp only
  constructor
  · simp [ActivationState.activateFresh, h]
  · simp [activateFresh_isSome_iff, ActivationState.close, ActivationState.reopen]

/-- After a lost activation reply it is wrong to reconstruct the binding from
current grant count. Exactly the retained generation replays at the same route. -/
public theorem replay_pins_generation {s activated : ActivationState} {actor host port g rev tok}
    (fresh : s.activateFresh actor host port g rev tok g rev = some activated)
    (now supplied : Nat) :
    activated.replayActivated actor host port supplied rev tok now rev = true ↔
      supplied = g ∧ g ≤ now := by
  unfold ActivationState.activateFresh at fresh
  split at fresh
  · cases fresh
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    simp only [ActivationState.replayActivated, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq, decide_eq_true_eq]
    grind
  · contradiction

/-- With a matching directory the pending opening publishes the binding for
retention, but is still blocked even with a perfectly live peer. -/
public theorem pending_binding (fleet : WarmPool.Postgres.Config) (who : UInt64)
    (actor : WorkerInstance) (host : String) (port g rev : Nat) (tok : String)
    (row : ActivationRow) (pending : row.activated = false) (token : row.activationToken = some tok) :
    let fields := activationMemberFields true (some row) (some fleet) who host port g rev (some actor) true
    fields.1 = false ∧
      ("activationBinding", toJson (⟨fleet.pool, fleet.history, fleet.wireHistory, fleet.scope,
        who, actor, host, port, g, rev, tok⟩ : ActivationBinding)) ∈ fields.2 ∧
      WarmPool.diagnoseHostMember true true false (some actor) false g (some actor) true
        true false true (some actor) (some actor) (!fields.1) = [.activationPending] := by
  simp [activationMemberFields, pending, token, WarmPool.diagnoseHostMember]

/-! External interpretations of *one* retained fleet. `cut s t` gives adjacent
writer images for the relevant comparison (equal on pre-write failure), even
for a hidden commit. It must include a late commit on reply loss, not sample
an arbitrary pair of client reads. `faultFree` selects well-formed requests
on installed, compatible fleets with no transport/codec fault, lost response,
external SQL fault, election loss or supervisor failure. It excludes no policy refusal.
Outside these rounds the safety clauses still include ambiguous outcomes.
These are refinement obligations, not assumptions about arbitrary SQL runners. -/

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Launch" => DispatchHandle → Permission × Option RetainedManagedClaim
variable (cut : World → World → World × World) (faultFree : World → World → Prop)
  (gate : World → UInt64 → ActivationState) (grants : World → Ledger)
  (held : World → Finset HeldPage.Row) (launch : World → Launch)
  (directory : World → ExecutorDirectory.Snapshot ExecutorDirectory.Address)
  (generation : World → UInt64 → Nat)

/-- OPEN. A competing routine election may invalidate the targeted owner.
Only the current epoch may close the expected idle gate; even a lost reply
cannot change a peer, consume a grant or release a slot. Compare at close,
not at the later return of either process. `issuer` records the epoch
on the actual close command, not merely an election attempt. -/
public def TargetedDrain (psql : System.FilePath) (cfg : GroupHostConfig)
    (epoch : World → Nat) (issuer : World → World → Option Nat) : Prop :=
  ∀ who m s result t, cfg.members.find? (·.claimant == who) = some m →
    (drainGroupMember psql cfg who).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let idle := cfg.allowDrain = true ∧ (∀ r ∈ held u, r.call.request.claimant ≠ who) ∧
      ∀ actor, (gate u who).admitted = some actor → m.expectedWorker.any (· != actor) = false
    directory v = directory u ∧ grants v = grants u ∧ held v = held u ∧ launch v = launch u ∧
    (gate v = gate u ∨ (idle ∧ issuer s t = some (epoch u) ∧
      gate v = Function.update (gate u) who (gate u who).close)) ∧
    (result.isOk = true → idle ∧ (gate v who).admitted = none) ∧
    (faultFree s t → idle → result.isOk = true) ∧
    (∀ err, result = .error err → err.toString.startsWith "[election_missed]" = true → issuer s t = none)

/-- OPEN. New registration under an installed barrier. The worker was
previously closed. `ready` means a configured, policy-permitted idle
member with a confirmed route and refreshable directory, stable until the
reply. Outside that case directory advertisement may fail after opening,
or another supervisor may activate before sampling. This compares gate
commit only; no inference of pending status at the later post-read. -/
public def RegisterPending (psql : System.FilePath) (cfg : GroupHostConfig)
    (ready : World → World → UInt64 → WorkerInstance → Prop) : Prop :=
  ∀ who actor s result t,
    (registerGroupMember psql cfg who actor true).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    (gate u who).admitted = none →
    let opened := Function.update (gate u) who ((gate u who).reopen who actor)
    held v = held u ∧ launch v = launch u ∧ grants v = grants u ∧ generation v = generation u ∧
    (gate v = opened → ∀ row ∈ held u, row.call.request.claimant ≠ who) ∧
    (faultFree s t → ready s t who actor → ∃ reply, result = .ok reply ∧
      reply.getObjVal? "directoryMatches" = .ok (.bool true)) ∧
    match result with
    | .error _ => gate v = gate u ∨ gate v = opened
    | .ok reply => gate v = opened ∧
        reply.getObjVal? "claimant" = .ok (toJson who) ∧ reply.getObjVal? "reopened" = .ok (.bool true)

/-- OPEN. An off-host witness for a *stable*, pending opening can be recovered
by another supervisor before activation. The gate, directory and activation
row must not change between inspection statements. A probe is not evidence
of those conditions. The stable interval can start after supervisor loss. -/
public def InspectPending (psql : System.FilePath) (cfg : GroupHostConfig)
    (stable : World → World → Prop) : Prop :=
  ∀ who m actor s result t,
    cfg.members.find? (·.claimant == who) = some m →
    (inspectGroup psql cfg).toBaseIO s = .mk result t → stable s t →
    (gate s who).admitted = some actor → (gate s who).activated = false →
    (directory s).lookup (.realization who) = some ⟨actor, ⟨m.host, m.port⟩, false⟩ →
    (faultFree s t → result.isOk = true) ∧
    ∀ reply, result = .ok reply → ∃ members member,
      reply.getObjValAs? (Array Json) "members" = .ok members ∧
      members.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some who) = some member ∧
      member.getObjVal? "readyForLaunch" = .ok (.bool false) ∧
      member.getObjVal? "activated" = .ok (.bool false) ∧
      member.getObjVal? "activationBinding" = .ok (toJson (⟨cfg.pool, cfg.history, cfg.wireHistory,
        cfg.scope, who, actor, m.host, m.port, generation s who, (directory s).revision (.realization who),
        mintActivationToken who (gate s who).openingSeq actor⟩ : ActivationBinding))

section Recovery
local notation "Archive" => World → UInt64 → String → Option (ActivationBinding × Finset HeldPage.Row)
variable (saved : Archive) (submitted : World → ActivationBinding → Prop)
  (later : World → World → Prop) (charges : World → Finset HeldPage.Row)

/-- OPEN. Every actual controller submission, including standby replay,
has an earlier successful inspection of this same pending opening. The
external controller compares the complete independent charge inventory,
retains the original count from the closed intent, and preserves this
archive through every later cut, including restart. `later` includes
hidden commits; `charges` is independent of the grant ledger. -/
public def RetainBeforeActivation (psql : System.FilePath) (cfg : GroupHostConfig)
    (intent : World → UInt64 → Option (WorkerInstance × Nat)) : Prop :=
  ∀ b s result t, submitted s b →
    (activateGroupMember psql cfg b).toBaseIO s = .mk result t →
    let who := b.claimant
    ∃ closed x reply y members member archive,
      later closed x ∧ (gate closed who).admitted = none ∧
      intent closed who = some (b.actor, b.generation) ∧ generation closed who = b.generation ∧
      inspectGroup psql cfg x = .ok reply y ∧ later y archive ∧ later archive s ∧
      reply.getObjValAs? (Array Json) "members" = .ok members ∧
      members.find? (fun j => (j.getObjValAs? UInt64 "claimant").toOption == some who) = some member ∧
      member.getObjVal? "activationBinding" = .ok (toJson b) ∧
      member.getObjVal? "readyForLaunch" = .ok (.bool false) ∧
      member.getObjVal? "held" = .ok (.bool false) ∧
      (gate x who).admitted = some b.actor ∧ (gate x who).activationToken = some b.activationToken ∧
      (gate x who).activated = false ∧ generation x who = b.generation ∧
      charges closed = held closed ∧ charges x = held x ∧ charges archive = held archive ∧
      (directory x).revision (.realization who) = b.directoryRevision ∧
      (directory x).lookup (.realization who) = some ⟨b.actor, ⟨b.host, b.port⟩, false⟩ ∧
      (∀ row ∈ held x, row.call.request.claimant ≠ who) ∧
      (∀ z, z = archive ∨ z = s ∨ z = t ∨ later archive z →
        saved z who b.activationToken = some (b, held x))

/-- OPEN. `loss` marks actual supervisor exits just after registration,
archive, or activation commit; the latter two flags denote which writes
committed, independently of reply delivery. `resume` designates the fresh
standby after recovery of the same route and opening. Require progress on
a fault-free opportunity, including grant(s) before reply. Account for
current holds separately from the retained pre-activation inventory.
`expected crash u` is the supervisor's independent inventory of designated
pending dispatches at readback, including intervening grants. Superseded
holds still need receipts and charges, but are not expected winners.
This acceptance schedule keeps new work pending through readback. -/
public def StandbyReadback (psql : System.FilePath) (cfg : GroupHostConfig)
    (loss : World → ActivationBinding → Bool → Bool → Prop) (resume : World → World)
    (available : World → Prop) (expected : World → World → Finset DispatchHandle) : Prop :=
  ∀ crash b archived activated, loss crash b archived activated →
    let who := b.claimant
    let standby := resume crash
    let record := saved crash who b.activationToken
    (activated = true → archived = true) ∧
    (archived = true → ∃ rows, record = some (b, rows) ∧ saved standby who b.activationToken = record ∧
      ∀ z, later crash z → saved z who b.activationToken = record) ∧
    (gate crash who).admitted = some b.actor ∧
    (gate crash who).activated = activated ∧ (gate crash who).activationToken = some b.activationToken ∧
    (activated = false → generation crash who = b.generation) ∧
    (available standby → ∃ s reply t rows,
      later standby s ∧ submitted s b ∧ saved s who b.activationToken = some (b, rows) ∧
      (if archived then record = some (b, rows) else
        ∃ x report y, later standby x ∧ inspectGroup psql cfg x = .ok report y ∧ later y s ∧
          ∃ members member, report.getObjValAs? (Array Json) "members" = .ok members ∧
            member ∈ members ∧ member.getObjVal? "activationBinding" = .ok (toJson b)) ∧
      activateGroupMember psql cfg b s = .ok reply t ∧
      let (u, v) := cut s t
      reply.getObjVal? "replayed" = .ok (.bool activated) ∧
      reply.getObjVal? "activationToken" = .ok (.str b.activationToken) ∧
      reply.getObjVal? "actor" = .ok (.str b.actor.text) ∧
      reply.getObjVal? "activatedGeneration" = .ok (toJson b.generation) ∧
      reply.getObjVal? "currentGeneration" = .ok (toJson (generation u who)) ∧
      b.generation ≤ generation crash who ∧ generation crash who ≤ generation standby who ∧
      generation standby who ≤ generation u who ∧ generation v = generation u ∧
      (gate v who).replayActivated b.actor b.host b.port b.generation b.directoryRevision
        b.activationToken (generation v who) (directory v |>.revision (.realization who)) = true ∧
      held v = held u ∧ grants v = grants u ∧ launch v = launch u ∧
      charges u = held u ∧ charges v = held v ∧
      (∀ row ∈ held u, row.call.request.claimant = who → b.generation < generation u who) ∧
      ((generation u who = b.generation ∧ ∀ d ∈ expected crash u, d.claimant ≠ who) ∨
       (b.generation < generation u who ∧ ∃ d ∈ expected crash u, d.claimant = who)) ∧
      (∀ d ∈ expected crash u, (grants v).pendingDispatch d.key = some d.dispatch ∧
        ∃ row ∈ held v, row.call.handle row.assignment = d) ∧
      (∀ row ∈ held v, (grants v).records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩))

/-- Equal historical receipts cannot mask a wrong winning operation. -/
public theorem wrong_winner_preserves_receipt (before after : Ledger) (d : DispatchHandle)
    (same : before.records = after.records) (wrong : after.latest d.key ≠ some d.operation) :
    (∀ request, before.lookupGrantReceipt d.key d.operation request =
      after.lookupGrantReceipt d.key d.operation request) ∧ after.pendingDispatch d.key ≠ some d.dispatch := by
  exact ⟨fun _ => by simp only [GrantRecovery.State.lookupGrantReceipt, same],
    fun h => wrong (GrantRecovery.State.pending_iff_record.mp h).2.1⟩

end Recovery

/-- OPEN. Compare the retained intent against the locked row and current
non-draining directory. Exact retry reads the original generation, not a
second activation. Faults can hide a fresh commit, never a partial change.
Use a compatible configured member on the pinned barrier fleet. -/
public def ActivateOpening (svc : Hydra.Sql.Postgres.Service) (fleet : WarmPool.Postgres.Config) : Prop :=
  ∀ b : ActivationBinding, ∀ s result t,
    (activateGroupMemberOutcome svc fleet (some true) b.host b.port false (some b.actor) b).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let state := gate u b.claimant
    let count := generation u b.claimant
    let role := ExecutorDirectory.Role.realization b.claimant
    let rev := (directory u).revision role
    let route := b.pool = fleet.pool ∧ b.history = fleet.history ∧ b.scope = fleet.scope ∧
      b.wireHistory = fleet.wireHistory ∧ b.claimant ∈ fleet.claimants ∧
      (directory u).lookup role = some ⟨b.actor, ⟨b.host, b.port⟩, false⟩
    let fresh := state.activateFresh b.actor b.host b.port b.generation b.directoryRevision b.activationToken count rev
    let replay := state.replayActivated b.actor b.host b.port b.generation b.directoryRevision b.activationToken count rev
    let committed := ∃ next, fresh = some next ∧ gate v = Function.update (gate u) b.claimant next
    held v = held u ∧ grants v = grants u ∧ launch v = launch u ∧ directory v = directory u ∧
    generation v = generation u ∧
    match result with
    | .ok out => route ∧ out.currentGeneration = count ∧ out.activatedGeneration = b.generation ∧
        (if out.replayed then replay = true ∧ gate v = gate u else committed)
    | .error _ => (gate v = gate u ∨ (route ∧ committed)) ∧
        (faultFree s t → route → fresh = none ∧ replay = false)

/-- Every fresh offer consumes the descriptor's exact vector, against the
writer's complete remaining set (including superseded and unrelated holds).
Limits here and below are in the protected pool's canonical order. -/
public def Fits (limits : Array ResourceReservation.Limit) (rows : Finset HeldPage.Row) : Prop :=
  Hydra.Capacity.withinCapacity (fun i : Fin limits.size => limits[i].maximum)
    (fun row : HeldPage.Row => fun i => (row.charges.getD i.val none).getD 0) rows

/-- The gate comparison common to the protected grant and Start writers;
this is not the controller's earlier observation of route eligibility. -/
public def Active (state : ActivationState) (actor : WorkerInstance) : Prop :=
  state.admitted = some actor ∧ state.activated = true ∧ state.activatedInstance = some actor

/-- OPEN. Even a direct grant request must pass the installed trigger.
The scope is a single `record_grant_request`, not arbitrary administrative SQL. -/
public def GrantFence (tx : Hydra.Sql.Postgres.Transaction) : Prop :=
  ∀ (call : Decision.Call) s result t,
    let grant := Postgres.grantQuery call.key call.operation call.request
      (Hydra.Sql.Postgres.PgHex.ofUtf8 call.request.descriptor)
    let sql := grant.replace "hydra_completion." (table ++ ".")
    (tx sql false).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    ((grants u).records (call.key, call.operation) = none →
      (grants u).authority call.key = .pending call.request.expected →
      (¬ ∃ actor, Active (gate u call.request.claimant) actor) →
      result.isOk = false ∧ grants v = grants u ∧ held v = held u ∧ launch v = launch u ∧
      (faultFree s t → ∃ err, result = .error err ∧
        Hydra.Sql.extractAppCode err.toString = some .activationBarrierRefused ∧
        err.toString.contains "hydra_activation_barrier_refused" = true)) ∧
    ∀ k op request assignment, (grants u).records (k, op) = none →
      (grants v).records (k, op) = some ⟨request, .granted assignment⟩ →
      ∃ actor, Active (gate u request.claimant) actor

/-- OPEN. `store.grant` on a barrier pool. Even after a reset an old
receipt is recoverable, not permission to allocate again. A lost reply
can hide a comparison, never an isolated winner or charge. -/
public def BarrierGrant (pool : WarmPool.Postgres.Managed.Pool) (limits : Array ResourceReservation.Limit) : Prop :=
  ∀ (call : Decision.Call) s result t,
    (pool.store.grant call.key call.operation call.request).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let who := call.request.claimant
    let ledger := grants u
    let unchanged := grants v = ledger ∧ held v = held u ∧ generation v = generation u ∧ launch v = launch u
    gate v = gate u ∧ directory v = directory u ∧ (faultFree s t → result.isOk = true) ∧
    match ledger.lookupGrantReceipt call.key call.operation call.request with
    | some receipt => unchanged ∧ ∀ answer, result = .ok answer → answer = .grant receipt
    | none =>
      let compared := ledger.grant call.key call.operation call.request
      let a := call.request.expected.elim 0 Nat.succ
      let eligible := ∃ charges, chargeVector limits call.request.descriptor = .ok charges ∧
        Fits limits (insert ⟨call, a, charges⟩ (held u)) ∧ ∃ actor, Active (gate u who) actor
      let committed := grants v = compared.2 ∧
        if compared.1 = .recorded (.granted a) then
          ∃ charges, chargeVector limits call.request.descriptor = .ok charges ∧
            held v = insert ⟨call, a, charges⟩ (held u) ∧
            generation v = Function.update (generation u) who (generation u who + 1) ∧
            launch v = Function.update (launch u) (call.handle a) (.unrecorded, none)
        else held v = held u ∧ generation v = generation u ∧ launch v = launch u
      match result with
      | .ok answer => (eligible ∧ committed ∧ answer = .grant compared.1) ∨
          (¬eligible ∧ unchanged ∧ answer = .reservationRefused)
      | .error _ => unchanged ∨ (eligible ∧ committed)

/-- OPEN. A fresh Start on a barrier fleet must win on the exact pending held dispatch and the
actor *at claim*. Losing the reply may consume permission but cannot return
it on retry. A reset after grant fences Start without releasing any holds. -/
public def StartAtOpening (pool : WarmPool.Postgres.Managed.Pool) (fleet : WarmPool.Postgres.Config)
    (who : UInt64) : Prop :=
  ∀ actor (d : DispatchHandle) id s result t,
    (pool.claimAt (fleet.route who) actor d id).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let ready := d.claimant = who ∧ Active (gate u who) actor ∧
      (grants u).pendingDispatch d.key = some d.dispatch ∧
      (∃ row ∈ held u, row.call.handle row.assignment = d) ∧ launch u d = (.unrecorded, none)
    let claimed := ready ∧ launch v = Function.update (launch u) d
      (.claimed, some ⟨actor, .claimed, id, none⟩)
    gate v = gate u ∧ grants v = grants u ∧ held v = held u ∧ generation v = generation u ∧
    (faultFree s t → d.claimant = who → result.isOk = true) ∧
    match result with
    | .ok .acquired => claimed
    | .ok answer => ¬ready ∧ launch v = launch u ∧
        (answer = .alreadyClaimed ↔ (launch u d).1 = .claimed)
    | .error _ => launch v = launch u ∨ claimed

/-- A stale permit cannot spend an earlier grant on a reset gate. Even if
an error hides the response, no launch or capacity change is possible.
The hypothesis is the open writer correspondence, not a proof of SQL. -/
public theorem StartAtOpening.inactive {pool fleet who}
    (refines : StartAtOpening cut faultFree gate grants held launch generation pool fleet who)
    {actor d id s t result}
    (run : (pool.claimAt (fleet.route who) actor d id).toBaseIO s = .mk result t)
    (inactive : ¬ Active (gate (cut s t).1 who) actor) :
    let (u, v) := cut s t
    result ≠ .ok .acquired ∧ held v = held u ∧ launch v = launch u := by
  have h := refines _ _ _ _ _ _ run
  cases c : cut s t with
  | mk u v =>
    rw [c] at inactive h
    obtain ⟨_, _, keep, _, _, h⟩ := h
    cases result with
    | error => exact ⟨by nofun, keep, h.resolve_right (fun p => inactive p.1.2.1)⟩
    | ok answer =>
      cases answer with
      | acquired => exact (inactive h.1.2.1).elim
      | alreadyClaimed | refused => exact ⟨by nofun, keep, h.2.1⟩

/-- OPEN. Original claims can outlive a lost reply, a partition, retirement,
or a newer grant. A released allocation requires positive closure of this
occurrence. The execution boundary authenticates the evidence. -/
public def HoldUntilClosed (pool : WarmPool.Postgres.Managed.Pool) : Prop :=
  ∀ key assignment s result t,
    (pool.store.release key assignment).toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let named := fun r : HeldPage.Row => decide (r.call.key = key ∧ r.assignment = assignment)
    let releases := ∃ row ∈ held u, named row ∧
      let d := row.call.handle row.assignment
      maySettle (launch u d).1 ((launch u d).2.map (·.identity)) ((launch u d).2.bind (·.quiet))
    grants v = grants u ∧ gate v = gate u ∧ launch v = launch u ∧
    (held v = held u ∨ (releases ∧ held v = (held u).filter (fun r => ¬named r))) ∧
    (∀ released, result = .ok released → (released = true ↔ held v ≠ held u)) ∧
    (faultFree s t → releases → result = .ok true)

open DurableQueue.PostgresAdmission.ManagedWarm.Replan
open NamedRealizationConsumer.Postgres

/-- OPEN. The callback may have observed a different opening. A Start that
wins before the writer takes priority even over a pending fallback. A new
already-active opening is eligible at this very write. The caller supplies
the actual callback interval (none if skipped) and pinned canonical limits.
The writer must verify quiescence again even after the preliminary read. -/
public def ConditionalReplacement (tx : Hydra.Sql.Postgres.Transaction)
    (cfg : DurableQueue.PostgresAdmission.Identity.Config) (fleet : WarmPool.Postgres.Config)
    (rule : NamedEvaluationMaterialization.Rule) (item : RealizationHandoff.SelectedIntent)
    (key : Key) (target fallback : UInt64) (barrier quiesced : Bool)
    (admissible : UInt64 → IO Bool) (callback : World → World → Option (World × World)) : Prop :=
  let openPool := GroupFleet.openReplanPool tx fleet
  let action := if quiesced then
      replanQuiesced tx cfg fleet.wireHistory fleet.scope rule item key target fallback
        admissible openPool (some fleet.claimants)
    else retireAndReplanConditional tx cfg fleet.wireHistory fleet.scope rule item key target (some fallback)
      admissible openPool true (some fleet.claimants)
  ∀ s obs a i old j charges result t,
    ManagedObservation.observe (tx · true) cfg fleet.wireHistory fleet.scope rule item key
      (some fleet.claimants) s = .ok obs a →
    obs.winner = some (i, old) → old.row.call.request.claimant = target →
    obs.entry = .pending (some old.row.assignment) →
    Fin.find? (n := rule.placements.size) (fun k =>
      decide (k ≠ i ∧ (obs.inputs k).call.request.claimant = fallback)) = some j →
    let checked := fun allowed => ∃ x y, callback s t = some (x, y) ∧ admissible fallback x = .ok allowed y
    action.toBaseIO s = .mk result t →
    let (u, v) := cut s t
    let d := old.row.call.handle old.row.assignment
    let next := ManagedObservation.callAt (obs.inputs j).call (d.assignment + 1)
    chargeVector cfg.limits next.request.descriptor = .ok charges →
    let row : HeldPage.Row := ⟨next, d.assignment + 1, charges⟩
    let remaining := insert row ((held u).erase old.row)
    let current := (grants u).pendingDispatch key = some d.dispatch ∧
      (old.row ∈ held u ↔ quiesced = false)
    let previous := launch u d
    let closed := maySettle previous.1 (previous.2.map (·.identity)) (previous.2.bind (·.quiet))
    let raced := quiesced = false ∧ previous.1 ∈ [Permission.claimed, .retiredClaimed]
    let usable := barrier = false ∨ ∃ actor, Active (gate u fallback) actor
    let space := (grants u).records (key, next.operation) = none ∧ Fits cfg.limits remaining
    let unchanged := grants v = grants u ∧ held v = held u ∧ launch v = launch u ∧ generation v = generation u
    let transfer := checked true ∧ current ∧ (quiesced = true → closed) ∧ ¬raced ∧ usable ∧ space ∧
      next.key = key ∧ next.request.claimant = fallback ∧
      (grants u).grant key next.operation next.request = (.recorded (.granted row.assignment), grants v) ∧
      (grants v).pendingDispatch key = some (next.handle row.assignment).dispatch ∧ held v = remaining ∧
      generation v = Function.update (generation u) fallback (generation u fallback + 1) ∧
      launch v = Function.update (if quiesced then launch u else
        Function.update (launch u) d (.retiredUnused, none)) (next.handle row.assignment) (.unrecorded, none)
    gate v = gate u ∧ directory v = directory u ∧
    if old.held != !quiesced then unchanged ∧ result.isOk = false else
    match result with
    | .error _ => (unchanged ∨ transfer) ∧ (faultFree s t → current → quiesced = true ∧ ¬closed)
    | .ok answer => (checked false ∧ unchanged ∧ answer = .fallbackUnavailable) ∨
        checked true ∧ current ∧ (quiesced = true → closed) ∧
        ((raced ∧ unchanged ∧ answer = .claimed) ∨
         (¬raced ∧ ¬usable ∧ unchanged ∧ answer = .fallbackUnavailable) ∨
         (¬raced ∧ usable ∧ ¬space ∧ unchanged ∧ answer = .fallbackOccupied) ∨
         (transfer ∧ answer = .replanned fallback next.operation row.assignment))

set_option experimental.vcgen true in
/-- A positive replan callback consulted a route for this exact claimant;
it was not disabled, even if cold reservations were enabled. No stability
between observation and the writer is assumed here. -/
public theorem replan_eligibility {link fleet tx cfg trigger item key admissible s t who a b}
    (setup : GroupFleet.replanSetup link fleet tx cfg trigger s = .ok (item, key, admissible) t)
    (allowed : admissible who a = .ok true b) :
    ∃ route statuses, cfg.routes.find? (·.claimant == who) = some route ∧
      GroupFleet.queryGroupRouteStatuses tx fleet #[route] a = .ok statuses b ∧
      ∃ state actor, statuses[who]? = some (state, actor) ∧ state ≠ .disabled ∧
        (cfg.reserveWhileCold.getD false = false → state = .serving) := by
  apply Triple.of_ok setup; unfold GroupFleet.replanSetup; vcgen
  simp only [Prod.mk.injEq] at *
  obtain ⟨_, _, rfl⟩ := ‹_ ∧ _ ∧ _›
  apply Triple.of_ok allowed; dsimp only [admissible]; vcgen
  rename_i state gate status allowedState same
  subst b
  refine ⟨_, _, ‹cfg.routes.find? _ = _›, ‹GroupFleet.queryGroupRouteStatuses _ _ _ _ = _›,
    _, _, ‹statuses[who]? = _›, ?_⟩
  change (if cfg.reserveWhileCold.getD false then state != .disabled else state == .serving) = true at allowedState
  cases state <;> cases hc : cfg.reserveWhileCold.getD false <;> simp [hc] at allowedState ⊢ <;> contradiction

/-- Replacement does not turn a historical operation into renewed dispatch
permission. Exact retry observes assignment `a`; the still-pending winner is
`a+1` with the fallback's operation and descriptor. -/
public theorem retry_after_replacement (ledger : Ledger) (old : HeldPage.Row)
    (op : UInt64) (who : UInt64) (desc : String)
    (winner : ledger.pendingDispatch old.call.key = some (old.call.handle old.assignment).dispatch)
    (receipt : ledger.records (old.call.key, old.call.operation) = some ⟨old.call.request, .granted old.assignment⟩)
    (fresh : ledger.records (old.call.key, op) = none) :
    let next := ledger.grant old.call.key op ⟨who, some old.assignment, desc⟩
    next.1 = .recorded (.granted (old.assignment + 1)) ∧
      next.2.pendingDispatch old.call.key = some ⟨op, who, old.assignment + 1, desc⟩ ∧
      next.2.grant old.call.key old.call.operation old.call.request = (.recorded (.granted old.assignment), next.2) := by
  have distinct : old.call.operation ≠ op := by intro same; rw [same, fresh] at receipt; contradiction
  have pending : ledger.authority old.call.key = .pending (some old.assignment) :=
    ledger.pending_dispatch_authority _ winner
  have assigned : (ledger.authority.assign old.call.key (some old.assignment)).1 = some (old.assignment+1) := by
    simp [Authorized.State.assign, pending]
  intro next
  refine ⟨?_, ledger.fresh_grant_dispatch _ _ _ _ fresh assigned, next.2.replay _ _ _ _ ?_⟩
  · simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, assigned]
  · simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember,
      Hydra.Semantics.WithReceipts.updateKey, distinct, receipt]

/-- On a changed actor the *new* activated opening passes; the original
observation, even though once valid, cannot authorize that actor at Start. -/
public theorem changed_actor_at_start {state next : ActivationState} {old actor host port g rev tok}
    (changed : old ≠ actor)
    (active : state.activateFresh actor host port g rev tok g rev = some next) :
    Active next actor ∧ ¬ Active next old := by
  unfold ActivationState.activateFresh at active
  split at active
  · cases active
    simp only [Bool.and_eq_true, beq_iff_eq] at *
    unfold Active
    grind
  · contradiction

/-- OPEN. Deployed preflight wrapper: a fresh Start must consume the exact
occurrence under this actor and post that action (not another dispatch).
`claimCut` and `post` identify the claim and task installation inside this
Start. The positive case is a first binding on this worker, stable until
reply, with preflight positive throughout the stable interval and no
competing start or retirement. The execution boundary owns physical entry after posting. -/
public def WorkerStart {Output : Type} {route : Hydra.Agent.NamedAuthority.Route}
    (opened : WarmPool.Postgres.Managed.ScopedPool route) (actor : WorkerInstance)
    (boundary : Hydra.Agent.ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output)
    (preflight : DispatchHandle → IO Bool) (claimCut : World → World → World × World)
    (post : World → World → Option (Task (Except IO.Error Output)))
    (first : DispatchHandle → World → Prop) (stable : World → World → Prop) : Prop :=
  ∀ a supervisor b d s result t,
    opened.openWorker actor boundary a = .ok supervisor b →
    let worker := supervisor.worker.withLaunchCheck preflight
    (worker.start d).toBaseIO s = .mk result t →
    (∀ prior, first d prior → worker.bind d prior = .ok .bound s → stable prior t →
      d.claimant = route.claimant → Active (gate s d.claimant) actor →
      (grants s).pendingDispatch d.key = some d.dispatch →
      (∃ row ∈ held s, row.call.handle row.assignment = d) → launch s d = (.unrecorded, none) →
      (∃ q, preflight d s = .ok true q) → faultFree s t → result = .ok .started) ∧
    (result = .ok .started →
      let (x, y) := claimCut s t
      let (u, v) := cut x y
      let id := boundary.identity d
      ∃ h p q, preflight d p = .ok true q ∧ opened.admission.claim actor ⟨d, h⟩ id x = .ok .acquired y ∧
        Active (gate u d.claimant) actor ∧ (grants u).pendingDispatch d.key = some d.dispatch ∧
        (∃ row ∈ held u, row.call.handle row.assignment = d) ∧
        launch u d = (.unrecorded, none) ∧ launch v d = (.claimed, some ⟨actor, .claimed, id, none⟩) ∧
        held v = held u ∧ post s t = some (IO.asTask (boundary.execute id d) (prio := .dedicated) y).val) ∧
    (result ≠ .ok .started → post s t = none)

/-- Granting and claiming are not entry. An in-flight Start may remain
charged across a lost reply and retirement. Neither a timeout nor a
completion observation changes the need for whole-attempt quiescence. -/
public theorem uncertain_start_retains_capacity (d : Hydra.Completion.Observation
    (Hydra.Completion.Evidenced.Decision Unit)) :
    let retry := (Hydra.WorkerExecution.Phase.pending.observeStart false).2.observeStart true
    let after := (retry.2.advance (.revoke : Hydra.WorkerExecution.Event Unit)).advance (.completion d)
    retry.1 = some .existing ∧ after.live ∧ after.holds ∧
      ∀ events : List (Hydra.WorkerExecution.Event Unit),
        (events.foldl Hydra.WorkerExecution.Phase.advance after).start.1 ≠ .started := by
  dsimp only
  rw [Hydra.WorkerExecution.Phase.lost_start_reply_repeat, Hydra.WorkerExecution.Phase.completion_keeps_phase]
  obtain ⟨retired, live, holds⟩ := Hydra.WorkerExecution.Phase.revoke_active_retains_capacity
  exact ⟨rfl, live, holds, fun events => (Hydra.WorkerExecution.Phase.delayed_start_after_retirement events retired).1⟩

/-- OPEN. The route query uses the stored non-draining endpoint and current
invocation. Under the barrier neither a pending gate nor a closed cold peer
can be offered as dormant, even if its directory entry survived. -/
public def RouteAtOpening (tx : Hydra.Sql.Postgres.Transaction) (fleet : WarmPool.Postgres.Config) : Prop :=
  ∀ r s reply t, GroupFleet.queryGroupRouteStatuses tx fleet #[r] s = .ok reply t →
    let u := (cut s t).1
    let state := gate u r.claimant
    let serving := ∃ actor, Active state actor ∧
      (directory u).lookup (.realization r.claimant) = some ⟨actor, ⟨r.host, r.port⟩, false⟩
    (serving ∧ reply[r.claimant]? = some (.serving, state.admitted)) ∨
      (¬serving ∧ reply[r.claimant]? = some (.disabled, state.admitted))

/-- OPEN. A dispatched close or reopen whose transaction result is unknown
disables the elected handle for *every* claimant. A confirmed zero-row
reopen is not an ambiguous transaction. `next` tracks later calls in the
same process; `sent` and `unknown` describe actual transaction traffic. -/
public def DiscardUncertainEpoch (owner : WarmPool.Scaler) (next : World → World → Prop)
    (sent unknown : World → World → Prop) : Prop :=
  ∀ who count actor s err t,
    (owner.ledger.closeIdle who count s = .error err t ∨ owner.ledger.reopen who actor s = .error err t) →
    sent s t → unknown s t → ∀ a, next t a →
      (∃ failure b, owner.checkUsable a = .error failure b) ∧
      ∀ peer worker n result b,
        ((owner.ledger.closeIdle peer n).toBaseIO a = .mk result b ∨
          (owner.ledger.reopen peer worker *> pure true).toBaseIO a = .mk result b) →
        result.isOk = false ∧ ¬ sent a b

/-- OPEN. Race of an idle targeted drain with a routine round, including
slow peer probes. `writes` lists every attempted gate mutation by a call,
with issuer epoch and writer comparison cuts. Supplying no entry means no
submission. A superseded writer's rejected attempt stutters. A failure after
an effective close can hide that close, even before post-read. No inference
of supersession from an error string. `automatic` identifies controller
redispatches without independent recovery, including on a *new* handle.
`checks` records actual epoch checks after ownership acquisition, including
the final check after all member commands. -/
public def ContestedDrain (psql : System.FilePath) (cfg : GroupHostConfig) (who : UInt64)
    (overlap : World → World → World → World → Prop) (epoch : World → Nat)
    (checks : World → World → List (Nat × World))
    (writes : World → World → List (Nat × World × World))
    (automatic : World → World → Prop) : Prop :=
  ∀ a b c d routine target,
    (runGroupElection psql cfg).toBaseIO a = .mk routine b →
    (drainGroupMember psql cfg who).toBaseIO c = .mk target d →
    overlap a b c d →
    let fenced := fun s t => ∀ issuer u v, (issuer, u, v) ∈ writes s t →
      held v = held u ∧ grants v = grants u ∧ launch v = launch u ∧ generation v = generation u ∧
      (issuer ≠ epoch u → gate v = gate u)
    fenced a b ∧ fenced c d ∧
    (∀ owner z, (owner, z) ∈ checks a b → owner ≠ epoch z → routine.isOk = false) ∧
    (∀ owner z, (owner, z) ∈ checks c d → owner ≠ epoch z → target.isOk = false) ∧
    (∀ reply, routine = .ok reply → reply.getObjVal? "status" = .ok (.str "not_elected") →
      writes a b = [] ∧ reply.getObjVal? "outcomeClass" = .ok (.str "election_missed")) ∧
    (∀ issuer u v, (issuer, u, v) ∈ writes a b → issuer ≠ epoch u → routine.isOk = false) ∧
    (routine.isOk = false → writes a b ≠ [] → ¬ automatic a b) ∧
    (∀ issuer u v, (issuer, u, v) ∈ writes c d →
      writes c d = [(issuer, u, v)] ∧ cut c d = (u, v) ∧
      (issuer ≠ epoch u → ∃ err, target = .error err ∧
        err.toString.startsWith "[uncertain_gate_write]" = true) ∧
      (gate v ≠ gate u → issuer = epoch u ∧ gate v = Function.update (gate u) who (gate u who).close)) ∧
    (writes c d = [] → gate (cut c d).2 = gate (cut c d).1) ∧
    (target.isOk = false → writes c d ≠ [] → ¬ automatic c d) ∧
    (∀ err, target = .error err → err.toString.startsWith "[uncertain_gate_write]" = true → ¬ automatic c d)

/-- OPEN. Only a subsequent uncontested opportunity supplies progress.
`opportunity` is an independently authorized fresh round after reobservation
of the expected idle target, once both earlier calls and late effects have
settled. No automatic retry on uncertainty, no progress during partition. -/
public def DrainAfterContention (psql : System.FilePath) (cfg : GroupHostConfig) (who : UInt64)
    (opportunity : World → World → World → Prop) : Prop :=
  ∀ a b c d routine target s,
    (runGroupElection psql cfg).toBaseIO a = .mk routine b →
    (drainGroupMember psql cfg who).toBaseIO c = .mk target d → opportunity b d s →
    ∃ reply t, drainGroupMember psql cfg who s = .ok reply t ∧
      reply.getObjVal? "status" = .ok (.str "drained") ∧
      reply.getObjVal? "held" = .ok (.bool false) ∧ reply.getObjVal? "admitted" = .ok .null

end Hydra.Controller.SchedulerPostgresHost.Group
