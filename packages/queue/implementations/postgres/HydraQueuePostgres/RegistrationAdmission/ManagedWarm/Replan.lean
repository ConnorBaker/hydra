module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.LaunchRecovery
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Safe cold-reservation and vanished-Pod retirement with fallback replanning
for grouped managed fleets.
- `retireAndReplan`: retires an unused held cold grant (`retired-unused`,
  e.g., when Spot capacity fails to materialize), releases its slot, and
  optionally grants `assignment + 1` to an enrolled fallback alternative.
- `retireClaimedAndReplan`: retires a claimed held grant after external
  attestation that its exact worker instance vanished before durable join
  (`retired-claimed` + recorded quiescence evidence), unblocks `activationGuard`,
  releases its held slot, and optionally grants `assignment + 1` to an enrolled
  fallback alternative. -/

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan

open Hydra.Agent Hydra.Completion ResourceReservedPostgres NamedEvaluationMaterialization
open NamedRealizationConsumer.Postgres
open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Result of attempting to retire an unused cold grant and optionally replan
it onto a fallback worker in the same enrolled group. -/
public inductive Outcome where
  /-- A worker already claimed the assignment; left untouched for quiescence settlement. -/
  | claimed
  /-- The unused assignment was fenced (`retired-unused`) and released, without
  issuing a replacement grant. -/
  | retiredUnused
  /-- The unused assignment was fenced and released, and replacement `assignment`
  was granted to `claimant` under enrolled operation `operation`. -/
  | replanned (claimant : UInt64) (operation : UInt64) (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

/-- Result of retiring a claimed held grant for an externally attested vanished
worker instance (e.g., a deleted/preempted Kubernetes Pod using an isolated
local Nix store) and optionally replanning onto a fallback worker. -/
public inductive ClaimedLossOutcome where
  /-- The grant has not been claimed by any worker yet; use `retireAndReplan`. -/
  | unrecorded
  /-- The recorded launch belongs to a different worker instance; fail closed. -/
  | wrongActor
  /-- The claimed launch was fenced (`retired-claimed`), its quiescence evidence
  was recorded, and its held slot was released, without issuing a replacement. -/
  | retiredClaimed
  /-- The vanished claim was fenced, quieted, and released, and replacement
  `assignment` was granted to `claimant` under enrolled operation `operation`. -/
  | replanned (claimant : UInt64) (operation : UInt64) (assignment : Authorized.Assignment)
  deriving DecidableEq, Repr

/-- Atomically retire an unused held assignment on `targetClaimant`, release
its slot, and optionally grant `assignment + 1` to `fallback` (another enrolled
alternative in `rule`) if `admissible fallback` succeeds and capacity is free. -/
public def retireAndReplan (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Recovery.Journal UInt64 UInt64 String ×
      ReservedEvidenceStore UInt64 UInt64 String ByteArray)) : IO Outcome := do
  let o ← ManagedObservation.observe (writer · true) config history scope rule item key
  let some (winIdx, grant) := o.winner | throw (IO.userError "no active grant to retire")
  let a := grant.row.assignment
  unless o.entry == .pending (some a) && grant.held &&
      grant.row.call.request.claimant == targetClaimant do
    throw (IO.userError "grant is not a pending held assignment on the target claimant")
  let (journal, store) ← openPool targetClaimant
  let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
    ⟨grant.row.call.operation, targetClaimant, a, grant.row.call.request.descriptor⟩
  match ← journal.retire key d with
  | .claimed => return .claimed
  | .unavailable => throw (IO.userError "launch journal unavailable for unused retirement")
  | .unused =>
    unless ← store.release key a do
      throw (IO.userError "failed to release retired-unused slot")
    let some nextClaimant := fallback | return .retiredUnused
    let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
        decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant))
      | throw (IO.userError "fallback claimant is not another enrolled alternative")
    unless ← admissible nextClaimant do return .retiredUnused
    let nextInput := (o.inputs nextIdx).call
    let req : GrantRecovery.Request UInt64 String :=
      {nextInput.request with expected := some a}
    match ← store.grant key nextInput.operation req with
    | .grant (.recorded (.granted nextAssign)) =>
      unless nextAssign == a + 1 do
        throw (IO.userError "unexpected replacement assignment number")
      return .replanned nextClaimant nextInput.operation nextAssign
    | _ => return .retiredUnused

/-- Atomically retire a claimed held assignment on `targetClaimant` after
confirming its recorded `Actor` matches `vanishedActor` (external attestation
that the isolated worker Pod vanished before durable join), record `evidence`,
release the held slot, and optionally grant `assignment + 1` to `fallback`. -/
public def retireClaimedAndReplan {Actor : Type} [BEq Actor]
    (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (vanishedActor : Actor) (evidence : String)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Recovery.Journal UInt64 UInt64 String ×
      ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
      (Key → GrantRecovery.Dispatch UInt64 UInt64 String → Recovery.ExecutionIdentity →
        IO (Option Actor)))) : IO ClaimedLossOutcome := do
  if !(!evidence.isEmpty && evidence.toUTF8.size ≤ 4096) then
    throw (IO.userError "invalid external quiescence evidence")
  else
    let o ← ManagedObservation.observe (writer · true) config history scope rule item key
    match o.winner with
    | none => throw (IO.userError "no active grant to retire")
    | some (winIdx, grant) =>
      let a := grant.row.assignment
      if !(o.entry == .pending (some a) && grant.held &&
          grant.row.call.request.claimant == targetClaimant) then
        throw (IO.userError "grant is not a pending held assignment on the target claimant")
      else
        let (journal, store, readInstance) ← openPool targetClaimant
        match journal.managed with
        | none => throw (IO.userError "missing managed launch journal")
        | some managed =>
          let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
            ⟨grant.row.call.operation, targetClaimant, a, grant.row.call.request.descriptor⟩
          match ← managed.read key d with
          | none => return .unrecorded
          | some perm =>
            match ← readInstance key d perm.identity with
            | none => return .wrongActor
            | some recordedActor =>
              if !(recordedActor == vanishedActor) then return .wrongActor
              else
                match ← journal.retire key d with
                | .unused => return .unrecorded
                | .unavailable =>
                  throw (IO.userError "launch journal unavailable for claimed-loss retirement")
                | .claimed =>
                  match ← managed.recordQuiet key d ⟨perm.identity, evidence⟩ with
                  | false => throw (IO.userError "failed to record external quiescence evidence")
                  | true =>
                    match ← store.release key a with
                    | false => throw (IO.userError "failed to release retired-claimed slot")
                    | true =>
                      match fallback with
                      | none => return .retiredClaimed
                      | some nextClaimant =>
                        match Fin.find? (n := rule.placements.size) (fun j =>
                            decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant)) with
                        | none => throw (IO.userError "fallback claimant is not another enrolled alternative")
                        | some nextIdx =>
                          match ← admissible nextClaimant with
                          | false => return .retiredClaimed
                          | true =>
                            let nextInput := (o.inputs nextIdx).call
                            let req : GrantRecovery.Request UInt64 String :=
                              {nextInput.request with expected := some a}
                            match ← store.grant key nextInput.operation req with
                            | .grant (.recorded (.granted nextAssign)) =>
                              if nextAssign == a + 1 then
                                return .replanned nextClaimant nextInput.operation nextAssign
                              else
                                throw (IO.userError "unexpected replacement assignment number")
                            | _ => return .retiredClaimed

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
  unfold retireAndReplan at ok
  obtain ⟨o, u, obs, ok⟩ := EST.bind_ok.mp ok
  cases hwin : o.winner with
  | none => rw [hwin] at ok; cases ok
  | some pair =>
    rcases pair with ⟨winIdx, grant⟩
    rw [hwin] at ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    rename_i hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨hpend, hheld⟩, hclaim⟩ := hvalid
    obtain ⟨⟨journal, store⟩, v, hopen, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨retRes, w, hret, ok⟩ := EST.bind_ok.mp ok
    cases retRes with
    | claimed => cases ok
    | unavailable => cases ok
    | unused =>
      obtain ⟨rel, x, hrel, ok⟩ := EST.bind_ok.mp ok
      cases rel with
      | false => cases ok
      | true =>
        cases hfb : fallback with
        | none => rw [hfb] at ok; cases ok
        | some fb =>
          rw [hfb] at ok
          dsimp only at ok
          cases hfind : Fin.find? (n := rule.placements.size) (fun j =>
              decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = fb)) with
          | none => rw [hfind] at ok; cases ok
          | some nextIdx =>
            rw [hfind] at ok
            dsimp only at ok
            obtain ⟨adm, y, hadm, ok⟩ := EST.bind_ok.mp ok
            cases adm with
            | false => cases ok
            | true =>
              obtain ⟨gres, z, hgrant, ok⟩ := EST.bind_ok.mp ok
              cases gres with
              | reservationRefused => cases ok
              | grant gRec =>
                cases gRec with
                | conflict => cases ok
                | claimantMismatch => cases ok
                | recorded rec =>
                  cases rec with
                  | rejected => cases ok
                  | granted na =>
                    dsimp only at ok
                    split at ok
                    case isFalse => cases ok
                    rename_i hnext
                    cases ok
                    have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp hfind).1
                    exact ⟨rfl, o, winIdx, grant, u, journal, store, v, w, x, y, nextIdx,
                      ManagedObservation.observedGroup obs, hwin, hpend, hheld, hclaim,
                      hopen, hret, hrel, hfound.1, hfound.2, rfl, hadm, hgrant,
                      beq_iff_eq.mp hnext⟩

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
  unfold retireClaimedAndReplan at ok
  split at ok
  · cases ok
  obtain ⟨o, u, obs, ok⟩ := EST.bind_ok.mp ok
  cases hwin : o.winner with
  | none => rw [hwin] at ok; cases ok
  | some pair =>
    rcases pair with ⟨winIdx, grant⟩
    rw [hwin] at ok
    dsimp only at ok
    split at ok
    · cases ok
    rename_i hvalid
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hvalid
    obtain ⟨⟨hpend, hheld⟩, hclaim⟩ := hvalid
    obtain ⟨⟨journal, store, readInstance⟩, v₁, hopen, ok⟩ := EST.bind_ok.mp ok
    dsimp only at ok
    cases hm : journal.managed with
    | none => rw [hm] at ok; cases ok
    | some managed =>
      rw [hm] at ok
      dsimp only at ok
      obtain ⟨operm, v₂, hread, ok⟩ := EST.bind_ok.mp ok
      cases operm with
      | none => cases ok
      | some perm =>
        obtain ⟨oact, v₃, hinst, okA⟩ := EST.bind_ok.mp ok
        cases oact with
        | none => cases okA
        | some recActor =>
          dsimp only at okA
          split at okA
          · cases okA
          rename_i hact
          simp only [Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at hact
          rcases hact with rfl
          obtain ⟨retRes, v₄, hret, ok⟩ := EST.bind_ok.mp okA
          cases retRes with
          | unused => cases ok
          | unavailable => cases ok
          | claimed =>
            obtain ⟨qok, v₅, hquiet, ok⟩ := EST.bind_ok.mp ok
            cases qok with
            | false => cases ok
            | true =>
              obtain ⟨rel, v₆, hrel, ok⟩ := EST.bind_ok.mp ok
              cases rel with
              | false => cases ok
              | true =>
                cases hfb : fallback with
                | none => rw [hfb] at ok; cases ok
                | some fb =>
                  rw [hfb] at ok
                  dsimp only at ok
                  cases hfind : Fin.find? (n := rule.placements.size) (fun j =>
                      decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = fb)) with
                  | none => rw [hfind] at ok; cases ok
                  | some nextIdx =>
                    rw [hfind] at ok
                    dsimp only at ok
                    obtain ⟨adm, v₇, hadm, ok⟩ := EST.bind_ok.mp ok
                    cases adm with
                    | false => cases ok
                    | true =>
                      obtain ⟨gres, z, hgrant, ok⟩ := EST.bind_ok.mp ok
                      cases gres with
                      | reservationRefused => cases ok
                      | grant gRec =>
                        cases gRec with
                        | conflict => cases ok
                        | claimantMismatch => cases ok
                        | recorded rec =>
                          cases rec with
                          | rejected => cases ok
                          | granted na =>
                            dsimp only at ok
                            split at ok
                            case isFalse => cases ok
                            rename_i hnext
                            cases ok
                            have hfound := of_decide_eq_true (Fin.find?_eq_some_iff.mp hfind).1
                            exact ⟨rfl, o, winIdx, grant, u, journal, store, readInstance,
                              managed, perm, v₁, v₂, v₃, v₄, v₅, v₆, v₇, nextIdx,
                              ManagedObservation.observedGroup obs, hwin, hpend, hheld, hclaim,
                              hopen, hm, hread, hinst, hret, hquiet, hrel, hfound.1, hfound.2,
                              rfl, hadm, hgrant, beq_iff_eq.mp hnext⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan
