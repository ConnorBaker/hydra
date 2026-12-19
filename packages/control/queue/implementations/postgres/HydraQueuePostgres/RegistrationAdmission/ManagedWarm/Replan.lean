module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
public import HydraCompletionApi.ReservedEvidence
public import HydraCompletionApi.LaunchRecovery
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet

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

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan
