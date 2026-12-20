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
local notation "Store" => ReservedEvidenceStore UInt64 UInt64 String ByteArray
local notation "Journal" => Recovery.Journal UInt64 UInt64 String
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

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

private def retireTarget {α : Type} (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (releaseErr : String) (retired : α)
    (replanned : UInt64 → UInt64 → Authorized.Assignment → α)
    (retire : Dispatch → IO (Except α Store)) : IO α := do
  let o ← ManagedObservation.observe (writer · true) config history scope rule item key
  let some (winIdx, grant) := o.winner | throw (IO.userError "no active grant to retire")
  let a := grant.row.assignment
  unless o.entry == .pending (some a) && grant.held &&
      grant.row.call.request.claimant == targetClaimant do
    throw (IO.userError "grant is not a pending held assignment on the target claimant")
  let d : Dispatch := ⟨grant.row.call.operation, targetClaimant, a, grant.row.call.request.descriptor⟩
  match ← retire d with
  | .error early => return early
  | .ok store =>
    unless ← store.release key a do throw (IO.userError releaseErr)
    let some nextClaimant := fallback | return retired
    let some nextIdx := Fin.find? (n := rule.placements.size) (fun j =>
        decide (j ≠ winIdx ∧ (o.inputs j).call.request.claimant = nextClaimant))
      | throw (IO.userError "fallback claimant is not another enrolled alternative")
    unless ← admissible nextClaimant do return retired
    let nextInput := (o.inputs nextIdx).call
    let req : GrantRecovery.Request UInt64 String := {nextInput.request with expected := some a}
    match ← store.grant key nextInput.operation req with
    | .grant (.recorded (.granted nextAssign)) =>
      unless nextAssign == a + 1 do throw (IO.userError "unexpected replacement assignment number")
      return replanned nextClaimant nextInput.operation nextAssign
    | _ => return retired

private def retireUnused (key : Key) (targetClaimant : UInt64)
    (openPool : UInt64 → IO (Journal × Store)) (d : Dispatch) : IO (Except Outcome Store) := do
  let (journal, store) ← openPool targetClaimant
  match ← journal.retire key d with
  | .claimed => return .error .claimed
  | .unavailable => throw (IO.userError "launch journal unavailable for unused retirement")
  | .unused => return .ok store

private def retireClaimed {Actor : Type} [BEq Actor] (key : Key) (targetClaimant : UInt64)
    (vanishedActor : Actor) (evidence : String)
    (openPool : UInt64 → IO (Journal × Store ×
      (Key → Dispatch → Recovery.ExecutionIdentity → IO (Option Actor))))
    (d : Dispatch) : IO (Except ClaimedLossOutcome Store) := do
  let (journal, store, readInstance) ← openPool targetClaimant
  let some managed := journal.managed | throw (IO.userError "missing managed launch journal")
  let some perm ← managed.read key d | return .error .unrecorded
  let some recordedActor ← readInstance key d perm.identity | return .error .wrongActor
  unless recordedActor == vanishedActor do return .error .wrongActor
  match ← journal.retire key d with
  | .unused => return .error .unrecorded
  | .unavailable => throw (IO.userError "launch journal unavailable for claimed-loss retirement")
  | .claimed =>
    unless ← managed.recordQuiet key d ⟨perm.identity, evidence⟩ do
      throw (IO.userError "failed to record external quiescence evidence")
    return .ok store

/-- Atomically retire an unused held assignment on `targetClaimant`, release
its slot, and optionally grant `assignment + 1` to `fallback` (another enrolled
alternative in `rule`) if `admissible fallback` succeeds and capacity is free. -/
public def retireAndReplan (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Journal × Store)) : IO Outcome :=
  retireTarget writer config history scope rule item key targetClaimant fallback admissible
    "failed to release retired-unused slot" .retiredUnused .replanned
    (retireUnused key targetClaimant openPool)

/-- Atomically retire a claimed held assignment on `targetClaimant` after
confirming its recorded `Actor` matches `vanishedActor` (external attestation
that the isolated worker Pod vanished before durable join), record `evidence`,
release the held slot, and optionally grant `assignment + 1` to `fallback`. -/
public def retireClaimedAndReplan {Actor : Type} [BEq Actor]
    (writer : Tx) (config : Identity.Config) (history scope : String)
    (rule : Rule) (item : SelectedIntent) (key : Key) (targetClaimant : UInt64)
    (vanishedActor : Actor) (evidence : String)
    (fallback : Option UInt64) (admissible : UInt64 → IO Bool)
    (openPool : UInt64 → IO (Journal × Store ×
      (Key → Dispatch → Recovery.ExecutionIdentity → IO (Option Actor)))) : IO ClaimedLossOutcome := do
  unless !evidence.isEmpty && evidence.toUTF8.size ≤ 4096 do
    throw (IO.userError "invalid external quiescence evidence")
  retireTarget writer config history scope rule item key targetClaimant fallback admissible
    "failed to release retired-claimed slot" .retiredClaimed .replanned
    (retireClaimed key targetClaimant vanishedActor evidence openPool)

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm.Replan
