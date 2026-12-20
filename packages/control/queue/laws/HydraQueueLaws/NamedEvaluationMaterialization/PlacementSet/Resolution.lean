module

public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.GrantRecovery
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.EvidencedCompletion

/-! Resolve an enrolled alternative against the assignment at the comparison.
The caller authenticates the claimant and checks the decision policy. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery

open Hydra.Completion
open RealizationHandoff (SelectedIntent)

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Dispatch" => GrantRecovery.Dispatch UInt64 UInt64 String

variable {rule : Rule} {limits : Array ResourceReservation.Limit}
  {expected retained : SelectedIntent} {key : Key}
  {group : Fin rule.placements.size → Input}
  (d : Discovery rule limits expected retained)
  (ok : d.inputs key = .ok group)

/-- First-assignment dispatch supplied to the worker for one alternative. -/
public def Input.initial (row : Input) : Dispatch :=
  ⟨row.call.operation, row.call.request.claimant, 0, row.call.request.descriptor⟩

include ok in
/-- Exactly the selected index can commit at this pending comparison. The
guard compares claimant and assignment. Distinct claimants are essential. -/
public theorem resolve_initial {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial)
    (j : Fin rule.placements.size) (outcome : Outcome) :
    (cut.resolve key (group j).call.request.claimant 0 outcome).1 =
      if j = i then .committed else .stale := by
  have pending := cut.pending_dispatch_authority key selected
  unfold GrantRecovery.State.pendingDispatch at selected
  rw [pending] at selected
  cases current : cut.currentRecord key with
  | none => simp [current] at selected
  | some pair =>
    obtain ⟨op, record⟩ := pair
    simp only [current, Input.initial] at selected pending
    split at selected
    · rename_i granted
      have owner := congrArg (fun x => x.map (·.claimant)) selected
      simp only [Option.map_some, Option.some.injEq] at owner
      by_cases same : j = i
      · subst j
        simp [GrantRecovery.State.resolve, pending, current, granted, owner, Authorized.State.resolve]
      · have diff := (d.separate ok same).2.2.2
        simp [GrantRecovery.State.resolve, pending, current, granted, owner, same, Ne.symm diff]
    · contradiction

include ok in
/-- With evidence, the selected index commits exactly its proposed decision.
An alternative leaves the whole state unchanged, even with equal evidence. -/
public theorem resolve_evidenced {cut : Evidenced.State UInt64 UInt64 String ByteArray}
    {i : Fin rule.placements.size}
    (selected : cut.authority.pendingDispatch key = some (group i).initial)
    (j : Fin rule.placements.size) (decision : Evidenced.Decision ByteArray) :
    let result := cut.resolve key (group j).call.request.claimant 0 decision
    if j = i then result.1 = .committed ∧ result.2.read key = .terminal decision
    else result = (.stale, cut) := by
  have actual := d.resolve_initial ok selected j decision.status
  dsimp only
  split
  · rename_i same
    rw [ite_eq_left same] at actual
    exact cut.resolve_committed _ _ _ _ actual
  · rename_i different
    rw [ite_eq_right different] at actual
    simp [Evidenced.State.resolve, actual]

include ok in
/-- A fresh replacement of this pending dispatch wins assignment one,
even if it reuses the claimant and descriptor. The exact first operation
continues to replay assignment zero but can no longer resolve anything. -/
public theorem replaced {cut : Ledger} {i : Fin rule.placements.size}
    (selected : cut.pendingDispatch key = some (group i).initial)
    (recorded : cut.records (key, (group i).call.operation) =
      some ⟨(group i).call.request, .granted 0⟩)
    (operation : UInt64) (fresh : cut.records (key, operation) = none)
    (who : UInt64) (descriptor : String) :
    let replacement : GrantRecovery.Request UInt64 String := ⟨who, some 0, descriptor⟩
    let next := cut.grant key operation replacement
    (∀ outcome, (cut.resolve key (group i).call.request.claimant 0 outcome).1 = .committed) ∧
    next.1 = .recorded (.granted 1) ∧
    next.2.pendingDispatch key = some ⟨operation, who, 1, descriptor⟩ ∧
    ∀ last, Relation.ReflTransGen GrantRecovery.State.Step next.2 last →
      ∀ outcome, last.grant key (group i).call.operation (group i).call.request =
          (.recorded (.granted 0), last) ∧
        last.resolve key (group i).call.request.claimant 0 outcome = (.stale, last) := by
  intro request next
  have pending : cut.authority key = .pending (some 0) := cut.pending_dispatch_authority key selected
  have won : (cut.authority.assign key request.expected).1 = some 1 := by
    simp [request, Authorized.State.assign, pending]
  have dispatch := cut.fresh_grant_dispatch key operation request 1 fresh won
  refine ⟨fun outcome => ?_, ?_, dispatch, ?_⟩
  · simpa using d.resolve_initial ok selected i outcome
  · simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember, won]
  intro last steps outcome
  have distinct : (group i).call.operation ≠ operation := fun same => by
    rw [same, fresh] at recorded
    contradiction
  have kept : next.2.records (key, (group i).call.operation) =
      some ⟨(group i).call.request, .granted 0⟩ := by
    simp [next, GrantRecovery.State.grant, fresh, GrantRecovery.State.remember,
      Semantics.WithReceipts.updateKey, distinct, recorded]
  have assigned := next.2.pending_dispatch_authority key dispatch
  exact GrantRecovery.State.replay_superseded steps key _ _ outcome kept
    (newer := 1) (by rw [assigned]; rfl) (by decide)

end Hydra.Controller.NamedEvaluationMaterialization.PlacementSet.Discovery
