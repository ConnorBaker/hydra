module

public import HydraCompletionApi.EvidencedCompletion
public import HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.AuthorizedCompletion
import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant

/-! A guarded terminal decision and physical settlement affect independent
observations of the same reservation and completion authority. -/

namespace Hydra.ReservedEvidence

open Hydra.Completion

/-- Reservation, immutable placement grants, and evidenced completion share one authority. -/
public structure State (Allocation Context OperationId Claimant Claim Descriptor Reference : Type*) where
  /-- Capacity and placement policy for this scope. -/
  reservation : Reservation.State Allocation Context
  /-- The authority whose grants govern the evidenced decisions. -/
  completion : Evidenced.State OperationId Claimant (ReservedGrant.Placement Allocation Claim Descriptor) Reference

namespace State

variable {Allocation Context OperationId Claimant Claim Descriptor Reference : Type*}

/-- Forget the evidence while keeping the same allocation inventory and exact grants. -/
public def forget (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) :
    ReservedGrant.State Allocation Context OperationId Claimant Claim Descriptor :=
  ⟨state.reservation, state.completion.authority⟩

/-- Record terminal evidence under the current grant. All holds still count after resolution. -/
public def resolve [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Evidenced.Decision Reference) :
    Authorized.ResolveResult × State Allocation Context OperationId Claimant Claim Descriptor Reference :=
  let result := state.completion.resolve key claimant assignment decision
  (result.1, { state with completion := result.2 })

/-- An authorized physical settlement erases exactly its allocation identity.
The caller establishes that the exact occurrence is quiescent. -/
public def settle [DecidableEq Allocation]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference)
    (allocation : Allocation) : Bool × State Allocation Context OperationId Claimant Claim Descriptor Reference :=
  (decide (allocation ∈ state.reservation.held),
    { state with reservation := { state.reservation with held := state.reservation.held.erase allocation } })

/-- The richer resolve projects to the status-only transition without changing reservations. -/
public theorem resolve_forget [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Authorized.Assignment) (decision : Evidenced.Decision Reference) :
    (state.resolve key claimant assignment decision).2.forget = { state.forget with
      completion := (state.forget.completion.resolve key claimant assignment decision.status).2 } := by
  simp only [resolve, forget, state.completion.resolve_forget]

/-- Settling an allocation and presenting a decision commute in state and in
each command's receipt. This concerns interpretation after settlement has
been justified, regardless of which of the two replies is lost. -/
public theorem settle_resolve_commute [DecidableEq Allocation] [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference)
    (allocation : Allocation) (key : Key) (claimant : Claimant)
    (assignment : Authorized.Assignment) (decision : Evidenced.Decision Reference) :
    let finished := state.resolve key claimant assignment decision
    let settled := state.settle allocation
    let settleAfter := finished.2.settle allocation
    let finishAfter := settled.2.resolve key claimant assignment decision
    settleAfter.2 = finishAfter.2 ∧ settleAfter.1 = settled.1 ∧ finishAfter.1 = finished.1 :=
  ⟨rfl, rfl, rfl⟩

/-- Conflicting evidence preserves both the original reference and every hold. -/
public theorem conflicting_evidence_preserves_state [DecidableEq Claimant] [DecidableEq Reference]
    (state : State Allocation Context OperationId Claimant Claim Descriptor Reference)
    (key : Key) (claimant : Claimant) (assignment : Authorized.Assignment) {original proposed : Reference}
    (authorized : (state.completion.authority.resolve key claimant assignment .succeeded).1 = .alreadyCommitted)
    (accepted : state.completion.read key = .terminal (.succeeded original))
    (different : proposed ≠ original) :
    state.resolve key claimant assignment (.succeeded proposed) = (.conflict, state) := by
  simp [resolve, state.completion.resolve_conflicting_evidence key claimant assignment authorized accepted different]

section Succession

variable {Resource Quantity : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Claim]
  [DecidableEq Descriptor] [DecidableEq Reference]
variable [AddCommMonoid Quantity] [LE Quantity] [Fintype Resource] [DecidableLE Quantity]
variable (limit : Context → Resource → Quantity)
variable (charge : Context → Key × Authorized.Assignment → Resource → Quantity)
variable (authorized eligible :
  Reservation.State (Key × Authorized.Assignment) Context →
    Reservation.Proposal (Key × Authorized.Assignment) (Key × Claimant × Claim) → Prop)
variable [DecidableRel authorized] [DecidableRel eligible]
variable (state : State (Key × Authorized.Assignment) Context OperationId Claimant Claim Descriptor Reference)
variable (key : Key) (old : Authorized.Assignment) (operation : OperationId)
variable (next : GrantRecovery.Request Claimant
  (ReservedGrant.Placement (Key × Authorized.Assignment) Claim Descriptor))

/-- The caller justifies physical settlement. Once the old hold is absent,
the pending stamp still compares. With a fresh
operation, admission for the next slot installs its exact dispatch and preserves
all prior receipts. A delayed proposal from the original attempt is now stale. -/
public theorem successor_before_result
    (settled : (key, old) ∉ state.reservation.held)
    (pending : state.forget.completion.authority key = .pending (some old))
    (expected : next.expected = some old)
    (slot : next.descriptor.allocations = [(key, old.succ)])
    (fresh : state.forget.completion.records (key, operation) = none)
    (allowed : state.reservation.admissible limit charge authorized eligible
      (ReservedGrant.State.reservationProposal key next))
    (claimant : Claimant) (decision : Evidenced.Decision Reference) :
    let compared := state.forget.reserveGrant limit charge authorized eligible key operation next
    let installed := (state.completion.grant key operation next).2
    compared.1 = .grant (.recorded (.granted old.succ)) ∧
      compared.2.reserveGrant limit charge authorized eligible key operation next = compared ∧
      compared.2.completion = installed.authority ∧
      compared.2.reservation.held = insert (key, old.succ) state.reservation.held ∧
      (key, old) ∉ compared.2.reservation.held ∧
      installed.authority.pendingDispatch key =
        some ⟨operation, next.claimant, old.succ, next.descriptor⟩ ∧
      (∀ op record, state.forget.completion.records op = some record →
        installed.authority.records op = some record) ∧
      installed.resolve key claimant old decision = (.stale, installed) := by
  have assigned := (state.forget.completion.authority.assign_successor key old pending).1
  have granted := (state.forget.fresh_grant_iff limit charge authorized eligible key operation
    next old.succ fresh).mpr ⟨allowed, by rwa [expected]⟩
  obtain ⟨inventory, dispatch⟩ := state.forget.fresh_grant_installs limit charge authorized eligible
    key operation next old.succ fresh granted
  have retained := (state.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr allowed
  have receipt := congrArg Prod.fst (state.forget.completion.fresh_grant_refines key operation next fresh)
  simp only [expected, assigned, Option.elim_some] at receipt
  have same : (state.forget.reserveGrant limit charge authorized eligible key operation next).2.completion =
      (state.completion.grant key operation next).2.authority := by
    change (state.forget.reserveGrant limit charge authorized eligible key operation next).2.completion =
      (state.forget.completion.grant key operation next).2
    change (state.forget.reservation.reserve limit charge authorized eligible _).1 = true at retained
    simp [ReservedGrant.State.reserveGrant, fresh, retained, receipt]
  rw [same] at dispatch
  dsimp only
  refine ⟨granted, state.forget.retry_after_comparison limit charge authorized eligible key operation
    next fresh retained, same, ?_, ?_, dispatch, ?_, ?_⟩
  · rw [inventory, slot]
    simp [forget]
  · rw [inventory, slot]
    simp [forget, settled]
  · intro op record recorded
    exact GrantRecovery.State.records_survive_steps
      (.single (.grant state.forget.completion key operation next)) recorded
  · let installed := (state.completion.grant key operation next).2
    have current := installed.authority.pending_dispatch_authority key dispatch
    change installed.authority.authority key = .pending (some old.succ) at current
    have stale : (installed.authority.resolve key claimant old decision.status).1 = .stale := by
      have refused := installed.authority.authority.resolve_stale key old decision.status
        (by simp [current]) (by simp [current, Authorized.Entry.assignment])
      simp [GrantRecovery.State.resolve, current, refused]
    change installed.resolve key claimant old decision = (.stale, installed)
    simp [Evidenced.State.resolve, stale]

/-- In the opposite order, an authorized result can still commit after
settlement. The fresh comparison records rejection even with room to retry.
The logical pending dispatch identifies the claimant even though the
physical slot is free. The terminal reference survives. -/
public theorem result_before_successor
    (settled : (key, old) ∉ state.reservation.held)
    (fresh : state.forget.completion.records (key, operation) = none)
    (allowed : state.reservation.admissible limit charge authorized eligible
      (ReservedGrant.State.reservationProposal key next))
    (claimant : Claimant) (decision : Evidenced.Decision Reference)
    (prior : OperationId) (placement : ReservedGrant.Placement (Key × Authorized.Assignment) Claim Descriptor)
    (pending : state.forget.completion.pendingDispatch key = some ⟨prior, claimant, old, placement⟩) :
    let finished := state.resolve key claimant old decision
    let compared := finished.2.forget.reserveGrant limit charge authorized eligible key operation next
    let after := (finished.2.completion.grant key operation next).2
    finished.1 = .committed ∧ compared.1 = .grant (.recorded .rejected) ∧
      compared.2.reserveGrant limit charge authorized eligible key operation next = compared ∧
      compared.2.completion = after.authority ∧
      compared.2.reservation = state.reservation ∧ (key, old) ∉ compared.2.reservation.held ∧
      after.read key = .terminal decision ∧
      (∀ op record, state.forget.completion.records op = some record →
        after.authority.records op = some record) := by
  let finished := state.resolve key claimant old decision
  have current : (state.forget.completion.resolve key claimant old decision.status).1 = .committed := by
    unfold GrantRecovery.State.pendingDispatch at pending
    split at pending
    · rename_i assignment op record stamp bound
      split at pending
      · rename_i granted
        simp only [Option.some.injEq, GrantRecovery.Dispatch.mk.injEq] at pending
        obtain ⟨rfl, rfl, rfl, rfl⟩ := pending
        simp [GrantRecovery.State.resolve, stamp, bound, granted, Authorized.State.resolve]
      · contradiction
    · contradiction
  have accepted := state.completion.resolve_committed key claimant old decision current
  have step : finished.2.forget.completion =
      (state.forget.completion.resolve key claimant old decision.status).2 :=
    congrArg ReservedGrant.State.completion (resolve_forget state key claimant old decision)
  have result : finished.2.forget.completion.authority key = .terminal old decision.status ∧
      finished.2.forget.completion.records (key, operation) = none := by
    rw [step]
    unfold GrantRecovery.State.resolve at current ⊢
    split at current <;> try contradiction
    split at current <;> try contradiction
    simp only [Prod.map, id_eq] at current
    have pending := (Authorized.State.resolve_commits_iff _ _ _ _).mp current
    rename_i exactClaim
    simp [Authorized.State.resolve, pending, exactClaim, fresh]
  have refused : (finished.2.forget.completion.authority.assign key next.expected).1 = none := by
    simp [Authorized.State.assign, result.1]
  have retained := (state.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr allowed
  have rejection := finished.2.forget.fresh_grant_refusal limit charge authorized eligible key operation
    next result.2 retained refused
  dsimp only
  refine ⟨accepted.1, congrArg Prod.fst rejection,
    finished.2.forget.retry_after_comparison limit charge authorized eligible key operation next
      result.2 retained, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rejection]; rfl
  · rw [rejection]; rfl
  · rw [rejection]; exact settled
  · change (finished.2.completion.grant key operation next).2.read key = _
    have terminal : finished.2.completion.read key = .terminal decision := accepted.2
    have same : (finished.2.completion.grant key operation next).2.authority.authority =
        finished.2.completion.authority.authority := by
      have projection := congrArg Prod.snd
        (finished.2.forget.completion.fresh_grant_refines key operation next result.2)
      simp only [Authorized.State.assign, result.1] at projection
      exact projection
    rw [← terminal]
    unfold Evidenced.State.read
    split <;> split <;> first | rfl | (rename_i h k; rw [same, k] at h; contradiction)
  · intro op record recorded
    have trace : Relation.ReflTransGen GrantRecovery.State.Step state.forget.completion
        finished.2.forget.completion := by
      rw [step]
      exact .single (.resolve _ _ _ _ _)
    exact GrantRecovery.State.records_survive_steps
      (trace.tail (.grant finished.2.forget.completion key operation next)) recorded

end Succession
end State
end Hydra.ReservedEvidence
