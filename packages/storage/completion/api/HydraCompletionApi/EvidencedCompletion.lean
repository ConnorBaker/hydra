module

public import HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery

/-!
# Evidenced completion

An evidenced request records the identity of its accepted success evidence in
the guarded terminal transition. A reference denotes an immutable record of
the accepted claim and its observation. The caller validates that claim for
the request. Availability at a later observation, retention over an interval,
and publication authority at a mutable destination have their own evidence.

The status history forgets the accepted reference. This projection preserves
state transitions and reads. Two successful proposals with different references
have the same status but are different decisions under exact replay.
-/

namespace Hydra.Completion.Evidenced

open Authorized (Assignment)

/-- The decision whose successful case includes the accepted evidence identity. -/
public inductive Decision (Reference : Type*) where
  /-- Accept this immutable evidence reference. -/
  | succeeded (evidence : Reference)
  /-- Record terminal failure. -/
  | failed
  /-- Record terminal cancellation. -/
  | cancelled
  deriving DecidableEq, Repr

/-- Functorial action on the accepted evidence reference of a decision. -/
@[expose] public def Decision.map {α β : Type*} (f : α → β) : Decision α → Decision β
  | .succeeded evidence => .succeeded (f evidence)
  | .failed => .failed
  | .cancelled => .cancelled

/-- The status visible to a caller that forgets the accepted evidence. -/
@[expose] public def Decision.status : Decision Reference → Outcome
  | .succeeded _ => .succeeded
  | .failed => .failed
  | .cancelled => .cancelled

@[expose] public def Decision.evidence (decision : Decision Reference)
    (succeeded : decision.status = .succeeded) : Reference :=
  match decision with
  | .succeeded evidence => evidence
  | .failed | .cancelled => nomatch succeeded

/-- A generation's observation, including the evidence selected by a success. -/
public inductive Observation (Reference : Type*) where
  /-- The generation has not been reserved. -/
  | unknown
  /-- The generation has no terminal decision yet. -/
  | pending
  /-- The generation has this terminal decision. -/
  | terminal (decision : Decision Reference)
  deriving DecidableEq, Repr

/-- Functorial action on the accepted evidence reference of an observation. -/
@[expose] public def Observation.map {α β : Type*} (f : α → β) : Observation α → Observation β
  | .unknown => .unknown
  | .pending => .pending
  | .terminal decision => .terminal (decision.map f)

/-- Forget the evidence in a read while preserving its completion status. -/
@[expose] public def Observation.status : Observation Reference → Completion.Observation
  | .unknown => .unknown
  | .pending => .pending
  | .terminal decision => .terminal decision.status

/-- The existing recoverable authority with evidence only for its successes. -/
public structure State (OperationId Claimant Descriptor Reference : Type*) where
  /-- The underlying grants and status history. -/
  authority : GrantRecovery.State OperationId Claimant Descriptor
  /-- The evidence fixed by each successful terminal commit. -/
  evidence : (key : Key) → authority.authority.read key = .terminal .succeeded → Reference

namespace State

variable {OperationId Claimant Descriptor Reference : Type*}

/-- There are no evidenced outcomes in the initial state. -/
@[expose] public def empty : State OperationId Claimant Descriptor Reference where
  authority := .empty
  evidence := fun _ succeeded => nomatch succeeded

/-- Recover the exact accepted evidence for a successful generation. -/
@[expose] public def read (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    Observation Reference :=
  match recorded : state.authority.authority.read key with
  | .unknown => .unknown
  | .pending => .pending
  | .terminal .succeeded => .terminal (.succeeded (state.evidence key recorded))
  | .terminal .failed => .terminal .failed
  | .terminal .cancelled => .terminal .cancelled

/-- Functorial projection of all recorded success references. -/
@[expose] public def map {Reference' : Type*} (f : Reference → Reference')
    (state : State OperationId Claimant Descriptor Reference) :
    State OperationId Claimant Descriptor Reference' where
  authority := state.authority
  evidence := fun key succeeded => f (state.evidence key succeeded)

/-- Mapping references commutes with reading evidenced observations. -/
public theorem read_map {Reference' : Type*} (f : Reference → Reference')
    (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    (state.map f).read key = (state.read key).map f := by
  unfold read
  dsimp only [map]
  split <;> rfl

/-- Evidenced reads project to reads of the underlying status history. -/
public theorem read_status (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    (state.read key).status = state.authority.authority.read key := by
  unfold read
  split <;> simp_all [Observation.status, Decision.status]

public theorem succeeded_before_reserve (before : Authorized.State) (key other : Key)
    (recorded : (before.reserve key).read other = .terminal .succeeded) :
    before.read other = .terminal .succeeded := by
  change (before.reserve key).history.read other = _ at recorded
  rw [Authorized.State.history_reserve] at recorded
  by_cases same : other = key
  · subst other
    rw [Completion.History.read_reserve] at recorded
    cases previous : before.read key <;> simp_all [Authorized.State.read]
  · rwa [Completion.History.read_reserve_of_ne _ same] at recorded

/-- Reserve through the existing authority, preserving earlier evidence. -/
@[expose] public def reserve (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    State OperationId Claimant Descriptor Reference where
  authority := state.authority.reserve key
  evidence := fun other recorded => state.evidence other (succeeded_before_reserve _ key other recorded)

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

public theorem grant_keeps_history (state : GrantRecovery.State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : GrantRecovery.Request Claimant Descriptor) :
    (state.grant key operation request).2.authority.history = state.authority.history := by
  unfold GrantRecovery.State.grant
  split
  · exact Authorized.State.history_assign _ _ _
  · rfl

/-- Grants use the existing replay and authority operations. -/
@[expose] public def grant (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (operation : OperationId) (request : GrantRecovery.Request Claimant Descriptor) :
    GrantRecovery.Result × State OperationId Claimant Descriptor Reference :=
  let granted := state.authority.grant key operation request
  (granted.1, {
    authority := granted.2
    evidence := fun other recorded => state.evidence other (by
      change granted.2.authority.history.read other = _ at recorded
      rwa [grant_keeps_history] at recorded)
  })

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
public theorem resolved_authority (state : GrantRecovery.State OperationId Claimant Descriptor)
    (key : Key) (claimant : Claimant) (assignment : Assignment) (outcome : Outcome) :
    let resolved := state.resolve key claimant assignment outcome
    resolved.2 = if resolved.1 = .committed then
      { state with authority := Function.update state.authority key (.terminal assignment outcome) }
      else state := by
  dsimp only
  unfold GrantRecovery.State.resolve
  split
  · rfl
  · split
    · unfold Authorized.State.resolve
      split
      · rfl
      · split <;> simp
      · split
        · split <;> rfl
        · rfl
    · rfl

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
@[expose] public def record (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (committed : (state.authority.resolve key claimant assignment decision.status).1 = .committed) :
    State OperationId Claimant Descriptor Reference where
  authority := (state.authority.resolve key claimant assignment decision.status).2
  evidence := fun other recorded => by
    have next := resolved_authority state.authority key claimant assignment decision.status
    simp only [committed, ite_true] at next
    change (state.authority.resolve key claimant assignment decision.status).2.authority.read other = _ at recorded
    rw [next] at recorded
    change Authorized.Entry.observe (Function.update state.authority.authority key
      (.terminal assignment decision.status) other) = _ at recorded
    by_cases same : other = key
    · subst other
      simp only [Function.update_self, Authorized.Entry.observe, Completion.Observation.terminal.injEq] at recorded
      exact decision.evidence recorded
    · exact state.evidence other (by rwa [Function.update_of_ne same] at recorded)

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
private theorem read_record (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (committed : (state.authority.resolve key claimant assignment decision.status).1 = .committed) :
    (state.record key claimant assignment decision committed).read key = .terminal decision := by
  have next := resolved_authority state.authority key claimant assignment decision.status
  simp only [committed, ite_true] at next
  have observed :
      (state.record key claimant assignment decision committed).authority.authority.read key =
        .terminal decision.status := by
    change (state.authority.resolve key claimant assignment decision.status).2.authority.read key = _
    rw [next]
    change Authorized.Entry.observe (Function.update state.authority.authority key
      (.terminal assignment decision.status) key) = _
    simp only [Function.update_self, Authorized.Entry.observe]
  cases decision <;> simp only [Decision.status] at observed
  all_goals
    unfold read
    split <;> rename_i readCase <;> simp [observed] at readCase
  all_goals first
  | rfl
  | simp [record, Decision.evidence]
    rfl

variable [DecidableEq Reference]

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Commit the status and its evidence in one guarded transition. A terminal
retry agrees only when its evidence agrees as well as its status. -/
@[expose] public def resolve (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference) :
    Authorized.ResolveResult × State OperationId Claimant Descriptor Reference :=
  let receipt := (state.authority.resolve key claimant assignment decision.status).1
  if committed : receipt = .committed then
    (.committed, state.record key claimant assignment decision committed)
  else
    (if receipt = .alreadyCommitted ∧ state.read key ≠ .terminal decision then .conflict else receipt, state)

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Projecting the resulting state agrees with executing the existing guarded
operation. The richer receipt can distinguish different successful evidence. -/
public theorem resolve_forget (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference) :
    (state.resolve key claimant assignment decision).2.authority =
      (state.authority.resolve key claimant assignment decision.status).2 := by
  by_cases committed : (state.authority.resolve key claimant assignment decision.status).1 = .committed
  · simp [resolve, committed, record]
  · simpa [resolve, committed] using
      (resolved_authority state.authority key claimant assignment decision.status).symm

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A first guarded commit exposes the entire accepted decision on read. -/
public theorem resolve_committed (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (committed : (state.authority.resolve key claimant assignment decision.status).1 = .committed) :
    let result := state.resolve key claimant assignment decision
    result.1 = .committed ∧ result.2.read key = .terminal decision := by
  simpa [resolve, committed] using state.read_record key claimant assignment decision committed

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- An exact retry receives the earlier commit classification and changes no evidence. -/
public theorem resolve_replay (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (authorized : (state.authority.resolve key claimant assignment decision.status).1 = .alreadyCommitted)
    (recorded : state.read key = .terminal decision) :
    state.resolve key claimant assignment decision = (.alreadyCommitted, state) := by
  simp [resolve, authorized, recorded]

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A different evidence reference conflicts even when status-only replay agrees. -/
public theorem resolve_conflicting_evidence (state : State OperationId Claimant Descriptor Reference)
    (key : Key) (claimant : Claimant) (assignment : Assignment) {recorded proposed : Reference}
    (authorized : (state.authority.resolve key claimant assignment .succeeded).1 = .alreadyCommitted)
    (accepted : state.read key = .terminal (.succeeded recorded)) (different : proposed ≠ recorded) :
    state.resolve key claimant assignment (.succeeded proposed) = (.conflict, state) := by
  simp [resolve, Decision.status, authorized, accepted, Ne.symm different]

/-- After a first success, a different reference has the same rich receipt as
a different status. The legacy history distinguishes those two proposals. -/
public theorem status_erasure_receipt_counterexample :
    let key : Key := ⟨0, 0⟩
    let initial : State Unit Unit Unit Bool := empty
    let pending := (initial.reserve key).grant key () ⟨(), none, ()⟩
    let committed := pending.2.resolve key () 0 (.succeeded false)
    committed.1 = .committed ∧
      committed.2.read key = .terminal (.succeeded false) ∧
      (committed.2.resolve key () 0 (.succeeded false)).1 = .alreadyCommitted ∧
      (committed.2.resolve key () 0 (.succeeded true)).1 = .conflict ∧
      (committed.2.resolve key () 0 .failed).1 = .conflict ∧
      (committed.2.authority.resolve key () 0 .succeeded).1 = .alreadyCommitted ∧
      (committed.2.authority.resolve key () 0 .failed).1 = .conflict := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end State
end Hydra.Completion.Evidenced
