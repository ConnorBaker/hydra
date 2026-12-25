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

/-- Convert a generic completion observation carrying evidenced decisions into
`Evidenced.Observation`. -/
@[expose] public def Observation.ofCompletion :
    Completion.ObservationOf (Decision Reference) → Observation Reference
  | .unknown => .unknown
  | .pending => .pending
  | .terminal decision => .terminal decision

/-- Convert an `Evidenced.Observation` into a generic completion observation. -/
@[expose] public def Observation.toCompletion :
    Observation Reference → Completion.ObservationOf (Decision Reference)
  | .unknown => .unknown
  | .pending => .pending
  | .terminal decision => .terminal decision

/-- Recoverable grant authority parameterized directly by evidenced decisions. -/
public structure State (OperationId Claimant Descriptor Reference : Type*) where
  /-- The underlying recoverable grant and evidenced-decision authority. -/
  raw : GrantRecovery.StateOf OperationId Claimant Descriptor (Decision Reference)

namespace State

variable {OperationId Claimant Descriptor Reference : Type*}

/-- Forget the accepted evidence references while preserving grants and status. -/
@[expose] public def authority (state : State OperationId Claimant Descriptor Reference) :
    GrantRecovery.State OperationId Claimant Descriptor :=
  state.raw.map Decision.status

/-- There are no evidenced outcomes in the initial state. -/
@[expose] public def empty : State OperationId Claimant Descriptor Reference :=
  ⟨.empty⟩

/-- Recover the exact accepted evidence for a successful generation. -/
@[expose] public def read (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    Observation Reference :=
  Observation.ofCompletion (state.raw.authority.read key)

/-- Functorial projection of all recorded success references. -/
@[expose] public def map {Reference' : Type*} (f : Reference → Reference')
    (state : State OperationId Claimant Descriptor Reference) :
    State OperationId Claimant Descriptor Reference' :=
  ⟨state.raw.map (Decision.map f)⟩

/-- Mapping references commutes with reading evidenced observations. -/
public theorem read_map {Reference' : Type*} (f : Reference → Reference')
    (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    (state.map f).read key = (state.read key).map f := by
  cases atKey : state.raw.authority key <;>
    simp [read, map, GrantRecovery.StateOf.map, Authorized.StateOf.map,
      Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.map, Authorized.EntryOf.observe, Observation.ofCompletion,
      Observation.map, atKey]

/-- Evidenced reads project to reads of the underlying status history. -/
public theorem read_status (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    (state.read key).status = state.authority.authority.read key := by
  cases atKey : state.raw.authority key <;>
    simp [read, authority, GrantRecovery.StateOf.map, Authorized.StateOf.map,
      Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.map, Authorized.EntryOf.observe, Observation.ofCompletion,
      Observation.status, atKey]

/-- Reserve through the underlying authority, preserving earlier evidence. -/
@[expose] public def reserve (state : State OperationId Claimant Descriptor Reference) (key : Key) :
    State OperationId Claimant Descriptor Reference :=
  ⟨state.raw.reserve key⟩

/-- Reservation commutes with forgetting evidence references. -/
public theorem authority_reserve (state : State OperationId Claimant Descriptor Reference)
    (key : Key) :
    (state.reserve key).authority = state.authority.reserve key :=
  GrantRecovery.StateOf.map_reserve Decision.status state.raw key

variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

/-- Grants use the existing replay and authority operations. -/
@[expose] public def grant (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (operation : OperationId) (request : GrantRecovery.Request Claimant Descriptor) :
    GrantRecovery.Result × State OperationId Claimant Descriptor Reference :=
  (state.raw.grant key operation request).map id State.mk

/-- Granting commutes with forgetting evidence references. -/
public theorem authority_grant (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (operation : OperationId) (request : GrantRecovery.Request Claimant Descriptor) :
    (state.grant key operation request).map id State.authority =
      state.authority.grant key operation request :=
  GrantRecovery.StateOf.map_grant Decision.status state.raw key operation request

variable [DecidableEq Reference]

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Commit the status and its evidence in one guarded transition. A terminal
retry agrees only when its evidence agrees as well as its status. -/
@[expose] public def resolve (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference) :
    Authorized.ResolveResult × State OperationId Claimant Descriptor Reference :=
  (state.raw.resolve key claimant assignment decision).map id State.mk

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Whether a guarded commit succeeds agrees with the status-only authority. -/
public theorem resolve_committed_iff (state : State OperationId Claimant Descriptor Reference)
    (key : Key) (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference) :
    (state.resolve key claimant assignment decision).1 = .committed ↔
      (state.authority.resolve key claimant assignment decision.status).1 = .committed :=
  (GrantRecovery.StateOf.resolve_committed_map_iff Decision.status state.raw key claimant
    assignment decision).symm

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- Projecting the resulting state agrees with executing the existing guarded
operation. The richer receipt can distinguish different successful evidence. -/
public theorem resolve_forget (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference) :
    (state.resolve key claimant assignment decision).2.authority =
      (state.authority.resolve key claimant assignment decision.status).2 :=
  GrantRecovery.StateOf.map_resolve_snd Decision.status state.raw key claimant assignment decision

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A first guarded commit exposes the entire accepted decision on read. -/
public theorem resolve_committed (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (committed : (state.authority.resolve key claimant assignment decision.status).1 = .committed) :
    let result := state.resolve key claimant assignment decision
    result.1 = .committed ∧ result.2.read key = .terminal decision := by
  have rawCommit := (state.resolve_committed_iff key claimant assignment decision).mpr committed
  cases atKey : state.raw.authority key with
  | unknown =>
    simp [resolve, GrantRecovery.StateOf.resolve, atKey] at rawCommit
  | terminal assigned recorded =>
    simp only [resolve, GrantRecovery.StateOf.resolve, atKey, Prod.map, id_eq] at rawCommit
    split at rawCommit
    · simp only [Authorized.StateOf.resolve, atKey] at rawCommit
      split at rawCommit <;> (try split at rawCommit) <;> cases rawCommit
    · cases rawCommit
  | pending current =>
    simp only [resolve, GrantRecovery.StateOf.resolve, atKey, Prod.map, id_eq] at rawCommit ⊢
    split at rawCommit
    · rename_i eligible
      simp only [eligible, ↓reduceIte]
      simp only [Authorized.StateOf.resolve, atKey] at rawCommit ⊢
      split at rawCommit
      · rename_i auth
        simp [auth, read, Authorized.StateOf.read, Authorized.StateOf.history,
          Completion.HistoryOf.read, Authorized.EntryOf.observe, Observation.ofCompletion]
      · cases rawCommit
    · cases rawCommit

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- An exact retry receives the earlier commit classification and changes no evidence. -/
public theorem resolve_replay (state : State OperationId Claimant Descriptor Reference) (key : Key)
    (claimant : Claimant) (assignment : Assignment) (decision : Decision Reference)
    (authorized : (state.authority.resolve key claimant assignment decision.status).1 = .alreadyCommitted)
    (recorded : state.read key = .terminal decision) :
    state.resolve key claimant assignment decision = (.alreadyCommitted, state) := by
  cases atKey : state.raw.authority key with
  | unknown | pending _ =>
    simp [read, Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.observe, Observation.ofCompletion, atKey] at recorded
  | terminal assigned prev =>
    simp [read, Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.observe, Observation.ofCompletion, atKey] at recorded
    subst prev
    have hcur : state.authority.currentRecord key = state.raw.currentRecord key := rfl
    have hauth : state.authority.authority key = (state.raw.authority key).map Decision.status := rfl
    unfold resolve
    simp only [GrantRecovery.StateOf.resolve, hauth, hcur, atKey, Authorized.EntryOf.map,
      Prod.map, id_eq] at authorized ⊢
    by_cases eligible :
        (state.raw.currentRecord key).map
          (fun (_, record) => (record.request.claimant, record.receipt)) =
          some (claimant, .granted assignment)
    · rw [ite_eq_left eligible] at authorized
      rw [ite_eq_left eligible]
      simp only [Authorized.StateOf.resolve, hauth, atKey, Authorized.EntryOf.map] at authorized ⊢
      by_cases auth : assignment = assigned
      · simp [auth]
      · simp [auth] at authorized
    · rw [ite_eq_right eligible] at authorized
      cases authorized

omit [DecidableEq OperationId] [DecidableEq Descriptor] in
/-- A different evidence reference conflicts even when status-only replay agrees. -/
public theorem resolve_conflicting_evidence (state : State OperationId Claimant Descriptor Reference)
    (key : Key) (claimant : Claimant) (assignment : Assignment) {recorded proposed : Reference}
    (authorized : (state.authority.resolve key claimant assignment .succeeded).1 = .alreadyCommitted)
    (accepted : state.read key = .terminal (.succeeded recorded)) (different : proposed ≠ recorded) :
    state.resolve key claimant assignment (.succeeded proposed) = (.conflict, state) := by
  cases atKey : state.raw.authority key with
  | unknown | pending _ =>
    simp [read, Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.observe, Observation.ofCompletion, atKey] at accepted
  | terminal assigned prev =>
    simp [read, Authorized.StateOf.read, Authorized.StateOf.history, Completion.HistoryOf.read,
      Authorized.EntryOf.observe, Observation.ofCompletion, atKey] at accepted
    subst prev
    have hcur : state.authority.currentRecord key = state.raw.currentRecord key := rfl
    have hauth : state.authority.authority key = (state.raw.authority key).map Decision.status := rfl
    unfold resolve
    simp only [GrantRecovery.StateOf.resolve, hauth, hcur, atKey, Authorized.EntryOf.map,
      Prod.map, id_eq] at authorized ⊢
    by_cases eligible :
        (state.raw.currentRecord key).map
          (fun (_, record) => (record.request.claimant, record.receipt)) =
          some (claimant, .granted assignment)
    · rw [ite_eq_left eligible] at authorized
      rw [ite_eq_left eligible]
      simp only [Authorized.StateOf.resolve, hauth, atKey, Authorized.EntryOf.map] at authorized ⊢
      by_cases auth : assignment = assigned
      · simp [auth, different]
      · simp [auth] at authorized
    · rw [ite_eq_right eligible] at authorized
      cases authorized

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
