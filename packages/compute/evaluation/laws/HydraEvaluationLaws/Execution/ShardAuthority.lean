module

public import HydraSemantics.WithReceipts
public import Mathlib.Data.Set.Finite.Basic

/-!
One parent invocation owns a frontier of unresolved scopes. A child assignment
is authority to act on one of those obligations. Replacing the child changes
the authority without changing the outstanding scope. Atomically accounting
for a scope can certify coverage and delegate the rest.

This is the sequential history a durable authority must implement. A receipt
is historical evidence. It carries neither current execution authority nor a
promise about whether a physical worker has stopped. The enclosing service
binds the parent and input, authenticates claimants, and establishes the
meaning of child journal certificates. Positive report acceptance has its
own history. The frontier records which scopes still need an outcome.
-/

namespace Hydra.Evaluation.ShardAuthority

open Hydra.Semantics

/-- One child may act for one epoch of an obligation. -/
public structure Assignment (Worker : Type*) where
  /-- The fence that the child must present. -/
  epoch : Nat
  /-- The child named by the authority. -/
  worker : Worker
  deriving DecidableEq, Repr

/-- An unresolved scope, including before any child is assigned. -/
public structure Obligation (Scope Worker : Type*) where
  /-- The scope this obligation still accounts for. -/
  scope : Scope
  /-- The latest assignment fence, initially zero. -/
  epoch : Nat
  /-- The child holding authority, if assigned. -/
  worker : Option Worker

/-- The initial unresolved obligation has no assigned child. -/
public def Obligation.waiting (scope : Scope) : Obligation Scope Worker :=
  ⟨scope, 0, none⟩

/-- The obligation currently grants this exact authority. -/
public def Obligation.holds (obligation : Obligation Scope Worker)
    (assignment : Assignment Worker) : Prop :=
  obligation.epoch = assignment.epoch ∧ obligation.worker = some assignment.worker

/-- A proposal maps successor identities to scopes. The authority requires a
finite domain. Runtime representations may serialize or queue entries in any order. -/
public abbrev Successors (Id Scope : Type*) := Id → Option Scope

/-- The domain of the proposed successor map. -/
public def Successors.keys {Id Scope : Type*} (successors : Successors Id Scope) : Set Id :=
  { id | ∃ scope, successors id = some scope }

/-- Interpret the portion delegated by one settlement as the union of its
successor scopes. The scope vocabulary belongs to the evaluator adapter. -/
public def Successors.names {Id Scope Name : Type*} (successors : Successors Id Scope)
    (denote : Scope → Set Name) : Set Name :=
  { name | ∃ id scope, successors id = some scope ∧ name ∈ denote scope }

/-- The exact request bound to an operation identity. A claim names the epoch
it can replace. A settlement carries the scope certificate and all successors. -/
public inductive Command (Id Worker Scope Evidence : Type*) where
  | claim (id : Id) (expectedEpoch : Nat) (worker : Worker)
  | settle (id : Id) (assignment : Assignment Worker) (covered : Scope) (evidence : Evidence)
      (successors : Successors Id Scope)
  | abandon (id : Id) (assignment : Assignment Worker)

/-- The result retained for the first exact request, including refusal. -/
public inductive Receipt (Worker : Type*) where
  | assigned (assignment : Assignment Worker)
  | settled
  | abandoned
  | refused
  deriving DecidableEq, Repr

/-- A response either gives the historical receipt or reports conflicting reuse. -/
public inductive Reply (Worker : Type*) where
  | recorded (receipt : Receipt Worker)
  | conflict
  deriving DecidableEq, Repr

/-- The immutable request and reply under one operation identity. -/
public abbrev Record (Id Worker Scope Evidence : Type*) :=
  WithReceipts.Record (Command Id Worker Scope Evidence) (Receipt Worker)

/-- The scope interpretation and validity relation for a certificate.
`certifies id assignment requested covered evidence` establishes coverage
from the named child's exact run in the enclosing evaluation context. A
successful drained journal alone need not certify any names. -/
public structure Policy (Id Worker Scope Evidence Name : Type*) where
  denote : Scope → Set Name
  certifies : Id → Assignment Worker → Scope → Scope → Evidence → Prop

/-- Outstanding obligations, allocated identifiers, accumulated coverage and
explicit failures, and the operation history of one parent invocation. -/
public structure State (Operation Id Worker Scope Evidence Name : Type*) where
  frontier : Id → Option (Obligation Scope Worker)
  used : Set Id
  covered : Set Name
  failed : Set (Id × Scope)
  records : WithReceipts.Map Operation (Command Id Worker Scope Evidence) (Receipt Worker)

namespace State

variable {Operation Id Worker Scope Evidence Name : Type*}
variable [DecidableEq Id] [DecidableEq Operation]
variable (state : State Operation Id Worker Scope Evidence Name)

/-- A parent begins with one outstanding root even before a worker can claim it. -/
public def initial (root : Id) (scope : Scope) : State Operation Id Worker Scope Evidence Name :=
  ⟨fun id => if id = root then some (.waiting scope) else none, {root}, ∅, ∅, fun _ => none⟩

/-- Current authority at the effect boundary. Previously recorded receipts
may still be observed after this predicate becomes false. -/
public def authorized (id : Id) (assignment : Assignment Worker) : Prop :=
  ∃ obligation, state.frontier id = some obligation ∧ obligation.holds assignment

/-- The names still represented by some outstanding obligation. -/
public def pendingNames (denote : Scope → Set Name) : Set Name :=
  { name | ∃ id obligation, state.frontier id = some obligation ∧ name ∈ denote obligation.scope }

/-- An explicit failure remains an occurrence even when its scope denotes no names. -/
public def failedNames (denote : Scope → Set Name) : Set Name :=
  { name | ∃ failed ∈ state.failed, name ∈ denote failed.2 }

/-- The conserved union of certified, failed, and unresolved scope. Each
summand in the union retains its own meaning. Only covered names can be
used to justify absence in the corresponding discovery. -/
public def accounted (denote : Scope → Set Name) : Set Name :=
  state.covered ∪ (state.failedNames denote ∪ state.pendingNames denote)

/-- The parent ledger has no outstanding obligations or explicit failures and
establishes coverage for the requested scope. The evaluator correspondence
must additionally justify the joint meaning of the accepted discovery. -/
public def readyToSeal (requested : Set Name) : Prop :=
  (∀ id, state.frontier id = none) ∧ state.failed = ∅ ∧ requested ⊆ state.covered

private def replacement (id : Id) (obligation : Obligation Scope Worker) (worker : Worker) :
    State Operation Id Worker Scope Evidence Name :=
  { state with
    frontier := Function.update state.frontier id
      (some ⟨obligation.scope, obligation.epoch + 1, some worker⟩) }

private def successorsFresh (successors : Successors Id Scope) (retiring : Id) : Prop :=
  ∀ id scope, successors id = some scope →
    id ≠ retiring ∧ state.frontier id = none ∧ id ∉ state.used

private def delegatingFrontier (id : Id) (successors : Successors Id Scope) :
    Id → Option (Obligation Scope Worker) :=
  fun key => match successors key with
    | some scope => some (.waiting scope)
    | none => if key = id then none else state.frontier key

private def delegated (policy : Policy Id Worker Scope Evidence Name) (id : Id)
    (certified : Scope) (successors : Successors Id Scope) :
    State Operation Id Worker Scope Evidence Name :=
  { state with
    frontier := state.delegatingFrontier id successors
    used := state.used ∪ successors.keys
    covered := state.covered ∪ policy.denote certified }

private def abandoned (id : Id) (obligation : Obligation Scope Worker) :
    State Operation Id Worker Scope Evidence Name :=
  { state with
    frontier := Function.update state.frontier id none
    failed := state.failed ∪ {(id, obligation.scope)} }

private def canDelegate (policy : Policy Id Worker Scope Evidence Name) (id : Id)
    (obligation : Obligation Scope Worker) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope) : Prop :=
  obligation.holds assignment ∧ policy.certifies id assignment obligation.scope certified evidence ∧
    successors.keys.Finite ∧ state.successorsFresh successors id ∧
    policy.denote certified ∪ successors.names policy.denote = policy.denote obligation.scope

private noncomputable def attempt (policy : Policy Id Worker Scope Evidence Name)
    (command : Command Id Worker Scope Evidence) :
    Receipt Worker × State Operation Id Worker Scope Evidence Name := by
  classical
  exact match command with
    | .claim id expected worker =>
      match state.frontier id with
      | some obligation =>
        if obligation.epoch = expected then
          (.assigned ⟨expected + 1, worker⟩, state.replacement id obligation worker)
        else (.refused, state)
      | none => (.refused, state)
    | .settle id assignment certified evidence successors =>
      match state.frontier id with
      | some obligation =>
        if state.canDelegate policy id obligation assignment certified evidence successors then
          (.settled, state.delegated policy id certified successors)
        else (.refused, state)
      | none => (.refused, state)
    | .abandon id assignment =>
      match state.frontier id with
      | some obligation =>
        if obligation.holds assignment then (.abandoned, state.abandoned id obligation)
        else (.refused, state)
      | none => (.refused, state)

/-- Observe a historical receipt before inspecting the current frontier.
For a fresh operation the scope changes and its receipt install together. -/
public noncomputable def perform (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence) :
    Reply Worker × State Operation Id Worker Scope Evidence Name := by
  classical
  let outcome := state.attempt policy command
  let replayed := WithReceipts.replayOrRun state.records operation command outcome.1
  exact match state.records operation with
    | some _ =>
      (match replayed.1 with
        | .recorded receipt => .recorded receipt
        | .conflict => .conflict, state)
    | none => (.recorded outcome.1, { outcome.2 with records := replayed.2 })

omit [DecidableEq Operation] in
/-- The parent initially accounts for its entire request even if no worker is available. -/
public theorem initial_accounted (root : Id) (scope : Scope) (denote : Scope → Set Name) :
    (initial (Operation := Operation) (Worker := Worker) (Evidence := Evidence) root scope).accounted
      denote = denote scope := by
  have emptyFailures : (initial (Operation := Operation) (Worker := Worker) (Evidence := Evidence)
      root scope).failedNames denote = ∅ := by
    simp [initial, failedNames]
  unfold accounted
  rw [emptyFailures]
  ext name
  simp only [initial, pendingNames, Set.empty_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨id, obligation, found, named⟩
    split at found
    · cases found
      exact named
    · contradiction
  · intro member
    exact ⟨root, .waiting scope, by simp, member⟩

omit [DecidableEq Operation] in
private theorem pending_updated (denote : Scope → Set Name) (id : Id)
    (obligation : Obligation Scope Worker) (found : state.frontier id = some obligation) :
    state.pendingNames denote =
      denote obligation.scope ∪
        { name | ∃ key other, key ≠ id ∧ state.frontier key = some other ∧ name ∈ denote other.scope } := by
  ext name
  simp only [pendingNames, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨key, other, existsAt, member⟩
    by_cases here : key = id
    · subst key
      rw [found] at existsAt
      cases existsAt
      exact Or.inl member
    · exact Or.inr ⟨key, other, here, existsAt, member⟩
  · rintro (member | ⟨key, other, _, existsAt, member⟩)
    · exact ⟨id, obligation, found, member⟩
    · exact ⟨key, other, existsAt, member⟩

omit [DecidableEq Operation] in
private theorem pending_delegated (policy : Policy Id Worker Scope Evidence Name)
    (id : Id) (certified : Scope) (successors : Successors Id Scope)
    (fresh : state.successorsFresh successors id) :
    (state.delegated policy id certified successors).pendingNames policy.denote =
      successors.names policy.denote ∪
        { name | ∃ key other, key ≠ id ∧ state.frontier key = some other ∧
          name ∈ policy.denote other.scope } := by
  ext name
  simp only [pendingNames, delegated, Successors.names, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨key, other, atFrontier, named⟩
    cases existsAt : successors key with
    | none =>
      by_cases here : key = id
      · subst key
        simp [delegatingFrontier, existsAt] at atFrontier
      · exact Or.inr ⟨key, other, here, by simpa [delegatingFrontier, existsAt, here] using atFrontier,
          named⟩
    | some scope =>
      simp only [delegatingFrontier, existsAt, Option.some.injEq] at atFrontier
      subst other
      exact Or.inl ⟨key, scope, existsAt, named⟩
  · rintro (⟨key, scope, successor, named⟩ | ⟨key, other, notRetiring, existsAt, named⟩)
    · exact ⟨key, .waiting scope, by simp [delegatingFrontier, successor], named⟩
    · have missing : successors key = none := by
        cases found : successors key with
        | none => rfl
        | some scope =>
          have h := (fresh key scope found).2.1
          rw [existsAt] at h
          contradiction
      exact ⟨key, other, by simp [delegatingFrontier, missing, notRetiring, existsAt], named⟩

omit [DecidableEq Operation] in
private theorem account_replacement (denote : Scope → Set Name) (id : Id)
    (obligation : Obligation Scope Worker) (worker : Worker)
    (found : state.frontier id = some obligation) :
    (state.replacement id obligation worker).accounted denote = state.accounted denote := by
  have new := pending_updated (state.replacement id obligation worker) denote id
    ⟨obligation.scope, obligation.epoch + 1, some worker⟩ (by simp [replacement])
  have rest :
      { name | ∃ key other, key ≠ id ∧
        (state.replacement id obligation worker).frontier key = some other ∧ name ∈ denote other.scope } =
      { name | ∃ key other, key ≠ id ∧ state.frontier key = some other ∧ name ∈ denote other.scope } := by
    ext name
    simp only [replacement, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨key, other, different, there, named⟩ <;>
      exact ⟨key, other, different, by simpa [different] using there, named⟩
  unfold accounted
  rw [new, state.pending_updated denote id obligation found, rest]
  rfl

omit [DecidableEq Operation] in
private theorem account_abandoned (denote : Scope → Set Name) (id : Id)
    (obligation : Obligation Scope Worker) (found : state.frontier id = some obligation) :
    (state.abandoned id obligation).accounted denote = state.accounted denote := by
  have remainder :
      (state.abandoned id obligation).pendingNames denote =
        { name | ∃ key other, key ≠ id ∧ state.frontier key = some other ∧ name ∈ denote other.scope } := by
    ext name
    simp only [pendingNames, abandoned, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨key, other, there, covered⟩
      by_cases here : key = id
      · subst key
        simp at there
      · exact ⟨key, other, here, by simpa [here] using there, covered⟩
    · rintro ⟨key, other, here, there, named⟩
      exact ⟨key, other, by simpa [here] using there, named⟩
  have failed : (state.abandoned id obligation).failedNames denote =
      state.failedNames denote ∪ denote obligation.scope := by
    ext name
    simp only [abandoned, failedNames, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨failed, known | rfl, named⟩
      · exact Or.inl ⟨failed, known, named⟩
      · exact Or.inr named
    · rintro (⟨failed, known, named⟩ | named)
      · exact ⟨failed, Or.inl known, named⟩
      · exact ⟨(id, obligation.scope), Or.inr rfl, named⟩
  unfold accounted
  rw [remainder, state.pending_updated denote id obligation found, failed]
  simp [abandoned, Set.union_assoc]

omit [DecidableEq Operation] in
private theorem account_delegated (policy : Policy Id Worker Scope Evidence Name)
    (id : Id) (obligation : Obligation Scope Worker)
    (certified : Scope) (successors : Successors Id Scope)
    (found : state.frontier id = some obligation)
    (fresh : state.successorsFresh successors id)
    (partitions : policy.denote certified ∪ successors.names policy.denote =
      policy.denote obligation.scope) :
    (state.delegated policy id certified successors).accounted policy.denote =
      state.accounted policy.denote := by
  unfold accounted
  have sameFailures : (state.delegated policy id certified successors).failedNames policy.denote =
      state.failedNames policy.denote := rfl
  rw [state.pending_delegated policy id certified successors fresh,
    state.pending_updated policy.denote id obligation found, ← partitions, sameFailures]
  simp [delegated, Set.union_assoc, Set.union_left_comm]

/-- An exact retry returns the original result with no new effect. -/
public theorem perform_replay (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence) (receipt : Receipt Worker)
    (recorded : state.records operation = some ⟨command, receipt⟩) :
    state.perform policy operation command = (.recorded receipt, state) := by
  classical
  simp [perform, recorded, WithReceipts.replayOrRun_replay recorded]

/-- A changed request cannot use another command's receipt. -/
public theorem perform_conflict (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (original altered : Command Id Worker Scope Evidence) (receipt : Receipt Worker)
    (recorded : state.records operation = some ⟨original, receipt⟩) (changed : altered ≠ original) :
    state.perform policy operation altered = (.conflict, state) := by
  classical
  simp [perform, recorded, WithReceipts.replayOrRun_conflict recorded (Ne.symm changed)]

/-- A fresh command retains its exact result for retries, including refusals. -/
public theorem perform_remembers (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence)
    (fresh : state.records operation = none) :
    ∃ receipt, (state.perform policy operation command).1 = .recorded receipt ∧
      (state.perform policy operation command).2.records operation = some ⟨command, receipt⟩ := by
  classical
  exact ⟨(state.attempt policy command).1,
    by simp [perform, fresh],
    by simp [perform, fresh, WithReceipts.replayOrRun_fresh fresh]⟩

/-- Every existing record survives another operation, regardless of its reply. -/
public theorem perform_preserves_record (policy : Policy Id Worker Scope Evidence Name)
    (operation other : Operation) (command : Command Id Worker Scope Evidence)
    (record : Record Id Worker Scope Evidence) (recorded : state.records other = some record) :
    (state.perform policy operation command).2.records other = some record := by
  classical
  cases op : state.records operation with
  | none =>
    simpa [perform, op] using
      WithReceipts.replayOrRun_preserves state.records operation command
        (state.attempt policy command).1 other record recorded
  | some _ => simp [perform, op, recorded]

omit state in
/-- Single-command transitions of a shard authority state under a fixed policy. -/
public inductive Step (policy : Policy Id Worker Scope Evidence Name) :
    State Operation Id Worker Scope Evidence Name → State Operation Id Worker Scope Evidence Name → Prop where
  /-- Apply a fresh command or replay/reject an existing operation identity. -/
  | perform (s : State Operation Id Worker Scope Evidence Name)
      (operation : Operation) (command : Command Id Worker Scope Evidence) :
    Step policy s (s.perform policy operation command).2

omit state in
/-- Receipt-preservation witness for finite shard authority histories. -/
public noncomputable def receiptsHom (policy : Policy Id Worker Scope Evidence Name) :
    WithReceipts.Hom (State Operation Id Worker Scope Evidence Name) Operation
      (Command Id Worker Scope Evidence) (Receipt Worker) where
  records := State.records
  step := Step policy
  preserves {before after} step := by
    cases step with
    | perform operation command =>
      intro other record recorded
      exact before.perform_preserves_record policy operation other command record recorded

/-- Opening a fresh assignment preserves the obligation and expires every
older assignment, even if it names the same worker. -/
public theorem claim_fences (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (expected : Nat) (worker : Worker)
    (fresh : state.records operation = none)
    (obligation : Obligation Scope Worker) (found : state.frontier id = some obligation)
    (current : obligation.epoch = expected) :
    let result := state.perform policy operation (.claim id expected worker)
    result.1 = .recorded (.assigned ⟨expected + 1, worker⟩) ∧
      result.2.authorized id ⟨expected + 1, worker⟩ ∧
      (∀ old : Assignment Worker, old.epoch ≤ expected → ¬ result.2.authorized id old) := by
  classical
  simp [perform, fresh, attempt, found, current, replacement, authorized, Obligation.holds]
  intro old older epoch _
  rw [← epoch] at older
  exact (Nat.not_succ_le_self expected) older

/-- Once a child loses authority, a newly submitted settlement has no scope
effect. Its refusal can be replayed using the usual operation history. -/
public theorem stale_settlement_refused (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope)
    (fresh : state.records operation = none) (stale : ¬ state.authorized id assignment) :
    let result := state.perform policy operation (.settle id assignment certified evidence successors)
    result.1 = .recorded .refused ∧ result.2.frontier = state.frontier ∧
      result.2.covered = state.covered ∧ result.2.failed = state.failed := by
  classical
  cases found : state.frontier id with
  | none => simp [perform, fresh, attempt, found]
  | some obligation =>
    have lacksAuthority : ¬ obligation.holds assignment := fun holds =>
      stale ⟨obligation, found, holds⟩
    simp [perform, fresh, attempt, found, canDelegate, lacksAuthority]

/-- Abandoning a scope creates an explicit failure and rules out successful
parent closure, even when the abandoned scope denotes the empty set. -/
public theorem abandoned_inhibits_seal (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (fresh : state.records operation = none)
    (accepted : (state.perform policy operation (.abandon id assignment)).1 = .recorded .abandoned)
    (requested : Set Name) :
    ¬ (state.perform policy operation (.abandon id assignment)).2.readyToSeal requested := by
  classical
  cases found : state.frontier id with
  | none => simp [perform, fresh, attempt, found] at accepted
  | some obligation =>
    by_cases authorized : obligation.holds assignment
    · intro ready
      have emptied : state.failed ∪ {(id, obligation.scope)} = ∅ := by
        simpa [perform, fresh, attempt, found, authorized, abandoned] using ready.2.1
      have occurrence : (id, obligation.scope) ∈ state.failed ∪ {(id, obligation.scope)} :=
        Or.inr rfl
      rw [emptied] at occurrence
      exact occurrence
    · simp [perform, fresh, attempt, found, authorized] at accepted

/-- A successful fresh settlement exposes the exact frontier update and its
receipt together. The predecessor disappears and every successor starts as an
unassigned obligation. Every other row keeps its original state. -/
public theorem settle_installs (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope)
    (fresh : state.records operation = none)
    (accepted : (state.perform policy operation (.settle id assignment certified evidence successors)).1 =
      .recorded .settled) :
    let next := (state.perform policy operation (.settle id assignment certified evidence successors)).2
    next.records operation = some ⟨.settle id assignment certified evidence successors, .settled⟩ ∧
      next.frontier id = none ∧ next.covered = state.covered ∪ policy.denote certified ∧
      (∀ key, key ≠ id → next.frontier key =
        match successors key with
        | some scope => some (.waiting scope)
        | none => state.frontier key) := by
  classical
  cases found : state.frontier id with
  | none => simp [perform, fresh, attempt, found] at accepted
  | some obligation =>
    by_cases permitted : state.canDelegate policy id obligation assignment certified evidence successors
    · have missing : successors id = none := by
        cases successor : successors id with
        | none => rfl
        | some scope => exact False.elim ((permitted.2.2.2.1 id scope successor).1 rfl)
      simp [perform, fresh, WithReceipts.replayOrRun_fresh fresh, attempt, found, permitted,
        delegated, delegatingFrontier, missing]
      intro key different
      cases successors key <;> simp [different]
    · simp [perform, fresh, attempt, found, permitted] at accepted

/-- A successful fresh settlement uses a certificate for the current
assignment and the exact retired scope. Receipt replay uses the original
commit as evidence instead of asking the certificate policy again. -/
public theorem settle_justified (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope)
    (fresh : state.records operation = none)
    (accepted : (state.perform policy operation (.settle id assignment certified evidence successors)).1 =
      .recorded .settled) :
    ∃ obligation, state.frontier id = some obligation ∧ obligation.holds assignment ∧
      policy.certifies id assignment obligation.scope certified evidence ∧ successors.keys.Finite ∧
      policy.denote certified ∪ successors.names policy.denote = policy.denote obligation.scope := by
  classical
  cases found : state.frontier id with
  | none => simp [perform, fresh, attempt, found] at accepted
  | some obligation =>
    by_cases permitted : state.canDelegate policy id obligation assignment certified evidence successors
    · exact ⟨obligation, rfl, permitted.1, permitted.2.1, permitted.2.2.1, permitted.2.2.2.2⟩
    · simp [perform, fresh, attempt, found, permitted] at accepted

/-- A successful fresh settlement cannot reuse a predecessor, an outstanding
key, or an already allocated historical key. -/
public theorem settled_successor_was_fresh (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope)
    (fresh : state.records operation = none)
    (accepted : (state.perform policy operation (.settle id assignment certified evidence successors)).1 =
      .recorded .settled)
    (key : Id) (scope : Scope) (proposed : successors key = some scope) :
    key ≠ id ∧ state.frontier key = none ∧ key ∉ state.used := by
  classical
  cases found : state.frontier id with
  | none => simp [perform, fresh, attempt, found] at accepted
  | some obligation =>
    by_cases permitted : state.canDelegate policy id obligation assignment certified evidence successors
    · exact permitted.2.2.2.1 key scope proposed
    · simp [perform, fresh, attempt, found, permitted] at accepted

/-- Every transition conserves the scope accounted for. Settlement replaces
one outstanding contribution with its certified scope and all its successors. -/
public theorem perform_accounted (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence) :
    (state.perform policy operation command).2.accounted policy.denote =
      state.accounted policy.denote := by
  classical
  unfold perform
  split
  · rfl
  · cases command with
    | claim id expected worker =>
      simp only [attempt]
      split
      · rename_i obligation found
        split
        · exact state.account_replacement policy.denote id obligation worker found
        · rfl
      · rfl
    | settle id assignment certified evidence successors =>
      simp only [attempt]
      split
      · rename_i obligation found
        split
        · rename_i allowed
          exact state.account_delegated policy id obligation certified successors found
            allowed.2.2.2.1 allowed.2.2.2.2
        · rfl
      · rfl
    | abandon id assignment =>
      simp only [attempt]
      split
      · rename_i obligation found
        split
        · exact state.account_abandoned policy.denote id obligation found
        · rfl
      · rfl

/-- Replay a finite committed request history through the reference authority. -/
public noncomputable def replay (policy : Policy Id Worker Scope Evidence Name)
    (commands : List (Operation × Command Id Worker Scope Evidence)) :
    State Operation Id Worker Scope Evidence Name :=
  commands.foldl (fun current (operation, command) => (current.perform policy operation command).2) state

/-- A history of retries, grants, splits, or failures preserves the initially
accounted scope. This law concerns safety and makes no progress claim. -/
public theorem replay_accounted (policy : Policy Id Worker Scope Evidence Name)
    (commands : List (Operation × Command Id Worker Scope Evidence)) :
    (state.replay policy commands).accounted policy.denote = state.accounted policy.denote := by
  induction commands generalizing state with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨operation, command⟩
    simp only [replay, List.foldl_cons]
    exact (ih _).trans (state.perform_accounted policy operation command)

omit [DecidableEq Id] [DecidableEq Operation] in
/-- In a ledger conserving the requested scope, an empty frontier without
failures gives exact coverage of the request. An empty frontier after
abandonment is insufficient for this conclusion. -/
public theorem readyToSeal_iff (denote : Scope → Set Name) (requested : Set Name)
    (conserved : state.accounted denote = requested) :
    state.readyToSeal requested ↔ (∀ id, state.frontier id = none) ∧ state.failed = ∅ := by
  constructor
  · exact fun ready => ⟨ready.1, ready.2.1⟩
  · rintro ⟨empty, failed⟩
    have pending : state.pendingNames denote = ∅ := by
      ext name
      simp [pendingNames, empty]
    refine ⟨empty, failed, ?_⟩
    have cover : state.covered = requested := by
      simpa [accounted, failedNames, failed, pending] using conserved
    rw [cover]

/-- A frontier with successful coverage and no explicit failures stays ready
to seal. Fresh commands have no scope effect after every obligation has closed. -/
public theorem readyToSeal_preserved (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence)
    (requested : Set Name) (ready : state.readyToSeal requested) :
    (state.perform policy operation command).2.readyToSeal requested := by
  classical
  cases saved : state.records operation with
  | some _ => simpa [perform, saved] using ready
  | none =>
    rcases ready with ⟨closed, succeeded, coverage⟩
    cases command <;> simp [perform, saved, attempt, closed, readyToSeal, succeeded, coverage]

private def examplePolicy : Policy Bool Unit Bool Unit Unit where
  denote scope := if scope then Set.univ else ∅
  certifies _ _ _ covered _ := covered = false

private def exampleRoot : State Nat Bool Unit Bool Unit Unit :=
  initial false true

private noncomputable def exampleClaimed : State Nat Bool Unit Bool Unit Unit :=
  (exampleRoot.perform examplePolicy 0 (.claim false 0 ())).2

private def exampleSuccessors : Successors Bool Bool :=
  fun key => if key then some true else none

private def exampleRequest : Command Bool Unit Bool Unit :=
  .settle false ⟨1, ()⟩ false () exampleSuccessors

private theorem exampleFresh : exampleClaimed.records 1 = none := by
  simp [exampleClaimed, exampleRoot, perform, initial, WithReceipts.replayOrRun, WithReceipts.updateKey]

private theorem exampleSettled : (exampleClaimed.perform examplePolicy 1 exampleRequest).1 =
    .recorded .settled := by
  classical
  let root : Obligation Bool Unit := ⟨true, 1, some ()⟩
  have atRoot : exampleClaimed.frontier false = some root := by
    simp [root, exampleClaimed, exampleRoot, perform, initial, attempt, replacement, Obligation.waiting]
  have newKeys : exampleClaimed.successorsFresh exampleSuccessors false := by
    intro id scope successor
    cases id with
    | false => simp [exampleSuccessors] at successor
    | true =>
      simp [exampleClaimed, exampleRoot, perform, initial, attempt, replacement, Obligation.waiting]
  have covers : examplePolicy.denote false ∪ exampleSuccessors.names examplePolicy.denote =
      examplePolicy.denote root.scope := by
    have everywhere : exampleSuccessors.names examplePolicy.denote = Set.univ := by
      ext name
      simp only [Successors.names, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨true, true, rfl, Set.mem_univ name⟩
    rw [everywhere]
    simp [examplePolicy, root]
  have allowed : exampleClaimed.canDelegate examplePolicy false root ⟨1, ()⟩ false ()
      exampleSuccessors :=
    ⟨⟨rfl, rfl⟩, rfl, Set.toFinite _, newKeys, covers⟩
  simp [exampleRequest, perform, exampleFresh, attempt, atRoot, allowed]

/-- A fully delegated root has a successful receipt but keeps the parent
open. Losing the reply preserves that result and keeps the same successor on
retry. An altered command under the same identity conflicts. Deleting the
predecessor alone would lose the entire outstanding scope. -/
public theorem split_crash_collision_example :
    ∃ (before : State Nat Bool Unit Bool Unit Unit) (policy : Policy Bool Unit Bool Unit Unit)
      (request : Command Bool Unit Bool Unit),
      let result := before.perform policy 1 request
      result.1 = .recorded .settled ∧
        result.2.frontier false = none ∧
        result.2.frontier true = some (.waiting true) ∧
        ¬ result.2.readyToSeal Set.univ ∧
        result.2.perform policy 1 request = (.recorded .settled, result.2) ∧
        result.2.perform policy 1 (.abandon false ⟨1, ()⟩) = (.conflict, result.2) ∧
        result.2.accounted policy.denote = Set.univ ∧
        ({ before with frontier := Function.update before.frontier false none } :
          State Nat Bool Unit Bool Unit Unit).accounted policy.denote = ∅ := by
  refine ⟨exampleClaimed, examplePolicy, exampleRequest, ?_⟩
  let result := exampleClaimed.perform examplePolicy 1 exampleRequest
  have installed := exampleClaimed.settle_installs examplePolicy 1 false ⟨1, ()⟩ false ()
    exampleSuccessors exampleFresh exampleSettled
  change result.2.records 1 = some ⟨exampleRequest, .settled⟩ ∧ _ at installed
  have successor : result.2.frontier true = some (.waiting true) := by
    exact installed.2.2.2 true (by decide)
  refine ⟨exampleSettled, installed.2.1, successor, ?_,
    result.2.perform_replay examplePolicy 1 exampleRequest .settled installed.1,
    result.2.perform_conflict examplePolicy 1 exampleRequest (.abandon false ⟨1, ()⟩)
      .settled installed.1 (by simp [exampleRequest]), ?_, ?_⟩
  · intro ready
    have impossible := ready.1 true
    rw [successor] at impossible
    contradiction
  · change result.2.accounted examplePolicy.denote = Set.univ
    rw [exampleClaimed.perform_accounted]
    change (exampleRoot.perform examplePolicy 0 (.claim false 0 ())).2.accounted
      examplePolicy.denote = Set.univ
    rw [exampleRoot.perform_accounted]
    exact initial_accounted _ _ _
  · have late :
        Function.update exampleClaimed.frontier false none = fun _ => none := by
      funext id
      cases id <;>
        simp [exampleClaimed, exampleRoot, perform, initial, attempt, replacement, Obligation.waiting]
    rw [late]
    simp [accounted, pendingNames, failedNames, exampleClaimed, exampleRoot, perform, initial, attempt,
      replacement, Obligation.waiting]

end State
end Hydra.Evaluation.ShardAuthority
