module

public import HydraSemantics.WithReceipts
public import HydraStoreApi.Evaluation
public import HydraEvaluation.ShardAuthority.Replacement
public import HydraEvaluationApi.ShardAuthority.Types
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Directed
import all HydraEvaluation.ShardAuthority.Replacement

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
public abbrev Command (Id Worker Scope Evidence : Type*) :=
  CommandOf Id Worker Scope Evidence (Successors Id Scope)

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
  ext name; simp only [accounted, failedNames, pendingNames, initial, Set.mem_empty_iff_false,
    false_and, exists_false, Set.empty_union, Set.mem_union, Set.mem_ofPred_eq, false_or]
  exact ⟨fun ⟨_, _, f, m⟩ => by split at f <;> cases f; exact m,
    fun m => ⟨root, .waiting scope, by simp, m⟩⟩

omit [DecidableEq Operation] in
/-- Separate the new contribution (empty on removal) from the unaffected keys. -/
private theorem pending_update (denote : Scope → Set Name) (id : Id)
    (next : State Operation Id Worker Scope Evidence Name) {row : Option (Obligation Scope Worker)}
    (updated : Function.update state.frontier id row = next.frontier) :
    next.pendingNames denote = row.elim ∅ (fun r => denote r.scope) ∪
      { name | ∃ k ≠ id, ∃ r, state.frontier k = some r ∧ name ∈ denote r.scope } := by
  unfold pendingNames; rw [← updated]
  ext name
  refine (Function.exists_update_iff state.frontier (a := id) (b := row)
    fun _ v => ∃ r, v = some r ∧ name ∈ denote r.scope).trans (or_congr ?_ Iff.rfl)
  cases row <;> simp only [Option.elim, reduceCtorEq, false_and, exists_false,
    Set.mem_empty_iff_false, Option.some.injEq, exists_eq_left']

omit [DecidableEq Operation] in
/-- A fresh delegation retains the other rows and adds exactly the waiting successors. -/
private theorem delegatingFrontier_eq_some {id : Id} {successors : Successors Id Scope}
    (fresh : state.successorsFresh successors id) (key : Id) (row : Obligation Scope Worker) :
    state.delegatingFrontier id successors key = some row ↔
      (key ≠ id ∧ state.frontier key = some row) ∨
        ∃ scope, successors key = some scope ∧ Obligation.waiting scope = row := by
  unfold delegatingFrontier
  cases hit : successors key with
  | none => simp only [ite_eq_iff, reduceCtorEq, and_false, false_and, false_or, exists_false, or_false, ne_eq]
  | some scope => simp only [(fresh key scope hit).2.1, reduceCtorEq, and_false, false_or,
      Option.some.injEq, exists_eq_left']

/-- An exact retry returns the original result with no new effect. -/
public theorem perform_replay (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence) (receipt : Receipt Worker)
    (recorded : state.records operation = some ⟨command, receipt⟩) :
    state.perform policy operation command = (.recorded receipt, state) := by
  classical
  simp [perform, recorded, WithReceipts.replayOrRun_replay recorded]

/-- A fresh command retains its exact result for retries, including refusals. -/
public theorem perform_remembers (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence)
    (fresh : state.records operation = none) :
    ∃ receipt, (state.perform policy operation command).1 = .recorded receipt ∧
      (state.perform policy operation command).2.records operation = some ⟨command, receipt⟩ := by
  classical
  exact ⟨(state.attempt policy command).1, by simp [perform, fresh],
    by simp [perform, fresh, WithReceipts.replayOrRun_fresh fresh]⟩

/-- Every existing record survives another operation, regardless of its reply. -/
public theorem perform_preserves_record (policy : Policy Id Worker Scope Evidence Name)
    (operation other : Operation) (command : Command Id Worker Scope Evidence)
    (record : Record Id Worker Scope Evidence) (recorded : state.records other = some record) :
    (state.perform policy operation command).2.records other = some record := by
  classical
  cases op : state.records operation with
  | none =>
    simpa [perform, op] using WithReceipts.replayOrRun_preserves
      state.records operation command (state.attempt policy command).1 other record recorded
  | some _ => simp [perform, op, recorded]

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
  omega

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
    have h : ¬ obligation.holds assignment := fun holds => stale ⟨obligation, found, holds⟩
    simp [perform, fresh, attempt, found, canDelegate, h]

/-- Fresh settlement binds one live obligation, its certificate and exact
scope equation to the entire update. An exact replay returns the same receipt
but need not have a live predecessor or recheck the certificate. -/
public theorem settle_effect (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (id : Id) (assignment : Assignment Worker)
    (certified : Scope) (evidence : Evidence) (successors : Successors Id Scope)
    (fresh : state.records operation = none)
    (accepted : (state.perform policy operation (.settle id assignment certified evidence successors)).1 =
      .recorded .settled) :
    let cmd := CommandOf.settle id assignment certified evidence successors
    ∃ old, state.frontier id = some old ∧
      (old.holds assignment ∧
        policy.certifies id assignment old.scope certified evidence ∧
        successors.keys.Finite ∧
        (∀ key scope, successors key = some scope →
          key ≠ id ∧ state.frontier key = none ∧ key ∉ state.used) ∧
        policy.denote certified ∪ successors.names policy.denote = policy.denote old.scope) ∧
      (state.perform policy operation cmd).2 = {
        frontier := fun key => match successors key with
          | some scope => some (.waiting scope)
          | none => if key = id then none else state.frontier key
        used := state.used ∪ successors.keys
        covered := state.covered ∪ policy.denote certified
        failed := state.failed
        records := Function.update state.records operation (some ⟨cmd, .settled⟩) } := by
  classical
  simp only [perform, fresh, attempt] at accepted
  split at accepted
  · rename_i old found
    split at accepted
    · rename_i permitted
      refine ⟨old, found, permitted, ?_⟩
      simp only [perform, fresh, attempt, found, ite_eq_left permitted,
        WithReceipts.replayOrRun_fresh fresh]
      rfl
    · cases accepted
  · cases accepted

/-- Every transition conserves the scope accounted for. Settlement replaces
one outstanding contribution with its certified scope and all its successors. -/
public theorem perform_accounted (policy : Policy Id Worker Scope Evidence Name)
    (operation : Operation) (command : Command Id Worker Scope Evidence) :
    (state.perform policy operation command).2.accounted policy.denote =
      state.accounted policy.denote := by
  classical
  unfold perform; split
  · rfl
  change (state.attempt policy command).2.accounted policy.denote = _
  cases command <;> simp only [attempt] <;> split <;> try rfl
  -- Separate the old obligation from the unaffected keys in every successful case.
  all_goals
    rename_i _ found
    split <;> try rfl
    unfold accounted
    rw [state.pending_update policy.denote _ state (Function.update_eq_self_iff.mpr found.symm)]
  · rw [state.pending_update policy.denote _ _ rfl]
    rfl
  · rename_i permitted
    obtain ⟨_, _, _, fresh, union⟩ := permitted
    simp only [delegated, failedNames, Option.elim, ← union, Set.union_assoc]
    rw [Set.union_left_comm (policy.denote _)]
    congr 3
    ext name
    simp only [pendingNames, Successors.names, Set.mem_ofPred_eq, Set.mem_union,
      state.delegatingFrontier_eq_some fresh, or_and_right, exists_or, and_assoc,
      exists_and_left, exists_exists_and_eq_and, Obligation.waiting]
    rw [or_comm]
  · rw [state.pending_update policy.denote _ _ rfl]
    ext name
    simp only [abandoned, failedNames, Option.elim, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff, Set.empty_union, or_and_right, exists_or, exists_eq_left, or_assoc]

omit [DecidableEq Id] [DecidableEq Operation] in
/-- In a ledger conserving the requested scope, an empty frontier without
failures gives exact coverage of the request. An empty frontier after
abandonment is insufficient for this conclusion. -/
public theorem readyToSeal_iff (denote : Scope → Set Name) (requested : Set Name)
    (conserved : state.accounted denote = requested) :
    state.readyToSeal requested ↔ (∀ id, state.frontier id = none) ∧ state.failed = ∅ := by
  refine ⟨fun ready => ⟨ready.1, ready.2.1⟩, fun ⟨empty, failed⟩ => ⟨empty, failed, ?_⟩⟩
  have pending : state.pendingNames denote = ∅ := by ext name; simp [pendingNames, empty]
  have cover : state.covered = requested := by simpa [accounted, failedNames, failed, pending] using conserved
  rw [cover]

end State
end Hydra.Evaluation.ShardAuthority

namespace Hydra.Controller.ShardAuthority.Refinement

open Hydra.Evaluation

/-- One permitted answer explains every positive from finitely many views
when each view has an explanation and any two explanations extend to one.
The views may overlap and need no ordering or terminal evidence. -/
public theorem common_of_directed {View Name Fact Diagnostic : Type}
    {observed : View → Name → Fact → Prop} {views : List View}
    {allowed : Set (Name → Outcome Fact Diagnostic)} (possible : allowed.Nonempty)
    (combine : DirectedOn (fun a b => ∀ name fact, a name = .present fact →
      b name = .present fact) allowed)
    (valid : ∀ view ∈ views, ∃ ref ∈ allowed,
      ∀ name fact, observed view name fact → ref name = .present fact) :
    ∃ ref ∈ allowed, ∀ view ∈ views, ∀ name fact,
      observed view name fact → ref name = .present fact := by
  induction views with
  | nil => obtain ⟨ref, permitted⟩ := possible; exact ⟨ref, permitted, by simp⟩
  | cons first rest ih =>
    obtain ⟨left, a, emits⟩ := valid first (by simp)
    obtain ⟨right, b, prior⟩ := ih fun v hv => valid v (List.mem_cons_of_mem _ hv)
    obtain ⟨ref, permitted, l, r⟩ := combine left a right b
    exact ⟨ref, permitted, fun view member _ _ found => by
      rcases List.mem_cons.mp member with rfl | tail
      · exact l _ _ (emits _ _ found)
      · exact r _ _ (prior view tail _ _ found)⟩

end Hydra.Controller.ShardAuthority.Refinement

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.Journal (Attempt)

/-- Equality of allocated numbers fixes both the chunk and the predecessor
epoch. In particular replacing an old worker with the same profile and
authority uses a different journal key. -/
private theorem attemptNumber_injective {count : Nat} {left right : Fin count} {e₁ e₂ : Nat}
    (equal : attemptNumber left e₁ = attemptNumber right e₂) : left = right ∧ e₁ = e₂ := by
  have linear := Nat.succ.inj equal
  have chunk := congrArg (fun index => index % count) linear
  have epoch := congrArg (fun index => index / count) linear
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt left.isLt, Nat.mod_eq_of_lt right.isLt] at chunk
  simp only [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt left.isLt), Nat.div_eq_of_lt left.isLt,
    Nat.div_eq_of_lt right.isLt, Nat.zero_add] at epoch
  exact ⟨Fin.ext chunk, epoch⟩

private theorem attempt_eq {count : Nat} {parent producer : Attempt} {chunk : Fin count} {epoch : Nat}
    (allocated : attempt parent chunk epoch = some producer) :
    producer.invocation = parent.invocation ∧ producer.number.toNat = attemptNumber chunk epoch := by
  by_cases fits : attemptNumber chunk epoch < UInt64.size <;> simp [attempt, fits] at allocated
  cases allocated; exact ⟨rfl, UInt64.toNat_ofNatLT⟩

/-- The actual wire attempt preserves the injectivity of the allocation. -/
public theorem attempt_injective {count : Nat} {parent producer : Attempt} {left right : Fin count}
    {e₁ e₂ : Nat} (first : attempt parent left e₁ = some producer)
    (second : attempt parent right e₂ = some producer) : left = right ∧ e₁ = e₂ :=
  attemptNumber_injective ((attempt_eq first).2.symm.trans (attempt_eq second).2)

end Hydra.Controller.ShardAuthority.Replacement
