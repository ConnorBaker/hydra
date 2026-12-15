module

public import HydraCompletionApi.GrantRecovery.Assignment
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-!
# Resolution over decoded recoverable grants

These classifiers interpret one committed plain resolution without resource
holds or success references. A missing request and an explicit unknown both
read unknown. A null grant assignment means rejection. The proposal carries
a nonnull assignment and the authenticated claimant.

Each interpretation requires unique request and grant keys, immutable grant
records, a join on request, generation and winning operation, and lossless
fields with equality preserved by every comparison, including text. The
transaction must serialize the decision on that generation, keep the same
relevant view through classification and write only the specified status.
SQLite must count just the guarded update with no intervening DML.

The proofs concern decoded decisions. SQL execution, locking, encoding,
authentication, durability and receipt delivery remain separate obligations.
-/

namespace Hydra.Completion.GrantRecovery

open Authorized (Assignment)

/-- Keep one observation and winning operation per generation. The grant
supplies the claimant and assignment, even after the decision is terminal. -/
public structure Projection (Op Worker Work : Type*) where
  /-- The visible completion status of each generation. -/
  status : Key → Observation
  /-- The latest successful operation, if any. -/
  winning : Key → Option Op
  /-- Original requests and immutable receipts, including refusals. -/
  grants : Key × Op → Option (Record Worker Work)

variable {Op Worker Work : Type*}

/-- Retain the full grant history. Project away the model's assignment. -/
public def project (s : State Op Worker Work) : Projection Op Worker Work :=
  ⟨fun k => (s.authority k).observe, s.latest, s.records⟩

/-- Join on both the generation and its winning operation. -/
public def Projection.winner (r : Projection Op Worker Work) (k : Key) :
    Option (Worker × Receipt) :=
  match r.winning k with
  | none => none
  | some op => (r.grants (k, op)).map (fun row => (row.request.claimant, row.receipt))

private theorem winner_eq (s : State Op Worker Work) (k : Key) :
    (project s).winner k =
      (s.currentRecord k).map (fun (_, row) => (row.request.claimant, row.receipt)) := by
  cases h : s.latest k with
  | none => simp [project, Projection.winner, State.currentRecord, h]
  | some op =>
    cases g : s.records (k, op) <;> simp [project, Projection.winner, State.currentRecord, h, g]

/-- Change only the observation for the resolved generation. -/
public def Projection.commit (r : Projection Op Worker Work) (k : Key) (d : Outcome) : Projection Op Worker Work :=
  {r with status := Function.update r.status k (.terminal d)}

private theorem commit_eq (s : State Op Worker Work) (k : Key) (a : Assignment) (d : Outcome) :
    project {s with authority := Function.update s.authority k (.terminal a d)} = (project s).commit k d := by
  unfold project Projection.commit
  congr 1
  funext key
  by_cases h : key = k <;> simp [Function.update_apply, h, Authorized.Entry.observe]

variable [DecidableEq Worker]

/-- Resolve from the visible observation and grant, without storing a second
copy of the assignment. Every reply keeps the complete grant history. -/
public def Projection.resolve (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment)
    (d : Outcome) : Authorized.ResolveResult × Projection Op Worker Work :=
  match r.status k with
  | .unknown => (.unknown, r)
  | .pending =>
    if r.winner k = some (who, .granted a) then (.committed, r.commit k d) else (.stale, r)
  | .terminal old =>
    if r.winner k = some (who, .granted a) then
      (if d = old then .alreadyCommitted else .conflict, r)
    else (.stale, r)

variable [DecidableEq Op] [DecidableEq Work] {s : State Op Worker Work}

private theorem winner_assignment (steps : Relation.ReflTransGen State.Step .empty s)
    (k : Key) (who : Worker) (a : Assignment)
    (won : (project s).winner k = some (who, .granted a)) :
    (s.authority k).assignment = some a := by
  apply (State.assigned_iff steps k a).mpr
  cases latest : s.latest k with
  | none => simp [project, Projection.winner, latest] at won
  | some op =>
    cases grant : s.records (k, op) with
    | none => simp [project, Projection.winner, latest, grant] at won
    | some record =>
      simp [project, Projection.winner, latest, grant] at won
      exact ⟨op, record.request, rfl, by rw [grant, ← won.2]⟩

/-- Projection preserves both the reply and the complete projected successor. -/
public theorem resolve_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker)
    (a : Assignment) (d : Outcome) :
    (project s).resolve k who a d = (s.resolve k who a d).map id project := by
  have status : (project s).status k = (s.authority k).observe := rfl
  unfold Projection.resolve State.resolve
  rw [← winner_eq, status]
  cases h : s.authority k with
  | unknown => simp [Authorized.Entry.observe]
  | pending current =>
    by_cases won : (project s).winner k = some (who, .granted a)
    · have he := winner_assignment steps k who a won
      simp [h, Authorized.Entry.assignment] at he
      simp [Authorized.Entry.observe, won, Authorized.State.resolve, h, he, Prod.map, commit_eq]
    · simp [Authorized.Entry.observe, won]
  | terminal assigned recorded =>
    by_cases won : (project s).winner k = some (who, .granted a)
    · have he := winner_assignment steps k who a won
      simp [h, Authorized.Entry.assignment] at he
      simp [Authorized.Entry.observe, won, Authorized.State.resolve, h, he, Prod.map]
    · simp [Authorized.Entry.observe, won]

/-- PostgreSQL checks the locked request and winner before updating in
`Postgres.recoverableSchema` for the ordinary namespace. -/
public def Projection.postgresResolve (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment)
    (d : Outcome) : Authorized.ResolveResult × Projection Op Worker Work :=
  if r.status k = .unknown then (.unknown, r)
  else if r.winner k ≠ some (who, .granted a) then (.stale, r)
  else if r.status k = .terminal d then (.alreadyCommitted, r)
  else if r.status k ≠ .pending then (.conflict, r)
  else (.committed, r.commit k d)

/-- SQLite checks eligibility and verifies the guarded update in
`SQLiteHistory.resolveRecoverableUsing`. With no eligible operation it
classifies the unchanged row. A failed write check aborts the transaction. -/
public def Projection.sqliteResolve (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment)
    (d : Outcome) : Authorized.ResolveResult × Projection Op Worker Work :=
  if r.status k = .pending ∧ r.winner k = some (who, .granted a) then (.committed, r.commit k d)
  else if r.status k = .unknown then (.unknown, r)
  else if r.winner k ≠ some (who, .granted a) then (.stale, r)
  else if r.status k = .terminal d then (.alreadyCommitted, r)
  else (.conflict, r)

omit [DecidableEq Op] [DecidableEq Work] in
/-- Both orders agree on every decoded view, even before proving reachability. -/
public theorem resolve_orders_agree (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment)
    (d : Outcome) : r.sqliteResolve k who a d = r.postgresResolve k who a d := by
  cases h : r.status k <;> by_cases g : r.winner k = some (who, .granted a) <;>
    simp [Projection.sqliteResolve, Projection.postgresResolve, h, g]

/-- Checking first yields the abstract reply and projected successor. -/
public theorem postgres_resolve_refines (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker)
    (a : Assignment) (d : Outcome) :
    (project s).postgresResolve k who a d = (s.resolve k who a d).map id project := by
  rw [← resolve_project steps]
  cases h : (project s).status k <;> by_cases g : (project s).winner k = some (who, .granted a) <;>
    simp [Projection.resolve, Projection.postgresResolve, h, g, eq_comm]
  split <;> rfl

/-- Updating first yields the abstract reply and projected successor. -/
public theorem sqlite_resolve_refines (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker)
    (a : Assignment) (d : Outcome) :
    (project s).sqliteResolve k who a d = (s.resolve k who a d).map id project :=
  (resolve_orders_agree _ _ _ _ _).trans (postgres_resolve_refines steps k who a d)

/-- Replaying a historical grant is different from using it to resolve. -/
public theorem stale_even_for_same_worker :
    let k : Key := ⟨1, 0⟩
    let r := (State.empty : State Nat Nat Nat).reserve k
    let first := (r.grant k 4 ⟨7, none, 55⟩).2
    let second := (first.grant k 5 ⟨7, some 0, 56⟩).2
    let rows := project second
    let done := (rows.sqliteResolve k 7 1 .succeeded).2
    Relation.ReflTransGen State.Step State.empty second ∧
    rows.status k = .pending ∧
    rows.grants (k, 4) = some ⟨⟨7, none, 55⟩, .granted 0⟩ ∧
    (rows.sqliteResolve k 7 0 .succeeded).1 = .stale ∧
    (rows.sqliteResolve k 7 1 .succeeded).1 = .committed ∧
    (done.sqliteResolve k 7 0 .succeeded).1 = .stale ∧
    (done.sqliteResolve k 7 1 .succeeded).1 = .alreadyCommitted ∧
    (done.sqliteResolve k 7 1 .failed).1 = .conflict := by
  intro k r first second rows done
  refine ⟨.tail (.tail (.single (.reserve _ k)) (.grant r k 4 ⟨7, none, 55⟩))
    (.grant first k 5 ⟨7, some 0, 56⟩), ?_⟩
  repeat' constructor

/-- Arbitrary records with no reachable grant history can disagree with the
hidden assignment. Uniqueness of the decoded keys does not imply coherence. -/
public theorem mismatched_assignment :
    let k : Key := ⟨1, 0⟩
    let r := (State.empty : State Nat Nat Nat).reserve k
    let first := (r.grant k 4 ⟨7, none, 55⟩).2
    let broken := {first with authority := r.authority}
    (project broken).winner k = some (7, .granted 0) ∧
    (broken.resolve k 7 0 .succeeded).1 = .stale ∧
    ((project broken).sqliteResolve k 7 0 .succeeded).1 = .committed ∧
    ¬ Relation.ReflTransGen State.Step State.empty broken := by
  intro k r first broken
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro steps
  have impossible := winner_assignment steps k 7 0 rfl
  contradiction

end Hydra.Completion.GrantRecovery
