module

public import HydraAuthorityLaws.Execution.GrantRecovery.Assignment
public import HydraAuthorityLaws.Execution.AuthorizedCompletion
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

variable {k : Key} {op other : Op} {req alt : Request Worker Work} {a : Assignment}

/-- A new successful receipt records the previous assignment count. -/
private theorem first_grant {t : State Op Worker Work} (edge : State.Step s t)
    (issued : t.records (k, op) = some ⟨req, .granted a⟩)
    (absent : s.records (k, op) ≠ some ⟨req, .granted a⟩) :
    a = Authorized.State.assignmentCount s.authority k ∧ t.latest k = some op := by
  cases edge with
  | reserve => exact (absent issued).elim
  | resolve =>
    unfold State.resolve at issued
    split at issued
    · exact (absent issued).elim
    split at issued <;> exact (absent issued).elim
  | grant target fresh request =>
    unfold State.grant at issued ⊢
    split at issued
    · by_cases same : (k, op) = (target, fresh)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        cases current : s.authority k with
        | unknown | terminal =>
          simp [State.remember, Authorized.State.assign, current, Semantics.WithReceipts.updateKey] at issued
        | pending prev =>
          by_cases eq : request.expected = prev
          · simp [State.remember, Authorized.State.assign, current, eq,
              Semantics.WithReceipts.updateKey] at issued
            simp [State.remember, Authorized.State.assign, current, eq,
              Authorized.State.assignmentCount, Authorized.Entry.assignment, issued.2]
          · simp [State.remember, Authorized.State.assign, current, eq,
              Semantics.WithReceipts.updateKey] at issued
      · exact (absent (by simpa [State.remember, Semantics.WithReceipts.updateKey, same] using issued)).elim
    · exact (absent issued).elim

private theorem grant_bound (steps : Relation.ReflTransGen State.Step .empty s)
    (issued : s.records (k, op) = some ⟨req, .granted a⟩) :
    a < Authorized.State.assignmentCount s.authority k := by
  induction steps with
  | refl => simp [State.empty] at issued
  | @tail prev next history edge ih =>
    by_cases old : prev.records (k, op) = some ⟨req, .granted a⟩
    · exact Nat.lt_of_lt_of_le (ih old)
        (Authorized.State.assignmentCount_le_of_steps (State.authority_steps (.single edge)) k)
    obtain ⟨_, latest⟩ := first_grant edge issued old
    have current := (State.assigned_iff (history.tail edge) k a).mpr ⟨op, req, latest, issued⟩
    simp [Authorized.State.assignmentCount, current]

/-- Within one generation, even past receipts identify at most one operation
and original request per assignment. Reachability rules out duplicate stamps across operations. -/
public theorem grant_unique (steps : Relation.ReflTransGen State.Step .empty s)
    (issued : s.records (k, op) = some ⟨req, .granted a⟩)
    (also : s.records (k, other) = some ⟨alt, .granted a⟩) :
    op = other ∧ req = alt := by
  suffices eq : op = other by
    subst other
    exact ⟨rfl, (Semantics.WithReceipts.Record.mk.inj (Option.some.inj (issued.symm.trans also))).1⟩
  induction steps with
  | refl => simp [State.empty] at issued
  | @tail prev next history edge ih =>
    by_cases old : prev.records (k, op) = some ⟨req, .granted a⟩
    · by_cases prior : prev.records (k, other) = some ⟨alt, .granted a⟩
      · exact ih old prior
      exact ((grant_bound history old).ne (first_grant edge also prior).1).elim
    obtain ⟨count, latest⟩ := first_grant edge issued old
    by_cases prior : prev.records (k, other) = some ⟨alt, .granted a⟩
    · exact ((grant_bound history prior).ne count).elim
    exact Option.some.inj (latest.symm.trans (first_grant edge also prior).2)

private theorem terminal_kept {u v : Authorized.State} {d : Outcome}
    (steps : Relation.ReflTransGen Authorized.State.Step u v) (terminal : u k = .terminal a d) :
    v k = .terminal a d := by
  induction steps with
  | refl => exact terminal
  | @tail prev _ _ edge ih =>
    cases edge with
    | reserve target =>
      by_cases same : k = target
      · subst target
        simp [Authorized.State.reserve, ih]
      unfold Authorized.State.reserve
      cases prev target <;> simp [same, ih]
    | assign target expected =>
      rw [State.authority_assign_entry]
      by_cases same : k = target
      · subst target
        simp [Authorized.State.assign, ih]
      simp [same, ih]
    | resolve target n result =>
      by_cases same : k = target
      · subst target
        simp [Authorized.State.resolve, ih, apply_ite Prod.snd]
      unfold Authorized.State.resolve
      split <;> first | exact ih | split <;> simp [same, ih]

/-- A first commit identifies the exact grant among all the generation's
receipts. Through any legal suffix the winner and decision remain fixed,
and exact grant replay does not restore dispatch eligibility. -/
public theorem committed_grant (steps : Relation.ReflTransGen State.Step .empty s)
    {who : Worker} {d : Outcome}
    (accepted : ((project s).resolve k who a d).1 = .committed)
    {t : State Op Worker Work}
    (later : Relation.ReflTransGen State.Step (s.resolve k who a d).2 t) :
    ∃ id, ∃ request : Request Worker Work, request.claimant = who ∧
      s.pendingDispatch k = some ⟨id, who, a, request.descriptor⟩ ∧
      t.authority k = .terminal a d ∧ (project t).winning k = some id ∧
      (∀ id' request', (project t).grants (k, id') = some ⟨request', .granted a⟩ ↔
        id' = id ∧ request' = request) ∧
      t.grant k id request = (.recorded (.granted a), t) ∧ t.pendingDispatch k = none ∧
      (project t).resolve k who a d = (.alreadyCommitted, project t) := by
  have won : (project s).status k = .pending ∧ (project s).winner k = some (who, .granted a) := by
    unfold Projection.resolve at accepted
    split at accepted <;> (try split at accepted) <;> simp_all
    split at accepted <;> contradiction
  have stamp := winner_assignment steps k who a won.2
  have pending : s.authority k = .pending (some a) := by
    have status : (s.authority k).observe = .pending := won.1
    cases current : s.authority k <;>
      simp_all [Authorized.Entry.observe, Authorized.Entry.assignment]
  obtain ⟨id, request, latest, record⟩ := (State.assigned_iff steps k a).mp stamp
  have worker := won.2
  simp [Projection.winner, project, latest, record] at worker
  have terminal : (s.resolve k who a d).2.authority k = .terminal a d := by
    simp [State.resolve, State.currentRecord, pending, latest, record, worker, Authorized.State.resolve]
  have fixed := terminal_kept (State.authority_steps later) terminal
  have suffix := Relation.ReflTransGen.head (State.Step.resolve s k who a d) later
  have reached := steps.trans suffix
  have saved := State.records_survive_steps suffix record
  obtain ⟨op', req', current, assigned⟩ := (State.assigned_iff reached k a).mp (by rw [fixed]; rfl)
  obtain ⟨rfl, rfl⟩ := grant_unique reached saved assigned
  refine ⟨_, _, worker, ?_, fixed, current, ?_, t.replay _ _ _ _ saved, ?_, ?_⟩
  · simp [State.pendingDispatch, State.currentRecord, pending, latest, record, worker]
  · intro id' request'
    constructor
    · exact fun matching => grant_unique reached matching saved
    · rintro ⟨rfl, rfl⟩
      exact saved
  · simp [State.pendingDispatch, fixed]
  · simp [Projection.resolve, Projection.winner, project, current, saved, worker, fixed, Authorized.Entry.observe]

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

/-- The ordinary write at one generation. The join is on its actual winning
operation. Reading back the same winner and proposed decision checks only
the target row. The last three clauses separately exclude collateral writes. -/
@[expose] public def Projection.GuardedWrite (before after : Projection Op Worker Work)
    (key : Key) (who : Worker) (stamp : Assignment) (outcome : Outcome) : Prop :=
  before.status key = .pending ∧
  (∃ op req, before.winning key = some op ∧
    before.grants (key, op) = some ⟨req, .granted stamp⟩ ∧ req.claimant = who ∧
    after.winning key = some op) ∧
  after.status key = .terminal outcome ∧
  (∀ other, other ≠ key → after.status other = before.status other) ∧
  (∀ other, other ≠ key → after.winning other = before.winning other) ∧
  after.grants = before.grants

omit [DecidableEq Op] [DecidableEq Work] in
/-- Given exact keyed snapshots, the field comparisons and frame characterize
a first commit and the full resulting rows in both execution orders. -/
public theorem guarded_write_iff (r next : Projection Op Worker Work) (key : Key)
    (who : Worker) (stamp : Assignment) (outcome : Outcome) :
    r.GuardedWrite next key who stamp outcome ↔
      r.postgresResolve key who stamp outcome = (.committed, next) ∧
      r.sqliteResolve key who stamp outcome = (.committed, next) := by
  rw [← resolve_orders_agree, and_self]
  constructor
  · rintro ⟨pending, ⟨id, request, winner, saved, bound, retained⟩, decision, statuses, winners, grants⟩
    have won : r.winner key = some (who, .granted stamp) := by
      simp [Projection.winner, winner, saved, bound]
    have unchanged : next.winning = r.winning := by
      funext i
      by_cases same : i = key
      · subst i
        exact retained.trans winner.symm
      exact winners i same
    have written : next.status = Function.update r.status key (.terminal outcome) := by
      funext i
      by_cases same : i = key
      · subst i
        simpa using decision
      simpa [Function.update_of_ne same] using statuses i same
    simp [Projection.sqliteResolve, pending, won, Projection.commit, ← written, ← unchanged, ← grants]
  · unfold Projection.sqliteResolve
    split
    · rename_i eligible
      rintro ⟨⟩
      obtain ⟨pending, matchGrant⟩ := eligible
      refine ⟨pending, ?_, by simp [Projection.commit], ?_, fun _ _ => rfl, rfl⟩
      · unfold Projection.winner at matchGrant
        split at matchGrant
        · contradiction
        rename_i id winner
        cases saved : r.grants (key, id) with
        | none => simp [saved] at matchGrant
        | some record =>
          simp [saved] at matchGrant
          exact ⟨id, record.request, winner, by rw [← matchGrant.2, saved], matchGrant.1, winner⟩
      · exact fun _ different => Function.update_of_ne different _ _
    · split_ifs <;> simp

/-- The guard on a later terminal comparison still checks identity and
assignment before comparing the proposed decision. -/
@[expose] public def retryResult (who : Worker) (stamp : Assignment) (outcome : Outcome)
    (caller : Worker) (proposed : Assignment) (decision : Outcome) : Authorized.ResolveResult :=
  if caller = who ∧ proposed = stamp then
    if decision = outcome then .alreadyCommitted else .conflict
  else .stale

/-- Every legal extension of the first write gives the same complete
projection on retry. Neither a changed assignment nor a changed claimant
can use the terminal decision as proof of authority. -/
public theorem retry_after_write (steps : Relation.ReflTransGen State.Step .empty s)
    {after : Projection Op Worker Work} {who : Worker} {d : Outcome}
    (write : (project s).GuardedWrite after k who a d) {t : State Op Worker Work}
    (later : Relation.ReflTransGen State.Step (s.resolve k who a d).2 t)
    (caller : Worker) (stamp : Assignment) (decision : Outcome) :
    let result := retryResult who a d caller stamp decision
    after = project (s.resolve k who a d).2 ∧
    (project t).status k = .terminal d ∧ (project t).winner k = some (who, .granted a) ∧
    (project t).postgresResolve k caller stamp decision = (result, project t) ∧
    (project t).sqliteResolve k caller stamp decision = (result, project t) := by
  have initial := ((guarded_write_iff ..).mp write).1
  rw [postgres_resolve_refines steps] at initial
  have first : ((project s).resolve k who a d).1 = .committed := by
    rw [resolve_project steps, initial]
  obtain ⟨id, req, bound, _, terminal, winning, unique, _⟩ := committed_grant steps first later
  have saved := (unique id req).mpr ⟨rfl, rfl⟩
  have won : (project t).winner k = some (who, .granted a) := by
    simp [Projection.winner, winning, saved, bound]
  have status : (project t).status k = .terminal d := by
    simp [project, terminal, Authorized.Entry.observe]
  refine ⟨(congrArg Prod.snd initial).symm, status, won, ?_⟩
  rw [← resolve_orders_agree, and_self]
  simp [Projection.sqliteResolve, status, won, retryResult, eq_comm]
  split_ifs <;> grind


/-- The latest operation's nullable numeric field is the assignment.
There is no independently trusted assignment column in the request. -/
public def Projection.assignment (r : Projection Op Worker Work) (key : Key) :
    Option Assignment :=
  match r.winner key with
  | some (_, .granted a) => some a
  | _ => none

private theorem assignment_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) :
    (project s).assignment k = (s.authority k).assignment := by
  cases h : (s.authority k).assignment with
  | some a =>
    obtain ⟨op, req, latest, recorded⟩ := (State.assigned_iff steps k a).mp h
    simp [Projection.assignment, Projection.winner, project, latest, recorded]
  | none =>
    unfold Projection.assignment
    split
    · next who a won => exact (h.symm.trans (winner_assignment steps k who a won)).symm
    · rfl

/-- Reservation only changes a missing or explicit unknown generation. -/
public def Projection.reserve (r : Projection Op Worker Work) (key : Key) :
    Projection Op Worker Work :=
  { r with status := History.reserve r.status key }

omit [DecidableEq Worker] [DecidableEq Op] [DecidableEq Work] in
public theorem reserve_project (s : State Op Worker Work) (k : Key) :
    (project s).reserve k = project (s.reserve k) := by
  unfold Projection.reserve project State.reserve
  congr 1
  funext key
  cases h : s.authority k <;> by_cases eq : key = k <;>
    simp [History.reserve, History.read, Authorized.State.reserve, eq, h, Authorized.Entry.observe]

/-- Read the operation record before comparing the current winner.
A first rejection inserts a receipt without advancing the winner. -/
public def Projection.grant (r : Projection Op Worker Work) (k : Key) (op : Op)
    (req : Request Worker Work) : Result × Projection Op Worker Work :=
  match r.grants (k, op) with
  | some old => (if req.claimant ≠ old.request.claimant then .claimantMismatch
      else if req = old.request then .recorded old.receipt else .conflict, r)
  | none =>
    let assigned := if r.status k = .pending ∧ req.expected = r.assignment k then
        some (req.expected.elim 0 Nat.succ) else none
    let receipt := assigned.elim Receipt.rejected Receipt.granted
    (.recorded receipt, { r with
      winning := if assigned.isSome then Function.update r.winning k (some op) else r.winning
      grants := Function.update r.grants (k, op) (some ⟨req, receipt⟩) })

/-- An accepted comparison changes the assignment but keeps pending status.
Only a fresh operation writes the receipt row. -/
public theorem grant_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key)
    (op : Op) (req : Request Worker Work) :
    (project s).grant k op req = (s.grant k op req).map id project := by
  have assignment := assignment_project steps k
  have status : (project s).status k = (s.authority k).observe := rfl
  unfold Projection.grant State.grant
  rw [assignment, status]
  cases h : s.records (k, op) with
  | some record => simp [project, h, Record.classify, Prod.map]
  | none =>
    have recEq : ∀ v, Function.update s.records (k, op) v =
        Semantics.WithReceipts.updateKey s.records (k, op) v := fun v => by
      funext x; by_cases hx : x = (k, op) <;>
        simp [Semantics.WithReceipts.updateKey, Function.update, hx]
    cases entry : s.authority k with
    | unknown | terminal =>
      simp [project, h, State.remember, Authorized.State.assign, entry,
        Authorized.Entry.observe, Prod.map, recEq]
    | pending current =>
      have unchanged : ∀ n, (fun key =>
          (Function.update s.authority k (.pending (some n)) key).observe) =
          fun key => (s.authority key).observe := by
        intro n
        funext key
        by_cases eq : key = k <;> simp [eq, entry, Authorized.Entry.observe]
      have latestEq : Function.update s.latest k (some op) =
          fun other => if other = k then some op else s.latest other := by
        funext other; by_cases h : other = k <;> simp [h]
      by_cases eq : req.expected = current <;>
        simp [project, h, State.remember, Authorized.State.assign, entry, eq,
          Authorized.Entry.observe, Authorized.Entry.assignment, Prod.map,
          recEq, latestEq]
      exact (unchanged _).symm

/-- Dispatch joins a pending generation to its own latest operation. -/
public def Projection.dispatch (r : Projection Op Worker Work) (k : Key) :
    Option (Dispatch Op Worker Work) :=
  match r.status k, r.winning k with
  | .pending, some op => match r.grants (k, op) with
    | some ⟨req, .granted a⟩ => some ⟨op, req.claimant, a, req.descriptor⟩
    | _ => none
  | _, _ => none

public theorem dispatch_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) :
    (project s).dispatch k = s.pendingDispatch k := by
  cases entry : s.authority k with
  | unknown | terminal =>
    simp [Projection.dispatch, State.pendingDispatch, project, entry, Authorized.Entry.observe]
  | pending current =>
    cases latest : s.latest k with
    | none => cases current <;> simp [Projection.dispatch, State.pendingDispatch, State.currentRecord,
        project, entry, latest, Authorized.Entry.observe]
    | some op =>
      cases row : s.records (k, op) with
      | none => cases current <;> simp [Projection.dispatch, State.pendingDispatch, State.currentRecord,
          project, entry, latest, row, Authorized.Entry.observe]
      | some record =>
        rcases record with ⟨req, r⟩
        cases r with
        | rejected => cases current <;> simp [Projection.dispatch, State.pendingDispatch,
            State.currentRecord, project, entry, latest, row, Authorized.Entry.observe]
        | granted n =>
          have won := (State.assigned_iff steps k n).mpr ⟨op, req, latest, row⟩
          simp [entry, Authorized.Entry.assignment] at won
          simp [Projection.dispatch, State.pendingDispatch, State.currentRecord,
            project, entry, latest, row, won, Authorized.Entry.observe]

end Hydra.Completion.GrantRecovery
