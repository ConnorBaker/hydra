module

public import HydraAuthorityLaws.Execution.GrantRecovery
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
open Authorized.State (assignmentCount assignmentCount_le_of_steps)
open Semantics.WithReceipts (Map updateKey)

/-- Keep one observation and winning operation per generation. The grant
supplies the claimant and assignment, even after the decision is terminal. -/
public structure Projection (Op Worker Work : Type*) where
  /-- The visible completion status of each generation. -/
  status : Key → Observation
  /-- The latest successful operation, if any. -/
  winning : Key → Option Op
  /-- Original requests and immutable receipts, including refusals. -/
  grants : Map (Key × Op) (Request Worker Work) Receipt

variable {Op Worker Work : Type*}

/-- Retain the full grant history. Project away the model's assignment. -/
public def project (s : State Op Worker Work) : Projection Op Worker Work :=
  ⟨s.authority.history, s.latest, s.records⟩

/-- Join on both the generation and its winning operation. -/
public def Projection.winner (r : Projection Op Worker Work) (k : Key) :
    Option (Worker × Receipt) :=
  (r.winning k).bind fun op => (r.grants (k, op)).map fun row => (row.request.claimant, row.receipt)

private theorem winner_granted {r : Projection Op Worker Work} {k : Key} {who : Worker} {a : Assignment}
    (won : r.winner k = some (who, .granted a)) :
    ∃ op req, r.winning k = some op ∧ r.grants (k, op) = some ⟨req, .granted a⟩ ∧ req.claimant = who := by
  obtain ⟨op, latest, saved⟩ := Option.bind_eq_some_iff.mp won
  obtain ⟨⟨req, receipt⟩, entry, eq⟩ := Option.map_eq_some_iff.mp saved
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨op, req, latest, entry, rfl⟩

/-- Change only the observation for the resolved generation. -/
public def Projection.commit (r : Projection Op Worker Work) (k : Key) (d : Outcome) : Projection Op Worker Work :=
  {r with status := Function.update r.status k (.terminal d)}

variable [DecidableEq Worker]

/-- Resolve from the visible observation and grant, without storing a second
copy of the assignment. Every reply keeps the complete grant history. -/
public def Projection.resolve (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment) (d : Outcome) :
    Authorized.ResolveResult × Projection Op Worker Work :=
  match r.status k with
  | .unknown => (.unknown, r)
  | .pending => if r.winner k = some (who, .granted a) then (.committed, r.commit k d) else (.stale, r)
  | .terminal old => if r.winner k = some (who, .granted a) then (if d = old then .alreadyCommitted else .conflict, r) else (.stale, r)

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

/-- Both orders implement the same comparison on *all* decoded views. -/
private theorem resolve_orders_agree (r : Projection Op Worker Work) (k : Key) (who : Worker) (a : Assignment) (d : Outcome) :
    r.sqliteResolve k who a d = r.postgresResolve k who a d ∧ r.postgresResolve k who a d = r.resolve k who a d := by
  cases h : r.status k <;> by_cases g : r.winner k = some (who, .granted a) <;>
    simp [Projection.sqliteResolve, Projection.postgresResolve, Projection.resolve, h, g, eq_comm]
  split <;> rfl

variable [DecidableEq Op] [DecidableEq Work] {s : State Op Worker Work}

/-- The latest operation's nullable numeric field is the assignment.
There is no independently trusted assignment column in the request. -/
public def Projection.assignment (r : Projection Op Worker Work) (key : Key) : Option Assignment :=
  match r.winner key with | some (_, .granted a) => some a | _ => none

private theorem assignment_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) :
    (project s).assignment k = (s.authority k).assignment := by
  apply Option.ext; intro a; rw [State.assigned_iff steps]; constructor
  · unfold Projection.assignment; split <;> intro eq <;> cases eq
    obtain ⟨op, req, w, saved, _⟩ := winner_granted ‹_›
    exact ⟨op, req, w, saved⟩
  · rintro ⟨op, req, latest, recorded⟩; simp [Projection.assignment, Projection.winner, project, latest, recorded]

/-- Reachability links the decoded grant to the assignment checked by the authority. -/
private theorem resolve_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker) (a : Assignment) (d : Outcome) :
    (project s).resolve k who a d = (s.resolve k who a d).map id project := by
  have joined : (project s).winner k = (s.currentRecord k).map (fun (_, row) => (row.request.claimant, row.receipt)) := by
    cases h : s.latest k <;> simp [project, Projection.winner, State.currentRecord, h, Option.map_map, Function.comp_def]
  unfold Projection.resolve State.resolve; rw [← joined, show (project s).status k = (s.authority k).observe from rfl]
  by_cases won : (project s).winner k = some (who, .granted a)
  · have stamp := assignment_project steps k
    cases entry : s.authority k <;> simp [Projection.assignment, won, entry, Authorized.Entry.assignment] at stamp
    all_goals simp [Authorized.Entry.observe, won, Authorized.State.resolve, entry, ← stamp, Prod.map]
    simp [Projection.commit, project, Authorized.State.history, Function.comp_update, Authorized.Entry.observe]
  · cases s.authority k <;> simp [Authorized.Entry.observe, won]

/-- Checking first yields the abstract reply and projected successor. -/
public theorem postgres_resolve_refines (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker) (a : Assignment) (d : Outcome) :
    (project s).postgresResolve k who a d = (s.resolve k who a d).map id project :=
  (resolve_orders_agree _ _ _ _ _).2.trans (resolve_project steps k who a d)

/-- Updating first yields the abstract reply and projected successor. -/
public theorem sqlite_resolve_refines (steps : Relation.ReflTransGen State.Step .empty s) (k : Key) (who : Worker) (a : Assignment) (d : Outcome) :
    (project s).sqliteResolve k who a d = (s.resolve k who a d).map id project :=
  (resolve_orders_agree _ _ _ _ _).1.trans (postgres_resolve_refines steps k who a d)

variable {k : Key} {op : Op} {req : Request Worker Work} {a : Assignment}

/-- A new successful receipt records the previous assignment count. -/
private theorem first_grant {t : State Op Worker Work} (edge : State.Step s t)
    (issued : t.records (k, op) = some ⟨req, .granted a⟩)
    (absent : s.records (k, op) ≠ some ⟨req, .granted a⟩) :
    a = assignmentCount s.authority k ∧ t.latest k = some op := by
  cases edge with
  | reserve => exact (absent issued).elim
  | resolve => unfold State.resolve at issued; grind
  | grant target fresh _ =>
    unfold State.grant at issued ⊢; split at issued <;> try exact (absent issued).elim
    by_cases same : (k, op) = (target, fresh)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      cases current : s.authority k <;> simp [State.remember, Authorized.State.assign, current, updateKey] at issued
      split at issued <;> rename_i eq <;> simp at issued
      simp [State.remember, Authorized.State.assign, current, eq, assignmentCount, Authorized.Entry.assignment, ← issued.2]
    · exact (absent (by simpa [State.remember, updateKey, same] using issued)).elim

/-- Each stamp is below the assignment count and identifies a single operation
and request, including after replacement. Old and new stamps cannot collide. -/
private theorem grant_history (steps : Relation.ReflTransGen State.Step .empty s)
    (issued : s.records (k, op) = some ⟨req, .granted a⟩) :
    a < assignmentCount s.authority k ∧ ∀ other alt,
      s.records (k, other) = some ⟨alt, .granted a⟩ → other = op ∧ alt = req := by
  induction steps generalizing op req with
  | refl => simp [State.empty] at issued
  | @tail prev now history edge ih =>
    by_cases old : a < assignmentCount prev.authority k
    · have prior {id request} (row : now.records (k, id) = some ⟨request, .granted a⟩) :
          prev.records (k, id) = some ⟨request, .granted a⟩ := by
        by_contra fresh; exact old.ne (first_grant edge row fresh).1
      exact ⟨old.trans_le (assignmentCount_le_of_steps (State.authority_steps (.single edge)) k),
        fun _ _ also => (ih (prior issued)).2 _ _ (prior also)⟩
    · have latest {id request} (row : now.records (k, id) = some ⟨request, .granted a⟩) : now.latest k = some id :=
        (first_grant edge row (fun prior => old (ih prior).1)).2
      refine ⟨?_, fun other alt also => ?_⟩
      · simp [assignmentCount, (State.assigned_iff (history.tail edge) k a).mpr ⟨op, req, latest issued, issued⟩]
      · cases Option.some.inj ((latest also).symm.trans (latest issued)); simp [issued] at also; exact ⟨rfl, also.symm⟩

/-- A first commit identifies the exact grant among all the generation's
receipts. Through any legal suffix the winner and decision remain fixed,
and exact grant replay does not restore dispatch eligibility. -/
private theorem committed_grant (steps : Relation.ReflTransGen State.Step .empty s)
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
  have committed : (s.resolve k who a d).1 = .committed := by rwa [resolve_project steps] at accepted
  obtain ⟨id, request, latest, record, worker⟩ := State.positive_grant (.inl committed)
  have pending : s.authority k = .pending (some a) := by
    apply (Authorized.State.resolve_commits_iff _ _ _ d).mp
    cases h : s.authority k <;> simp [State.resolve, State.currentRecord, h, latest, record, worker] at committed <;> exact committed
  have fixed := Authorized.State.terminal_survives_steps (State.authority_steps later) (State.positive_terminal (.inl committed))
  have suffix := Relation.ReflTransGen.head (State.Step.resolve s k who a d) later
  have current := (State.same_latest suffix (k := k) (by simp [assignmentCount, pending, fixed, Authorized.Entry.assignment])).trans latest
  have reached := steps.trans suffix; have saved := State.records_survive_steps suffix record
  exact ⟨_, _, worker, by simp [State.pendingDispatch, State.currentRecord, pending, latest, record, worker],
    fixed, current, fun _ _ => ⟨(grant_history reached saved).2 _ _, by rintro ⟨rfl, rfl⟩; exact saved⟩,
    t.replay _ _ _ _ saved, by simp [State.pendingDispatch, fixed],
    by simp [Projection.resolve, Projection.winner, project, current, saved, worker, fixed, Authorized.State.history, Authorized.Entry.observe]⟩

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
public theorem guarded_write_iff (r next : Projection Op Worker Work) (key : Key) (who : Worker) (stamp : Assignment) (outcome : Outcome) :
    r.GuardedWrite next key who stamp outcome ↔
      r.postgresResolve key who stamp outcome = (.committed, next) ∧ r.sqliteResolve key who stamp outcome = (.committed, next) := by
  rw [← (resolve_orders_agree _ _ _ _ _).1, and_self]; constructor
  · rintro ⟨pending, ⟨id, request, winner, saved, bound, retained⟩, decision, statuses, winners, grants⟩
    have won : r.winner key = some (who, .granted stamp) := by simp [Projection.winner, winner, saved, bound]
    have unchanged : next.winning = r.winning := funext fun i => by by_cases h : i = key <;> simp [h, winners, winner, retained]
    have written : next.status = Function.update r.status key (.terminal outcome) := funext fun i => by by_cases h : i = key <;> simp [h, decision, statuses]
    simp [Projection.sqliteResolve, pending, won, Projection.commit, ← written, ← unchanged, ← grants]
  · unfold Projection.sqliteResolve; split
    · rintro ⟨⟩; rename_i eligible
      obtain ⟨id, req, w, saved, bound⟩ := winner_granted eligible.2
      exact ⟨eligible.1, ⟨id, req, w, saved, bound, w⟩, Function.update_self ..,
        fun _ ne => Function.update_of_ne ne _ _, fun _ _ => rfl, rfl⟩
    · split_ifs <;> simp

/-- The guard on a later terminal comparison still checks identity and
assignment before comparing the proposed decision. -/
@[expose] public def retryResult (who : Worker) (stamp : Assignment) (outcome : Outcome)
    (caller : Worker) (proposed : Assignment) (decision : Outcome) : Authorized.ResolveResult :=
  if caller = who ∧ proposed = stamp then if decision = outcome then .alreadyCommitted else .conflict else .stale

/-- Every legal extension of the first write gives the same complete
projection on retry. Neither a changed assignment nor a changed claimant
can use the terminal decision as proof of authority. -/
public theorem retry_after_write (steps : Relation.ReflTransGen State.Step .empty s)
    {after : Projection Op Worker Work} {who : Worker} {d : Outcome} (write : (project s).GuardedWrite after k who a d)
    {t : State Op Worker Work} (later : Relation.ReflTransGen State.Step (s.resolve k who a d).2 t)
    (caller : Worker) (stamp : Assignment) (decision : Outcome) :
    let result := retryResult who a d caller stamp decision
    after = project (s.resolve k who a d).2 ∧ (project t).status k = .terminal d ∧ (project t).winner k = some (who, .granted a) ∧
    (project t).postgresResolve k caller stamp decision = (result, project t) ∧
    (project t).sqliteResolve k caller stamp decision = (result, project t) := by
  have initial := ((guarded_write_iff ..).mp write).1; rw [postgres_resolve_refines steps] at initial
  obtain ⟨id, req, bound, _, terminal, winning, unique, _⟩ := committed_grant steps (by rw [resolve_project steps, initial]) later
  have won : (project t).winner k = some (who, .granted a) := by simp [Projection.winner, winning, (unique id req).mpr ⟨rfl, rfl⟩, bound]
  have status : (project t).status k = .terminal d := by simp [project, terminal, Authorized.State.history, Authorized.Entry.observe]
  refine ⟨(congrArg Prod.snd initial).symm, status, won, ?_⟩
  obtain ⟨orders, comparison⟩ := resolve_orders_agree (project t) k caller stamp decision
  rw [orders, and_self, comparison]; simp [Projection.resolve, status, won, retryResult, eq_comm]; split <;> rfl

/-- Reservation only changes a missing or explicit unknown generation. -/
public def Projection.reserve (r : Projection Op Worker Work) (key : Key) : Projection Op Worker Work :=
  { r with status := History.reserve r.status key }

omit [DecidableEq Worker] [DecidableEq Op] [DecidableEq Work] in
public theorem reserve_project (s : State Op Worker Work) (k : Key) : (project s).reserve k = project (s.reserve k) :=
  congrArg (Projection.mk · s.latest s.records) (s.authority.history_reserve k).symm

/-- Read the operation record before comparing the current winner.
A first rejection inserts a receipt without advancing the winner. -/
public def Projection.grant (r : Projection Op Worker Work) (k : Key) (op : Op)
    (req : Request Worker Work) : Result × Projection Op Worker Work :=
  match r.grants (k, op) with
  | some old => (Record.classify old req, r)
  | none =>
    let assigned := if r.status k = .pending ∧ req.expected = r.assignment k then
        some (req.expected.elim 0 Nat.succ) else none
    let receipt := assigned.elim Receipt.rejected Receipt.granted
    (.recorded receipt, { r with
      winning := if assigned.isSome then Function.update r.winning k (some op) else r.winning
      grants := updateKey r.grants (k, op) (some ⟨req, receipt⟩) })

/-- An accepted comparison changes the assignment but keeps pending status.
Only a fresh operation writes the receipt row. -/
public theorem grant_project (steps : Relation.ReflTransGen State.Step .empty s) (k : Key)
    (op : Op) (req : Request Worker Work) :
    (project s).grant k op req = (s.grant k op req).map id project := by
  unfold Projection.grant State.grant; rw [assignment_project steps k]; simp only [project]
  cases h : s.records (k, op) with
  | some _ => rfl
  | none =>
    have next : Function.update s.latest k (some op) = fun i => if i = k then some op else s.latest i :=
      funext (Function.update_apply _ _ _)
    simp only [State.remember, Prod.map, id_eq, project, Authorized.State.history_assign, next]
    cases entry : s.authority k <;> simp [Authorized.State.history, entry, Authorized.Entry.observe, Authorized.Entry.assignment, Authorized.State.assign]
    split <;> rename_i eq <;> simp [eq]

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
  have assigned := assignment_project steps k
  cases entry : s.authority k with
  | unknown | terminal => simp [Projection.dispatch, State.pendingDispatch, project, entry, Authorized.State.history, Authorized.Entry.observe]
  | pending current =>
    simp only [entry, Authorized.Entry.assignment] at assigned
    simp only [Projection.dispatch, State.pendingDispatch, project, entry, Authorized.State.history,
      Function.comp_apply, Authorized.Entry.observe, ← assigned, Projection.assignment, Projection.winner, State.currentRecord]
    cases s.latest k with
    | none => rfl
    | some op => rcases h : s.records (k, op) with _ | ⟨req, _ | a⟩ <;> simp [h]

end Hydra.Completion.GrantRecovery
