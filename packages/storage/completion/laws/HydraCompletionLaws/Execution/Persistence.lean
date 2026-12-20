module

public import HydraAuthorityLaws.Execution.InvocationHistory
public import HydraCompletionLaws.RecoverableRows
import HydraAuthorityLaws.Execution.AuthorizedCompletion
import all HydraCompletionLaws.RecoverableRows
import all HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import all HydraCompletionApi.GrantRecovery
import all HydraAuthority.AuthorityPromotion
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.InvocationHistory

/-!
# Persistence of caller observations

Fix the scope of operations that must be atomic together, their sequential
meaning, and the failure sequences a service covers. Compare all possible
finite observations in that scope, including authoritative reads. A reply
means a definitive answer. Loss of the answer leaves the occurrence open.

Failure positions use the same coordinates as starts and replies. They
select the promised histories. They do not by themselves fence a pending
call, revoke a writer or imply progress.
-/

namespace Hydra.Persistence

open ConcurrentGrants Completion

/-- Calls and failure transitions observed in one finite run. The provider
supplies the possible traces independently of the promised failure coverage. -/
public structure Trace (Command : Type*) (Answer : Type) (Fault : Type*) where
  /-- Include every invocation in scope, even when its reply was lost. -/
  calls : List (Invocation Command Answer)
  /-- Positioned failures and recoveries in occurrence order. -/
  faults : List (Nat × Fault)

variable {Command Model Fault : Type*} {Answer : Type}

/-- Each covered run admits one interpretation of all its calls across
failures. The sequential step fixes the atomic effect and exact answer.
The existential list records logical calls only. No storage format or
common order between distinct runs is required. -/
@[expose] public def Linearizable (action : Model → Command → Answer × Model) (initial : Model)
    (covered : Set (List (Nat × Fault))) (runs : Set (Trace Command Answer Fault)) : Prop :=
  ∀ run ∈ runs, run.faults ∈ covered →
    ∃ log, InvocationHistory.Explains action initial run.calls log

/-- The operations of the basic completion store in one authority scope. -/
public inductive Call where
  /-- Ensure a pending generation exists unless already resolved. -/
  | reserve (key : Key)
  /-- Propose an outcome for a reserved generation. -/
  | resolve (key : Key) (outcome : Outcome)
  /-- Request an authoritative observation. -/
  | read (key : Key)

/-- Definitive outcomes of those operations. -/
public inductive Reply where
  /-- The reservation operation returned normally. -/
  | reserved
  /-- The service classified the resolution attempt. -/
  | resolved (result : ResolveResult)
  /-- The read returned this answer. -/
  | observed (value : Observation)

/-- Authoritative reads participate in the same order as mutations. -/
@[expose] public def step (state : History) : Call → Reply × History
  | .reserve key => (.reserved, state.reserve key)
  | .resolve key outcome => (state.resolve key outcome).map Reply.resolved id
  | .read key => (.observed (state.read key), state)

/-- A terminal read is an exposure in its own right. It needs no reply
from the resolver. Both a fresh commit and its confirmation expose it too. -/
public inductive Exposes : Call → Reply → Key → Outcome → Prop where
  /-- Any read can be the first exposure. -/
  | read (k d) : Exposes (.read k) (.observed (.terminal d)) k d
  /-- The proposing caller received the commit receipt. -/
  | commit (k d) : Exposes (.resolve k d) (.resolved .committed) k d
  /-- An agreeing replay confirmed the same decision. -/
  | replay (k d) : Exposes (.resolve k d) (.resolved .alreadyCommitted) k d

/-- Every answered authoritative read invoked strictly after exposure must
report the same decision for the same request and generation. Overlapping
reads may return in the opposite order from their observations. -/
@[expose] public def Retains (calls : List (Invocation Call Reply)) : Prop :=
  ∀ i ∈ calls, ∀ time answer, i.reply = some (time, answer) →
    ∀ k d, Exposes i.call answer k d →
      ∀ start finish result, time < start →
        ⟨start, .read k, some (finish, result)⟩ ∈ calls → result = .observed (.terminal d)

/-- The terminal visibility promise alone, without requiring linearization. -/
@[expose] public def Durable (covered : Set (List (Nat × Fault))) (runs : Set (Trace Call Reply Fault)) : Prop :=
  ∀ run ∈ runs, run.faults ∈ covered → Retains run.calls

private theorem preserves (s : History) (c : Call) :
    s.decisions ⊆ (step s c).2.decisions := by
  cases c with
  | reserve k => exact s.decisions_subset_reserve k
  | resolve k d => exact s.decisions_subset_resolve k d
  | read => exact Set.Subset.rfl

private theorem established (s : History) {c : Call} {r : Reply} {k d}
    (exposure : Exposes c r k d) (ok : (step s c).1 = r) :
    (k, d) ∈ (step s c).2.decisions := by
  change (step s c).2.read k = .terminal d
  cases exposure with
  | read => exact Reply.observed.inj ok
  | commit | replay =>
    change (s.resolve k d).2.read k = _
    rw [History.read_resolve]
    cases h : s.read k <;> simp [h, step, History.resolve] at ok ⊢
    first | exact ok.symm | split at ok <;> contradiction

variable {s : History} {order calls : List (Invocation Call Reply)}

private theorem read_after {k d start finish result}
    (ok : Agrees step s order) (recorded : (k, d) ∈ s.decisions)
    (read : ⟨start, .read k, some (finish, result)⟩ ∈ order) :
    result = .observed (.terminal d) := by
  induction order generalizing s with
  | nil => contradiction
  | cons i rest ih =>
    obtain ⟨first, tail⟩ := ok
    rcases List.mem_cons.mp read with rfl | later
    · exact (first (finish, result) rfl).symm.trans (congrArg Reply.observed recorded)
    · exact ih tail (preserves _ _ recorded) later

private theorem ordered_reads (ok : Agrees step s order)
    (precedence : order.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1)
    (valid : ∀ i ∈ order, ∀ r ∈ i.reply, i.start ≤ r.1) : Retains order := by
  induction order generalizing s with
  | nil => intro i h; contradiction
  | cons i rest ih =>
    obtain ⟨first, tail⟩ := ok
    obtain ⟨before, later⟩ := List.pairwise_cons.mp precedence
    intro j member time reply answered k d seen start finish result lt read
    rcases List.mem_cons.mp read with rfl | after
    · apply False.elim
      apply Nat.not_le_of_lt lt
      rcases List.mem_cons.mp member with rfl | remains
      · exact valid _ member (time, reply) answered
      · exact before j remains (time, reply) answered
    · rcases List.mem_cons.mp member with rfl | remains
      · exact read_after tail (established s seen (first (time, reply) answered)) after
      · exact ih tail later (fun x hx => valid x (List.mem_cons_of_mem _ hx))
          j remains time reply answered k d seen start finish result lt after

/-- One legal order suffices, including when the only evidence of a
successful resolution is a read by a different caller. -/
public theorem retains_of_explains {log : List Call}
    (explained : InvocationHistory.Explains step s calls log) : Retains calls := by
  obtain ⟨serial, schedule, agrees, _⟩ := explained
  obtain ⟨subset, _, kept⟩ := schedule.occurrences
  have ok := ordered_reads agrees schedule.2.2.2 (fun i hi => schedule.2.1 i (subset hi))
  intro i member t reply answered k d seen start finish result lt read
  exact ok i (kept i member (by simp [answered])) t reply answered k d seen start finish result lt
    (kept _ read rfl)

/-- A provider that linearizes the full completion interface across its
covered failures preserves exposed decisions throughout that coverage. -/
public theorem Linearizable.durable {covered : Set (List (Nat × Fault))}
    {runs : Set (Trace Call Reply Fault)}
    (h : Linearizable step s covered runs) : Durable covered runs := by
  intro run possible applies
  obtain ⟨_, explained⟩ := h run possible applies
  exact retains_of_explains explained

/-- Preserving only acknowledged mutations can lose a decision already
observed by another caller. The writer serves the result of an unanswered
resolution. Without protecting that read, promotion can drop the resolution
and serve pending again. The two reads then rule out every common order. -/
public theorem unprotected_read :
    let key : Key := ⟨1, 0⟩
    let reserve : Invocation Call Reply := ⟨0, .reserve key, some (1, .reserved)⟩
    let lost : Invocation Call Reply := ⟨2, .resolve key .succeeded, none⟩
    let seen : Invocation Call Reply := ⟨3, .read key, some (4, .observed (.terminal .succeeded))⟩
    let stale : Invocation Call Reply := ⟨6, .read key, some (7, .observed .pending)⟩
    let short := [reserve.call]
    let full := short ++ [lost.call]
    let old : AuthorityPromotion.State Call := ⟨⟨1, full⟩, short, List.prefix_append _ _⟩
    let new : AuthorityPromotion.State Call := ⟨⟨2, short⟩, short, List.prefix_rfl⟩
    let replay := fun (log : List Call) => log.foldl (fun s c => (step s c).2) History.empty
    let calls := [reserve, lost, seen, stale]
    InvocationHistory.Explains step History.empty [reserve, lost, seen] (full ++ [seen.call]) ∧
      old.CanServe 1 full ∧ (replay full).read key = .terminal .succeeded ∧
      AuthorityPromotion.State.Step old new ∧
      new.CanServe 2 short ∧ (replay short).read key = .pending ∧
      ¬ Retains calls ∧ ¬ ∃ log, InvocationHistory.Explains step History.empty calls log := by
  intro key reserve lost seen stale short full old new replay calls
  have failed : ¬ Retains calls := by
    intro holds
    have bad := holds seen (by simp [calls]) 4 _ rfl key .succeeded (.read key .succeeded)
      6 7 (.observed .pending) (by decide) (by simp [calls, stale])
    cases bad
  refine ⟨?_, ⟨rfl, old.covers, List.prefix_rfl⟩, rfl, ?_,
    ⟨rfl, new.covers, List.prefix_rfl⟩, rfl, failed,
    fun ⟨_, h⟩ => failed (retains_of_explains h)⟩
  · refine ⟨[reserve, lost, seen], ⟨?_, ?_, ⟨fun _ => true, by simp⟩, ?_⟩, ?_, rfl⟩
    · simp [reserve, lost, seen]
    · simp [reserve, lost, seen]
    · simp [reserve, lost, seen]
    · simp [Agrees, reserve, lost, seen]
      exact ⟨rfl, rfl⟩
  · exact .promote old ⟨2, short⟩ ⟨Nat.lt_succ_self 1, List.prefix_rfl⟩

end Hydra.Persistence

namespace Hydra.Persistence.Sql

open ConcurrentGrants Completion GrantRecovery

/-- Keep each invocation once, including a lost reply exactly when its
transaction took effect. The point is a snapshot or commit in that call.
`point` and `committed` are indexed by distinct invocation starts. -/
public structure Cuts {C R : Type} (calls order : List (Invocation C R)) where
  point : Nat → Nat
  committed : Nat → Bool
  unique : (calls.map Invocation.start).Nodup
  included : order.Perm (calls.filter fun i => i.reply.isSome || committed i.start)
  invoked : ∀ i ∈ order, i.start ≤ point i.start
  observed : ∀ i ∈ order, ∀ r ∈ i.reply, point i.start ≤ r.1
  sorted : order.Pairwise fun i j => point i.start ≤ point j.start

public theorem Cuts.schedule {C R : Type} {calls order : List (Invocation C R)}
    (cuts : Cuts calls order) : Schedule calls order := by
  refine ⟨cuts.unique, ?_, ⟨cuts.committed, cuts.included⟩, ?_⟩
  · intro i hi r hr
    have kept := cuts.included.mem_iff.mpr
      (List.mem_filter.mpr ⟨hi, by simp [show i.reply = some r from hr]⟩)
    exact (cuts.invoked i kept).trans (cuts.observed i kept r hr)
  · exact cuts.sorted.imp_of_mem fun hi hj le r hr =>
      (cuts.invoked _ hi).trans (le.trans (cuts.observed _ hj r hr))

public inductive Engine where
  | sqlite
  | postgres

/-- A basic table stores one state per present generation. Absent rows
decode as unknown. Compare the update-first and locked-read orders. -/
public def basic (engine : Engine) (rows : History) : Call → Reply × History
  | .reserve k => (.reserved, if rows k = .unknown then Function.update rows k .pending else rows)
  | .read k => (.observed (rows k), rows)
  | .resolve k d =>
    let written := (Reply.resolved .committed, Function.update rows k (.terminal d))
    match engine with
    | .sqlite =>
      if rows k = .pending then written
      else if rows k = .unknown then (.resolved .unknown, rows)
      else if rows k = .terminal d then (.resolved .alreadyCommitted, rows)
      else (.resolved .conflict, rows)
    | .postgres =>
      if rows k = .unknown then (.resolved .unknown, rows)
      else if rows k = .terminal d then (.resolved .alreadyCommitted, rows)
      else if rows k ≠ .pending then (.resolved .conflict, rows)
      else written

public theorem basic_step (engine : Engine) : basic engine = step := by
  funext rows call
  cases call with
  | read => rfl
  | reserve k =>
    cases h : rows k <;> simp [basic, step, History.reserve, History.read, h]
  | resolve k d =>
    cases engine <;> cases h : rows k <;>
      simp [basic, step, History.resolve, History.read, h, Prod.map, eq_comm] <;> grind

/-- Each definitive answer is the decoded result at that transaction's
snapshot. `after` supplies the next snapshot, even if this answer was lost.
A rollback never enters this sequence. -/
public inductive Batches {C R Rows : Type} (execute : Rows → C → R × Rows) :
    Rows → List (Invocation C R) → Rows → Prop where
  /-- An empty suffix leaves the observed rows unchanged. -/
  | empty (rows) : Batches execute rows [] rows
  /-- Interpret exactly one invocation at this snapshot and continue from its result. -/
  | next {before after final i rest answer}
      (applied : execute before i.call = (answer, after))
      (returned : ∀ r ∈ i.reply, answer = r.2)
      (tail : Batches execute after rest final) :
      Batches execute before (i :: rest) final

private theorem batches_agree {C R Rows : Type} {execute : Rows → C → R × Rows}
    {initial final : Rows} {order : List (Invocation C R)}
    (batches : Batches execute initial order final) :
    Agrees execute initial order ∧
      final = order.foldl (fun rows i => (execute rows i.call).2) initial := by
  induction batches with
  | empty => exact ⟨trivial, rfl⟩
  | next applied returned _ ih =>
    simp only [Agrees, List.foldl_cons, applied]
    exact ⟨⟨returned, ih.1⟩, ih.2⟩

/-- The basic decoded effects explain the same calls, even after failures.
A terminal read alone suffices to bind later authoritative reads. -/
public theorem basic_history {calls order : List (Invocation Call Reply)}
    (engine : Engine) (cuts : Cuts calls order) {final : History}
    (rows : Batches (basic engine) History.empty order final) :
    InvocationHistory.Explains step History.empty calls (order.map Invocation.call) ∧ Retains calls ∧
    final = order.foldl (fun rows i => (step rows i.call).2) History.empty := by
  rw [basic_step] at rows
  obtain ⟨agrees, eq⟩ := batches_agree rows
  have evidence : InvocationHistory.Explains step History.empty calls (order.map Invocation.call) :=
    ⟨order, cuts.schedule, agrees, rfl⟩
  exact ⟨evidence, retains_of_explains evidence, eq⟩

/-- Reads and dispatch queries participate in the same order as writes,
without adding entries to the recoverable command journal. -/
public inductive Operation where
  | write (command : Journal.Command UInt64 UInt64 String)
  | dispatch (key : Key)
  | read (key : Key)

public inductive Answer where
  | written (receipt : Journal.Reply)
  | dispatch (value : Option (Dispatch UInt64 UInt64 String))
  | read (value : Observation)

public abbrev Ledger := State UInt64 UInt64 String
public abbrev Rows := Projection UInt64 UInt64 String

public def perform (s : Ledger) : Operation → Answer × Ledger
  | .write c => (c.run s).map Answer.written id
  | .dispatch k => (.dispatch (s.pendingDispatch k), s)
  | .read k => (.read (s.authority k).observe, s)

public def execute (engine : Engine) (rows : Rows) : Operation → Answer × Rows
  | .write (.reserve k) => (.written .reserved, rows.reserve k)
  | .write (.grant k op req) => (rows.grant k op req).map (.written ∘ Journal.Reply.grant) id
  | .write (.resolve k who a d) =>
    let resolve := match engine with
      | .sqlite => rows.sqliteResolve
      | .postgres => rows.postgresResolve
    (resolve k who a d).map (.written ∘ Journal.Reply.resolve) id
  | .dispatch k => (.dispatch (rows.dispatch k), rows)
  | .read k => (.read (rows.status k), rows)

public def Operation.command : Operation → Option (Journal.Command UInt64 UInt64 String)
  | .write c => some c
  | .dispatch _ | .read _ => none

/-- The generation lock or single SQLite writer protects one comparison
and the entire successor, including refusals and historical operations. -/
public theorem execute_project (engine : Engine) {s : Ledger}
    (ok : Relation.ReflTransGen State.Step .empty s) (call : Operation) :
    execute engine (project s) call = (perform s call).map id project ∧
    Relation.ReflTransGen State.Step .empty (perform s call).2 := by
  cases call with
  | read => exact ⟨rfl, ok⟩
  | dispatch key =>
    simp only [execute, dispatch_project ok]
    exact ⟨rfl, ok⟩
  | write c =>
    refine ⟨?_, ok.tail (c.step s)⟩
    cases c with
    | reserve k => simp only [execute, reserve_project]; rfl
    | grant k op req => simp only [execute, grant_project ok]; rfl
    | resolve k who a d =>
      cases engine with
      | sqlite => simp only [execute, sqlite_resolve_refines ok]; rfl
      | postgres => simp only [execute, postgres_resolve_refines ok]; rfl

private theorem replay {engine : Engine} {s : Ledger} {final : Rows}
    {order : List (Invocation Operation Answer)} (ok : Relation.ReflTransGen State.Step .empty s)
    (rows : Batches (execute engine) (project s) order final) :
    Agrees perform s order ∧
    final = project (Journal.replayFrom s ((order.map Invocation.call).filterMap Operation.command)) := by
  induction order generalizing s with
  | nil => cases rows; exact ⟨trivial, rfl⟩
  | cons i tail ih =>
    cases rows with
    | next applied returned rest =>
      obtain ⟨eq, reached⟩ := execute_project engine ok i.call
      rw [eq] at applied
      simp only [Prod.map, id_eq, Prod.mk.injEq] at applied
      obtain ⟨rfl, rfl⟩ := applied
      obtain ⟨answers, result⟩ := ih reached rest
      refine ⟨⟨returned, answers⟩, ?_⟩
      rw [List.map_cons]
      cases h : i.call <;> rw [h] at result <;> exact result

/-- At every cut the observed rows equal replay from empty, including
all persisted grant receipts. Lost replies need no invented invocation. -/
public theorem recoverable_history {calls order : List (Invocation Operation Answer)}
    {final : Rows} (engine : Engine) (cuts : Cuts calls order)
    (rows : Batches (execute engine) (project .empty) order final) :
    InvocationHistory.Explains perform .empty calls (order.map Invocation.call) ∧
    final = project (Journal.recover ((order.map Invocation.call).filterMap Operation.command)) := by
  obtain ⟨answers, result⟩ := replay .refl rows
  exact ⟨⟨order, cuts.schedule, answers, rfl⟩, result⟩

/-- A recovered terminal observation and each original grant record
survive every retained journal extension. Rechecking a receipt does not
make the terminal generation dispatchable again. -/
public theorem recovered_reads {calls order : List (Invocation Operation Answer)}
    {final : Rows} (engine : Engine) (cuts : Cuts calls order)
    (rows : Batches (execute engine) (project .empty) order final)
    (suffix : Journal UInt64 UInt64 String) (k : Key) :
    let journal : Journal UInt64 UInt64 String := (order.map Invocation.call).filterMap Operation.command
    let later := project (Journal.recover (journal ++ suffix))
    (∀ d, final.status k = .terminal d → later.status k = .terminal d ∧ later.dispatch k = none) ∧
    (∀ op record, final.grants (k, op) = some record → later.grants (k, op) = some record) := by
  rw [(recoverable_history engine cuts rows).2]
  intro journal later
  have steps := Journal.steps_of_append journal suffix
  constructor
  · intro d observed
    change (journal.recover.authority k).observe = .terminal d at observed
    cases e : journal.recover.authority k with
    | unknown | pending => simp [e, Authorized.Entry.observe] at observed
    | terminal a outcome =>
      have fixed := terminal_kept (State.authority_steps steps) e
      simp [e, Authorized.Entry.observe] at observed
      simp [later, Projection.dispatch, project, fixed, Authorized.Entry.observe, observed]
  · intro op record stored
    exact State.records_survive_steps steps stored

end Hydra.Persistence.Sql
