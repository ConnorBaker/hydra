module

public import HydraAuthorityLaws.Execution.InvocationHistory
public import HydraCompletionLaws.RecoverableRows
public import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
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

private theorem preserves (s : History) (c : Call) : s.decisions ⊆ (step s c).2.decisions := by
  cases c <;> first | exact s.decisions_subset_reserve _ | exact s.decisions_subset_resolve _ _ | exact Set.Subset.rfl

private theorem established (s : History) {c : Call} {r : Reply} {k d}
    (exposure : Exposes c r k d) (ok : (step s c).1 = r) : (k, d) ∈ (step s c).2.decisions := by
  change (step s c).2.read k = .terminal d; cases exposure with
  | read => exact Reply.observed.inj ok
  | commit | replay =>
    change (s.resolve k d).2.read k = _; rw [History.read_resolve]
    cases h : s.read k <;> simp [h, step, History.resolve] at ok ⊢; first | exact ok.symm | split at ok <;> contradiction

variable {s : History} {order calls : List (Invocation Call Reply)}

private theorem read_after {k d start finish result} (ok : Agrees step s order) (recorded : (k, d) ∈ s.decisions)
    (read : ⟨start, .read k, some (finish, result)⟩ ∈ order) : result = .observed (.terminal d) := by
  induction order generalizing s with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp read with rfl | later
    · exact (ok.1 (finish, result) rfl).symm.trans (congrArg Reply.observed recorded)
    · exact ih ok.2 (preserves _ _ recorded) later

private theorem ordered_reads (ok : Agrees step s order) (precedence : order.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1)
    (valid : ∀ i ∈ order, ∀ r ∈ i.reply, i.start ≤ r.1) : Retains order := by
  induction order generalizing s with
  | nil => intro _ h; contradiction
  | cons _ _ ih =>
    obtain ⟨before, later⟩ := List.pairwise_cons.mp precedence
    intro j member time reply answered k d seen start finish result lt read
    rcases List.mem_cons.mp read with rfl | after <;> rcases List.mem_cons.mp member with rfl | remains
    · exact absurd (valid _ member _ answered) (Nat.not_le_of_lt lt)
    · exact absurd (before j remains _ answered) (Nat.not_le_of_lt lt)
    · exact read_after ok.2 (established s seen (ok.1 _ answered)) after
    · exact ih ok.2 later (fun x hx => valid x (List.mem_cons_of_mem _ hx)) j remains time reply answered k d seen start finish result lt after

/-- One legal order suffices, including when the only evidence of a
successful resolution is a read by a different caller. -/
public theorem retains_of_explains {log : List Call} (explained : InvocationHistory.Explains step s calls log) : Retains calls :=
  let ⟨_, schedule, agrees, _⟩ := explained; let ⟨subset, _, kept⟩ := schedule.occurrences
  fun i m t r a k d seen st fn res lt rd => ordered_reads agrees schedule.2.2.2
    (fun j hj => schedule.2.1 j (subset hj)) i (kept i m (by simp [a])) t r a k d seen st fn res lt (kept _ rd rfl)

/-- A provider that linearizes the full completion interface across its
covered failures preserves exposed decisions throughout that coverage. -/
public theorem Linearizable.durable {covered : Set (List (Nat × Fault))} {runs : Set (Trace Call Reply Fault)}
    (h : Linearizable step s covered runs) : Durable covered runs :=
  fun run possible applies => let ⟨_, explained⟩ := h run possible applies; retains_of_explains explained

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
  have failed : ¬ Retains calls := fun holds => nomatch holds seen (by simp [calls]) 4 _ rfl key .succeeded
    (.read key .succeeded) 6 7 (.observed .pending) (by decide) (by simp [calls, stale])
  refine ⟨⟨[reserve, lost, seen], ⟨?_, ?_, ⟨fun _ => true, by simp⟩, ?_⟩, ?_, rfl⟩,
    ⟨rfl, old.covers, List.prefix_rfl⟩, rfl, .promote old ⟨2, short⟩ ⟨Nat.lt_succ_self 1, List.prefix_rfl⟩,
    ⟨rfl, new.covers, List.prefix_rfl⟩, rfl, failed, fun ⟨_, h⟩ => failed (retains_of_explains h)⟩ <;> simp [reserve, lost, seen, Agrees]
  exact ⟨rfl, rfl⟩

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

public theorem Cuts.schedule {C R : Type} {calls order : List (Invocation C R)} (cuts : Cuts calls order) : Schedule calls order :=
  ⟨cuts.unique, fun i hi r hr => let kept := cuts.included.mem_iff.mpr (List.mem_filter.mpr ⟨hi, by simp [show i.reply = some r from hr]⟩)
    (cuts.invoked i kept).trans (cuts.observed i kept r hr), ⟨cuts.committed, cuts.included⟩,
    cuts.sorted.imp_of_mem fun hi hj le r hr => (cuts.invoked _ hi).trans (le.trans (cuts.observed _ hj r hr))⟩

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
    | .sqlite => if rows k = .pending then written else if rows k = .unknown then (.resolved .unknown, rows)
      else if rows k = .terminal d then (.resolved .alreadyCommitted, rows) else (.resolved .conflict, rows)
    | .postgres => if rows k = .unknown then (.resolved .unknown, rows) else if rows k = .terminal d then (.resolved .alreadyCommitted, rows)
      else if rows k ≠ .pending then (.resolved .conflict, rows) else written

public theorem basic_step (engine : Engine) : basic engine = step := by
  funext rows call; cases call with
  | read => rfl
  | reserve k => cases h : rows k <;> simp [basic, step, History.reserve, History.read, h]
  | resolve k d => cases engine <;> cases h : rows k <;> simp [basic, step, History.resolve, History.read, h, Prod.map, eq_comm] <;> grind

/-- Each definitive answer is the decoded result at that transaction's
snapshot. `after` supplies the next snapshot, even if this answer was lost.
A rollback never enters this sequence. -/
public inductive Batches {C R Rows : Type} (execute : Rows → C → R × Rows) :
    Rows → List (Invocation C R) → Rows → Prop where
  /-- An empty suffix leaves the observed rows unchanged. -/
  | empty (rows) : Batches execute rows [] rows
  /-- Interpret exactly one invocation at this snapshot and continue from its result. -/
  | next {before after final i rest answer} (applied : execute before i.call = (answer, after))
      (returned : ∀ r ∈ i.reply, answer = r.2) (tail : Batches execute after rest final) :
      Batches execute before (i :: rest) final

private theorem batches_agree {C R Rows : Type} {execute : Rows → C → R × Rows} {initial final : Rows}
    {order : List (Invocation C R)} (batches : Batches execute initial order final) :
    Agrees execute initial order ∧ final = order.foldl (fun rows i => (execute rows i.call).2) initial := by
  induction batches with
  | empty => exact ⟨trivial, rfl⟩
  | next applied _ _ ih => simp only [Agrees, List.foldl_cons, applied]; exact ⟨⟨‹_›, ih.1⟩, ih.2⟩

/-- The basic decoded effects explain the same calls, even after failures.
A terminal read alone suffices to bind later authoritative reads. -/
public theorem basic_history {calls order : List (Invocation Call Reply)} (engine : Engine) (cuts : Cuts calls order)
    {final : History} (rows : Batches (basic engine) History.empty order final) :
    InvocationHistory.Explains step History.empty calls (order.map Invocation.call) ∧ Retains calls ∧
    final = order.foldl (fun rows i => (step rows i.call).2) History.empty := by
  rw [basic_step] at rows; obtain ⟨agrees, eq⟩ := batches_agree rows
  exact ⟨⟨order, cuts.schedule, agrees, rfl⟩, retains_of_explains ⟨order, cuts.schedule, agrees, rfl⟩, eq⟩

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
    let resolve := match engine with | .sqlite => rows.sqliteResolve | .postgres => rows.postgresResolve
    (resolve k who a d).map (.written ∘ Journal.Reply.resolve) id
  | .dispatch k => (.dispatch (rows.dispatch k), rows)
  | .read k => (.read (rows.status k), rows)

public def Operation.command : Operation → Option (Journal.Command UInt64 UInt64 String)
  | .write c => some c
  | .dispatch _ | .read _ => none

/-- The generation lock or single SQLite writer protects one comparison
and the entire successor, including refusals and historical operations. -/
public theorem execute_project (engine : Engine) {s : Ledger} (ok : Relation.ReflTransGen State.Step .empty s) (call : Operation) :
    execute engine (project s) call = (perform s call).map id project ∧ Relation.ReflTransGen State.Step .empty (perform s call).2 := by
  cases call with
  | read => exact ⟨rfl, ok⟩
  | dispatch => exact ⟨by simp only [execute, dispatch_project ok]; rfl, ok⟩
  | write c => refine ⟨?_, ok.tail (c.step s)⟩; cases c with
    | reserve => simp only [execute, reserve_project]; rfl
    | grant => simp only [execute, grant_project ok]; rfl
    | resolve => cases engine <;> simp only [execute, sqlite_resolve_refines ok, postgres_resolve_refines ok] <;> rfl

private theorem replay {engine : Engine} {s : Ledger} {final : Rows} {order : List (Invocation Operation Answer)}
    (ok : Relation.ReflTransGen State.Step .empty s) (rows : Batches (execute engine) (project s) order final) :
    Agrees perform s order ∧ final = project (Journal.replayFrom s ((order.map Invocation.call).filterMap Operation.command)) := by
  induction order generalizing s with
  | nil => cases rows; exact ⟨trivial, rfl⟩
  | cons i _ ih => cases rows with | next applied returned rest =>
    obtain ⟨eq, reached⟩ := execute_project engine ok i.call
    rw [eq, Prod.map, id_eq, Prod.mk.injEq] at applied; obtain ⟨rfl, rfl⟩ := applied
    obtain ⟨answers, result⟩ := ih reached rest; refine ⟨⟨returned, answers⟩, ?_⟩
    rw [List.map_cons]; cases h : i.call <;> rw [h] at result <;> exact result

/-- At every cut the observed rows equal replay from empty, including
all persisted grant receipts. Lost replies need no invented invocation. -/
public theorem recoverable_history {calls order : List (Invocation Operation Answer)} {final : Rows}
    (engine : Engine) (cuts : Cuts calls order) (rows : Batches (execute engine) (project .empty) order final) :
    InvocationHistory.Explains perform .empty calls (order.map Invocation.call) ∧
    final = project (Journal.recover ((order.map Invocation.call).filterMap Operation.command)) :=
  let ⟨answers, result⟩ := replay .refl rows; ⟨⟨order, cuts.schedule, answers, rfl⟩, result⟩

/-- A recovered terminal observation and each original grant record
survive every retained journal extension. Rechecking a receipt does not
make the terminal generation dispatchable again. -/
public theorem recovered_reads {calls order : List (Invocation Operation Answer)} {final : Rows}
    (engine : Engine) (cuts : Cuts calls order) (rows : Batches (execute engine) (project .empty) order final)
    (suffix : Journal UInt64 UInt64 String) (k : Key) :
    let journal : Journal UInt64 UInt64 String := (order.map Invocation.call).filterMap Operation.command
    let later := project (Journal.recover (journal ++ suffix))
    (∀ d, final.status k = .terminal d → later.status k = .terminal d ∧ later.dispatch k = none) ∧
    (∀ op record, final.grants (k, op) = some record → later.grants (k, op) = some record) := by
  rw [(recoverable_history engine cuts rows).2]; intro journal later
  have steps := Journal.steps_of_append journal suffix
  refine ⟨fun d observed => ?_, fun _ _ stored => State.records_survive_steps steps stored⟩
  change (journal.recover.authority k).observe = .terminal d at observed
  cases e : journal.recover.authority k <;> simp [e, Authorized.Entry.observe] at observed
  simp [later, Projection.dispatch, project, Authorized.State.terminal_survives_steps (State.authority_steps steps) e,
    Authorized.Entry.observe, observed]

end Hydra.Persistence.Sql

/-! Recover a terminal observation through one covered authority. Real-time
precedence compares the definitive exposing response with the later start.
Timer-driven reads can make progress without any notification. -/

namespace Hydra.Protocol.CompletionRecovery

open Hydra.ConcurrentGrants Hydra.Completion Hydra.Persistence

local notation "Visit" => Invocation Call Reply

variable {Fault : Type*} {covered : Set (List (Nat × Fault))}
    {runs : Set (Trace Call Reply Fault)} {run : Trace Call Reply Fault}
    {initialState : History} {key : Key} {outcome : Outcome} {time : Nat}

/-- A definite exposure at this generation, including a terminal read
even when the resolver never received an acknowledgement. -/
@[expose] public def Exposed (calls : List Visit) (key : Key) (outcome : Outcome) (time : Nat) : Prop :=
  ∃ i ∈ calls, ∃ answer, i.reply = some (time, answer) ∧ Exposes i.call answer key outcome

private abbrev execute (s : History) (i : Visit) := (step s i.call).2

private theorem position {s : History} {order : List Visit} {target : Visit} (ok : Agrees step s order)
    (precedence : order.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1)
    (valid : ∀ i ∈ order, ∀ r ∈ i.reply, i.start ≤ r.1)
    (known : (key, outcome) ∈ s.decisions ∨ Exposed order key outcome time)
    (later : time < target.start) (member : target ∈ order) :
    ∃ pre post, order = pre ++ target :: post ∧ (pre.foldl execute s).read key = .terminal outcome ∧
      ∀ r ∈ target.reply, (step (pre.foldl execute s) target.call).1 = r.2 := by
  induction order generalizing s with
  | nil => contradiction
  | cons i rest ih =>
    obtain ⟨first, tail⟩ := ok; obtain ⟨before, pairwise⟩ := List.pairwise_cons.mp precedence
    rcases List.mem_cons.mp member with rfl | after
    · refine ⟨[], rest, rfl, known.elim id fun ⟨j, hj, _, answered, _⟩ => absurd (by
        rcases List.mem_cons.mp hj with rfl | r; exact valid _ (by simp) _ answered; exact before j r _ answered)
        (Nat.not_le_of_lt later), first⟩
    · have next : (key, outcome) ∈ (execute s i).decisions ∨ Exposed rest key outcome time := by
        rcases known with recorded | ⟨j, hj, reply, answered, exposed⟩
        · exact .inl (preserves _ _ recorded)
        rcases List.mem_cons.mp hj with rfl | remains
        · exact .inl (established s exposed (first (time, reply) answered))
        · exact .inr ⟨j, remains, reply, answered, exposed⟩
      obtain ⟨pre, post, order, recorded, answer⟩ := ih tail pairwise (fun j hj => valid j (List.mem_cons_of_mem _ hj)) next after
      exact ⟨i :: pre, post, congrArg (i :: ·) order, recorded, answer⟩

private theorem at_call {calls order : List Visit} {target : Visit} (schedule : Schedule calls order)
    (ok : Agrees step initialState order) (seen : Exposed calls key outcome time)
    (later : time < target.start) (member : target ∈ order) :
    ∃ pre post, order = pre ++ target :: post ∧ (pre.foldl execute initialState).read key = .terminal outcome ∧
      ∀ r ∈ target.reply, (step (pre.foldl execute initialState) target.call).1 = r.2 :=
  let ⟨subset, _, kept⟩ := schedule.occurrences; let ⟨i, present, value, replied, exposure⟩ := seen
  position ok schedule.2.2.2 (fun j hj => schedule.2.1 j (subset hj))
    (.inr ⟨i, kept i present (by simp [replied]), value, replied, exposure⟩) later member

/-- In every explaining order, a conflicting retry kept in that order
has no effect, even when its answer was lost. An omitted call contributes
no step. -/
public theorem retained_retry {calls order : List Visit} (schedule : Schedule calls order)
    (ok : Agrees step initialState order) (seen : Exposed calls key outcome time)
    {start : Nat} {reply : Option (Nat × Reply)} {other : Outcome} (different : other ≠ outcome)
    (later : time < start) (kept : ⟨start, .resolve key other, reply⟩ ∈ order) :
    ∃ pre post : List Visit, order = pre ++ ⟨start, .resolve key other, reply⟩ :: post ∧
      let atRetry := pre.foldl (fun s i => (step s i.call).2) initialState
      atRetry.resolve key other = (.conflict, atRetry) :=
  let ⟨pre, post, eq, recorded, _⟩ := at_call schedule ok seen later kept
  ⟨pre, post, eq, History.resolve_conflict _ _ recorded different⟩

private theorem after_exposure (provider : Linearizable step initialState covered runs) (possible : run ∈ runs)
    (applies : run.faults ∈ covered) (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} {command : Call} (later : time < start)
    (member : ⟨start, command, some (finish, answer)⟩ ∈ run.calls) :
    ∃ pre post : List Visit,
      let order := pre ++ ⟨start, command, some (finish, answer)⟩ :: post
      Schedule run.calls order ∧ Agrees step initialState order ∧
      (pre.foldl execute initialState).read key = .terminal outcome ∧
      (step (pre.foldl execute initialState) command).1 = answer :=
  let ⟨_, _, schedule, ok, _⟩ := provider run possible applies
  let ⟨pre, post, eq, recorded, correct⟩ := at_call schedule ok seen later (schedule.occurrences.2.2 _ member rfl)
  ⟨pre, post, eq ▸ schedule, eq ▸ ok, recorded, correct (finish, answer) rfl⟩

/-- An answered lookup strictly after exposure returns that decision.
At its position in one legal serialization, both projected endpoint networks admit
a run returning this same answer, with or without an advisory wake-up. -/
public theorem recovered_read (provider : Linearizable step initialState covered runs)
    (possible : run ∈ runs) (applies : run.faults ∈ covered) (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} (later : time < start)
    (lookup : ⟨start, .read key, some (finish, answer)⟩ ∈ run.calls) :
    answer = .observed (.terminal outcome) ∧ ∃ pre post : List Visit,
      let order := pre ++ ⟨start, .read key, some (finish, answer)⟩ :: post
      let atRead := pre.foldl (fun s i => (step s i.call).2) initialState
      Schedule run.calls order ∧ Agrees step initialState order ∧
      ∀ wake : Bool, ∃ final : Configuration,
        endpointLts.MTr (initial atRead wake key) (readLabels wake key (.terminal outcome)) final ∧
        final.store .caller .answer = .observation (.terminal outcome) ∧ ∀ role, final.net role = .nil :=
  let ⟨pre, post, order, ok, recorded, returned⟩ := after_exposure provider possible applies seen later lookup
  ⟨returned.symm.trans (congrArg Reply.observed recorded), pre, post, order, ok, fun wake =>
    recorded ▸ readTrace (pre.foldl execute initialState) key wake⟩

/-- A different resolution started after exposure gets a conflict if
answered. Its transition at that position preserves the entire history. -/
public theorem recovered_conflict (provider : Linearizable step initialState covered runs)
    (possible : run ∈ runs) (applies : run.faults ∈ covered) (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} {other : Outcome} (different : other ≠ outcome) (later : time < start)
    (retry : ⟨start, .resolve key other, some (finish, answer)⟩ ∈ run.calls) :
    answer = .resolved .conflict ∧ ∃ pre post : List Visit,
      let order := pre ++ ⟨start, .resolve key other, some (finish, answer)⟩ :: post
      let atRetry := pre.foldl (fun s i => (step s i.call).2) initialState
      Schedule run.calls order ∧ Agrees step initialState order ∧
      atRetry.resolve key other = (.conflict, atRetry) :=
  let ⟨pre, post, order, ok, recorded, returned⟩ := after_exposure provider possible applies seen later retry
  let refused := History.resolve_conflict _ _ recorded different
  ⟨returned.symm.trans (by simp [step, refused]), pre, post, order, ok, refused⟩

/-- Observations for one waiter watching one generation. Start positions
identify its reads, even when another caller also polls that generation. -/
public structure Waiter where
  /-- Timer opportunities, independent of the notification channel. -/
  timer : Nat → Prop
  /-- The waiter actually started a read at this position. -/
  issued : Nat → Prop
  /-- A definitive reply delivered to this waiter, indexed by its start. -/
  reply : Nat → Option (Nat × Reply)
  /-- Connectivity sufficient for a new read and its return. -/
  connected : Nat → Prop

namespace Waiter

variable {w : Waiter} {hints : Nat → Nat}

/-- A delivered terminal answer for a read *started* after the cut.
A late response to an older poll cannot discharge this obligation. -/
@[expose] public def Received (w : Waiter) (time finish : Nat) (decision : Outcome) : Prop :=
  ∃ start, time < start ∧ w.issued start ∧ start ≤ finish ∧
    w.reply start = some (finish, .observed (.terminal decision))

/-- Each definitive reply is correlated with the waiter's own read in a
covered finite history containing the exposure. This records the operation,
key and response as delivered, without requiring a particular answer. -/
@[expose] public def Correlated (w : Waiter) (covered : Set (List (Nat × Fault)))
    (runs : Set (Trace Call Reply Fault)) (key : Key) (outcome : Outcome) (time : Nat) : Prop :=
  ∀ start finish answer, time < start → w.issued start →
    w.reply start = some (finish, answer) →
    ∃ run ∈ runs, run.faults ∈ covered ∧ Exposed run.calls key outcome time ∧
      (⟨start, .read key, some (finish, answer)⟩ : Visit) ∈ run.calls

/-- Poll when the timer fires or a notification arrives, unless a
post-cut terminal reply already arrived. The hint count can be zero
throughout, or arbitrarily large. Retries may overlap unanswered calls. -/
@[expose] public def Reconciles (w : Waiter) (time : Nat) (hints : Nat → Nat) : Prop :=
  ∀ n, time < n → (w.timer n ∨ 0 < hints n) →
    (¬ ∃ finish < n, ∃ decision, w.Received time finish decision) → w.issued n

/-- Every connected submission receives some definitive reply in finite
time. This hypothesis makes no assertion about the returned value. -/
@[expose] public def Responsive (w : Waiter) : Prop :=
  ∀ start, w.issued start → w.connected start →
    ∃ finish ≥ start, ∃ answer, w.reply start = some (finish, answer)

private theorem delivered (durable : Durable covered runs) (linked : w.Correlated covered runs key outcome time)
    {start finish answer} (later : time < start) (sent : w.issued start)
    (answered : w.reply start = some (finish, answer)) : answer = .observed (.terminal outcome) :=
  let ⟨run, possible, applies, ⟨i, member, reply, received, exposed⟩, poll⟩ := linked _ _ _ later sent answered
  durable run possible applies i member time reply received key outcome exposed start finish answer later poll

/-- The waiter receives the exposed decision despite arbitrary missed or
duplicate hints. Fair timer opportunities and eventual connectivity supply
one usable poll unless a terminal reply has arrived already. Response and
durability play separate roles. -/
public theorem eventual (durable : Durable covered runs) (linked : w.Correlated covered runs key outcome time)
    (poll : w.Reconciles time hints) (fair : ∀ bound, ∃ n ≥ bound, w.timer n)
    (online : ∃ bound, ∀ n ≥ bound, w.connected n) (service : w.Responsive) :
    ∃ finish, w.Received time finish outcome := by
  obtain ⟨bound, live⟩ := online; obtain ⟨n, large, ready⟩ := fair (max bound (time + 1))
  obtain ⟨connected, later⟩ := max_le_iff.mp large
  have finish (s : Nat) (af : time < s) (st : w.issued s) {fn : Nat} (ord : s ≤ fn) {ans : Reply}
      (got : w.reply s = some (fn, ans)) : ∃ fn, w.Received time fn outcome :=
    ⟨fn, s, af, st, ord, got.trans (congrArg (fun r => some (fn, r)) (delivered durable linked af st got))⟩
  by_cases prior : ∃ finish < n, ∃ decision, w.Received time finish decision
  · obtain ⟨_, _, _, s, after, st, ord, got⟩ := prior; exact finish s after st ord got
  · have st := poll n later (.inl ready) prior; obtain ⟨_, ord, _, got⟩ := service n st (live n connected)
    exact finish n later st ord got

end Waiter

/-- A pending read can return *after* an acknowledged commit when it
started earlier. The history has a valid serialization and retains the
decision under the strict precedence contract. -/
public theorem overlapping_poll :
    let k : Key := ⟨0, 0⟩
    let reserve : Visit := ⟨0, .reserve k, some (1, .reserved)⟩
    let poll : Visit := ⟨2, .read k, some (5, .observed .pending)⟩
    let commit : Visit := ⟨3, .resolve k .succeeded, some (4, .resolved .committed)⟩
    let calls := [reserve, poll, commit]
    InvocationHistory.Explains step History.empty calls (calls.map Invocation.call) ∧
      Exposed calls k .succeeded 4 ∧ Retains calls ∧ (⟨2, .read k, some (5, .observed .pending)⟩ : Visit) ∈ calls := by
  intro k reserve poll commit calls
  have explained : InvocationHistory.Explains step History.empty calls (calls.map Invocation.call) :=
    ⟨calls, ⟨by simp [calls, reserve, poll, commit], by simp [calls, reserve, poll, commit], ⟨fun _ => true, by simp⟩,
      by simp [calls, reserve, poll, commit]⟩, by simp [calls, Agrees, reserve, poll, commit]; exact ⟨rfl, rfl, rfl⟩, rfl⟩
  exact ⟨explained, ⟨commit, by simp [calls], _, rfl, .commit ..⟩, retains_of_explains explained, by simp [calls, poll]⟩

/-- Even with connectivity and a responsive service, waiting exclusively
for a missed wake-up can wait forever. This idle waiter is compatible with
any covered history, including one that exposes a successful commit. -/
public theorem no_timer (covered : Set (List (Nat × Fault))) (runs : Set (Trace Call Reply Fault)) (key : Key) (outcome : Outcome) (time : Nat) :
    ∃ w : Waiter, w.Correlated covered runs key outcome time ∧ w.Reconciles time (fun _ => 0) ∧
      (∀ n, w.connected n) ∧ w.Responsive ∧ (∀ n, ¬ w.timer n) ∧ ¬ ∃ finish, w.Received time finish outcome :=
  ⟨⟨fun _ => False, fun _ => False, fun _ => none, fun _ => True⟩, by simp [Waiter.Correlated, Waiter.Reconciles, Waiter.Responsive, Waiter.Received]⟩

end Hydra.Protocol.CompletionRecovery
