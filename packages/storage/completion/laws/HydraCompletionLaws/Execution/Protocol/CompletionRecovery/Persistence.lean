module

public import HydraCompletionLaws.Execution.Persistence
public import HydraAuthoritySession.Execution.Protocol.CompletionRecovery
import all HydraCompletionLaws.Execution.Persistence
import all HydraCompletionApi.Completion
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraAuthorityLaws.Execution.InvocationHistory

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

private theorem position {s : History} {order : List Visit} {target : Visit}
    (ok : Agrees step s order)
    (precedence : order.Pairwise fun i j => ∀ r ∈ j.reply, i.start ≤ r.1)
    (valid : ∀ i ∈ order, ∀ r ∈ i.reply, i.start ≤ r.1)
    (known : (key, outcome) ∈ s.decisions ∨ Exposed order key outcome time)
    (later : time < target.start) (member : target ∈ order) :
    ∃ pre post, order = pre ++ target :: post ∧
      (pre.foldl execute s).read key = .terminal outcome ∧
      ∀ r ∈ target.reply, (step (pre.foldl execute s) target.call).1 = r.2 := by
  induction order generalizing s with
  | nil => contradiction
  | cons i rest ih =>
    obtain ⟨first, tail⟩ := ok
    obtain ⟨before, pairwise⟩ := List.pairwise_cons.mp precedence
    rcases List.mem_cons.mp member with rfl | after
    · refine ⟨[], rest, rfl, ?_, first⟩
      rcases known with recorded | ⟨j, hj, reply, answered, _⟩
      · exact recorded
      · apply False.elim
        apply Nat.not_le_of_lt later
        rcases List.mem_cons.mp hj with rfl | remains
        · exact valid _ (by simp) (time, reply) answered
        · exact before j remains (time, reply) answered
    · have next : (key, outcome) ∈ (execute s i).decisions ∨ Exposed rest key outcome time := by
        rcases known with recorded | ⟨j, hj, reply, answered, exposed⟩
        · exact .inl (preserves _ _ recorded)
        rcases List.mem_cons.mp hj with rfl | remains
        · exact .inl (established s exposed (first (time, reply) answered))
        · exact .inr ⟨j, remains, reply, answered, exposed⟩
      obtain ⟨pre, post, order, recorded, answer⟩ := ih tail pairwise
        (fun j hj => valid j (List.mem_cons_of_mem _ hj)) next after
      exact ⟨i :: pre, post, congrArg (i :: ·) order, recorded, answer⟩

private theorem at_call {calls order : List Visit} {target : Visit}
    (schedule : Schedule calls order) (ok : Agrees step initialState order)
    (seen : Exposed calls key outcome time) (later : time < target.start) (member : target ∈ order) :
    ∃ pre post, order = pre ++ target :: post ∧
      (pre.foldl execute initialState).read key = .terminal outcome ∧
      ∀ r ∈ target.reply, (step (pre.foldl execute initialState) target.call).1 = r.2 := by
  obtain ⟨subset, _, kept⟩ := schedule.occurrences
  obtain ⟨i, present, value, replied, exposure⟩ := seen
  have seen' : Exposed order key outcome time :=
    ⟨i, kept i present (by simp [replied]), value, replied, exposure⟩
  exact position ok schedule.2.2.2 (fun j hj => schedule.2.1 j (subset hj)) (.inr seen') later member

/-- In every explaining order, a conflicting retry kept in that order
has no effect, even when its answer was lost. An omitted call contributes
no step. -/
public theorem retained_retry {calls order : List Visit}
    (schedule : Schedule calls order) (ok : Agrees step initialState order)
    (seen : Exposed calls key outcome time) {start : Nat} {reply : Option (Nat × Reply)}
    {other : Outcome} (different : other ≠ outcome) (later : time < start)
    (kept : ⟨start, .resolve key other, reply⟩ ∈ order) :
    ∃ pre post : List Visit, order = pre ++ ⟨start, .resolve key other, reply⟩ :: post ∧
      let atRetry := pre.foldl (fun s i => (step s i.call).2) initialState
      atRetry.resolve key other = (.conflict, atRetry) := by
  obtain ⟨pre, post, eq, recorded, _⟩ := at_call schedule ok seen later kept
  exact ⟨pre, post, eq, History.resolve_conflict _ _ recorded different⟩

private theorem after_exposure (provider : Linearizable step initialState covered runs)
    (possible : run ∈ runs) (applies : run.faults ∈ covered)
    (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} {command : Call} (later : time < start)
    (member : ⟨start, command, some (finish, answer)⟩ ∈ run.calls) :
    ∃ pre post : List Visit,
      let order := pre ++ ⟨start, command, some (finish, answer)⟩ :: post
      Schedule run.calls order ∧ Agrees step initialState order ∧
      (pre.foldl execute initialState).read key = .terminal outcome ∧
      (step (pre.foldl execute initialState) command).1 = answer := by
  obtain ⟨_, order, schedule, ok, _⟩ := provider run possible applies
  obtain ⟨pre, post, rfl, recorded, correct⟩ :=
    at_call schedule ok seen later (schedule.occurrences.2.2 _ member rfl)
  exact ⟨pre, post, schedule, ok, recorded, correct (finish, answer) rfl⟩

/-- An answered lookup strictly after exposure returns that decision.
At its position in one legal serialization, both projected endpoint networks admit
a run returning this same answer, with or without an advisory wake-up. -/
public theorem recovered_read (provider : Linearizable step initialState covered runs)
    (possible : run ∈ runs) (applies : run.faults ∈ covered)
    (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} (later : time < start)
    (lookup : ⟨start, .read key, some (finish, answer)⟩ ∈ run.calls) :
    answer = .observed (.terminal outcome) ∧
    ∃ pre post : List Visit,
      let order := pre ++ ⟨start, .read key, some (finish, answer)⟩ :: post
      let atRead := pre.foldl (fun s i => (step s i.call).2) initialState
      Schedule run.calls order ∧ Agrees step initialState order ∧
      ∀ wake : Bool, ∃ final : Configuration,
        endpointLts.MTr (initial atRead wake key) (readLabels wake key (.terminal outcome)) final ∧
        final.store .caller .answer = .observation (.terminal outcome) ∧
        ∀ role, final.net role = .nil := by
  obtain ⟨pre, post, order, ok, recorded, returned⟩ :=
    after_exposure provider possible applies seen later lookup
  refine ⟨returned.symm.trans (congrArg Reply.observed recorded), pre, post, order, ok, ?_⟩
  intro wake
  have path := readTrace (pre.foldl execute initialState) key wake
  rwa [recorded] at path

/-- A different resolution started after exposure gets a conflict if
answered. Its transition at that position preserves the entire history. -/
public theorem recovered_conflict (provider : Linearizable step initialState covered runs)
    (possible : run ∈ runs) (applies : run.faults ∈ covered)
    (seen : Exposed run.calls key outcome time)
    {start finish : Nat} {answer : Reply} {other : Outcome}
    (different : other ≠ outcome) (later : time < start)
    (retry : ⟨start, .resolve key other, some (finish, answer)⟩ ∈ run.calls) :
    answer = .resolved .conflict ∧
    ∃ pre post : List Visit,
      let order := pre ++ ⟨start, .resolve key other, some (finish, answer)⟩ :: post
      let atRetry := pre.foldl (fun s i => (step s i.call).2) initialState
      Schedule run.calls order ∧ Agrees step initialState order ∧
      atRetry.resolve key other = (.conflict, atRetry) := by
  obtain ⟨pre, post, order, ok, recorded, returned⟩ :=
    after_exposure provider possible applies seen later retry
  have refused := History.resolve_conflict _ _ recorded different
  refine ⟨returned.symm.trans ?_, pre, post, order, ok, refused⟩
  simp [step, refused]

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

private theorem delivered (durable : Durable covered runs)
    (linked : w.Correlated covered runs key outcome time)
    {start finish answer} (later : time < start) (sent : w.issued start)
    (answered : w.reply start = some (finish, answer)) :
    answer = .observed (.terminal outcome) := by
  obtain ⟨run, possible, applies, ⟨i, member, reply, received, exposed⟩, poll⟩ :=
    linked _ _ _ later sent answered
  exact durable run possible applies i member time reply received key outcome exposed
    start finish answer later poll

/-- The waiter receives the exposed decision despite arbitrary missed or
duplicate hints. Fair timer opportunities and eventual connectivity supply
one usable poll unless a terminal reply has arrived already. Response and
durability play separate roles. -/
public theorem eventual (durable : Durable covered runs)
    (linked : w.Correlated covered runs key outcome time)
    (poll : w.Reconciles time hints)
    (fair : ∀ bound, ∃ n ≥ bound, w.timer n)
    (online : ∃ bound, ∀ n ≥ bound, w.connected n)
    (service : w.Responsive) :
    ∃ finish, w.Received time finish outcome := by
  obtain ⟨bound, live⟩ := online
  obtain ⟨n, large, ready⟩ := fair (max bound (time + 1))
  obtain ⟨connected, later⟩ := max_le_iff.mp large
  by_cases prior : ∃ finish < n, ∃ decision, w.Received time finish decision
  · obtain ⟨finish, _, decision, start, after, sent, ordered, got⟩ := prior
    have correct := delivered durable linked after sent got
    exact ⟨finish, start, after, sent, ordered, got.trans (congrArg (fun r => some (finish, r)) correct)⟩
  · have sent := poll n later (.inl ready) prior
    obtain ⟨finish, ordered, reply, got⟩ := service n sent (live n connected)
    have correct := delivered durable linked later sent got
    exact ⟨finish, n, later, sent, ordered, got.trans (congrArg (fun r => some (finish, r)) correct)⟩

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
      Exposed calls k .succeeded 4 ∧ Retains calls ∧
      (⟨2, .read k, some (5, .observed .pending)⟩ : Visit) ∈ calls := by
  intro k reserve poll commit calls
  have explained : InvocationHistory.Explains step History.empty calls (calls.map Invocation.call) := by
    refine ⟨calls, ⟨?_, ?_, ⟨fun _ => true, by simp⟩, ?_⟩, ?_, rfl⟩
    · simp [calls, reserve, poll, commit]
    · simp [calls, reserve, poll, commit]
    · simp [calls, reserve, poll, commit]
    · simp [calls, Agrees, reserve, poll, commit]
      exact ⟨rfl, rfl, rfl⟩
  exact ⟨explained, ⟨commit, by simp [calls], _, rfl, .commit ..⟩,
    retains_of_explains explained, by simp [calls, poll]⟩

/-- Even with connectivity and a responsive service, waiting exclusively
for a missed wake-up can wait forever. This idle waiter is compatible with
any covered history, including one that exposes a successful commit. -/
public theorem no_timer (covered : Set (List (Nat × Fault))) (runs : Set (Trace Call Reply Fault))
    (key : Key) (outcome : Outcome) (time : Nat) :
    ∃ w : Waiter, w.Correlated covered runs key outcome time ∧
      w.Reconciles time (fun _ => 0) ∧ (∀ n, w.connected n) ∧ w.Responsive ∧
      (∀ n, ¬ w.timer n) ∧ ¬ ∃ finish, w.Received time finish outcome := by
  refine ⟨⟨fun _ => False, fun _ => False, fun _ => none, fun _ => True⟩, ?_⟩
  simp [Waiter.Correlated, Waiter.Reconciles, Waiter.Responsive, Waiter.Received]

end Hydra.Protocol.CompletionRecovery
