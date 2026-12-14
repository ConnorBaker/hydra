module

public import HydraExecutionLaws.InvocationHistory
import all HydraAuthority.AuthorityPromotion
import all HydraCompletionApi.Completion
import all HydraExecutionLaws.ConcurrentGrants
import all HydraExecutionLaws.InvocationHistory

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
