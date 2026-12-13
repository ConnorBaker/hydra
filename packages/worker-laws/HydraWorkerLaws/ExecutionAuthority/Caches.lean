module

public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorker.Protocol.WorkerControl.Exchange
import all HydraWorker.Protocol.WorkerControl.Exchange
import all HydraAuthority.WorkerExecution

/-! A phase belongs to one worker cache. A launch claim belongs to the
shared reservation history. Completed handlers remain in both accounts
when their replies are lost. Calls interrupted inside a handler need
separate evidence of any durable effects. -/

namespace Hydra.Agent.ExecutionAuthority.Caches

open Hydra.Protocol.WorkerControl
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase StartResult)
open Scoped (Origin)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A completed local action, including the phase actually sampled or installed. -/
public inductive Action where
  /-- A successful bind may insert a fresh entry or recover an existing entry. -/
  | bind (inserted : Bool) (attached : Phase)
  /-- The cache read at Start can differ from an earlier preflight check. -/
  | start (read : Phase) (result : StartResult)
  /-- A positive observation records the phase of the locked read. -/
  | observe (read : Phase)

/-- One handler and its caller's delivery outcome. The tokens refer only
to the worker invocation. -/
public structure Event where
  /-- The internal action, even for a dropped reply. -/
  action : Action
  /-- Whether the controller heard the response. -/
  delivered : Bool
  /-- Worker input world. -/
  input : Token
  /-- Worker output world. -/
  output : Token

/-- Command attached to the exact origin of this history. -/
@[expose] public def Action.command : Action → Command
  | .bind .. => .bind
  | .start .. => .start
  | .observe .. => .observe

/-- A new pending binding starts from the held phase. Restoration of
consumed or retired authority starts in the recovered phase. -/
@[expose] public def Action.before : Action → Phase
  | .bind true .pending => .held
  | .bind _ p | .start p _ | .observe p => p

/-- Only a fresh handoff moves a Start out of its prior phase. -/
@[expose] public def Action.after : Action → Phase
  | .start _ .started => .active
  | .bind _ p | .start p _ | .observe p => p


variable {Output Decision : Type}
  {worker : Worker UInt64 UInt64 String Output Decision} {o : Origin} {e : Event}

/-- Actual local IO for the supplied cache and origin. Bind is positive
and the cache never stores the pre-binding held phase. Start requires a
cache hit. A cold worker can report unavailable even for an active claim.
These facts do not require that the controller heard a response. -/
@[expose] public def Event.Ran (worker : Worker UInt64 UInt64 String Output Decision)
    (o : Origin) (e : Event) : Prop :=
  worker.ledgerIdentity = some o.1 ∧ worker.Journaled ∧
  match e.action with
  | .bind inserted p => worker.bind o.2 e.input = .ok .bound e.output ∧
      worker.Attachment o.2 e.input e.output inserted p ∧ p ≠ .held
  | .start p result => worker.start o.2 e.input = .ok result e.output ∧
      worker.StartRead o.2 e.input p
  | .observe p => ∃ seen, worker.observe o.2 e.input = .ok (some seen) e.output ∧
      seen.phase = p

/-- Project one handler to the existing local session. -/
public theorem Event.step (ran : e.Ran worker o) (verified : Prop) :
    Step verified e.action.before e.action.command e.action.after := by
  obtain ⟨_, journal, result⟩ := ran
  cases h : e.action with
  | bind inserted p =>
    rw [h] at result
    have defined : p ≠ .held := result.2.2
    cases inserted
    · exact .rebound p defined
    · cases p <;> first | exact .bound | exact .rebound _ defined
  | observe p => exact .observed _
  | start p reply =>
    rw [h] at result
    cases reply with
    | started =>
      have pending := Worker.start_pending result.1 journal result.2
      subst p
      exact .started .pending
    | existing | unavailable =>
      cases p <;> first | exact .preflightRefused | exact .started _

/-- Ordered handlers for one worker. Consecutive calls must sample the
phase left by the previous handler. No continuity across workers follows
from their sharing a lineage. -/
@[expose] public def Continuous (worker : Worker UInt64 UInt64 String Output Decision)
    (o : Origin) (initial : Phase) : List Event → Prop
  | [] => True
  | event :: rest => event.Ran worker o ∧ event.action.before = initial ∧
      Continuous worker o event.action.after rest

/-- Preserve commands and post-phases of all completed handlers, including
those absent from the controller's reply stream. -/
@[expose] public def log (events : List Event) : List (Command × Phase) :=
  events.map fun e => (e.action.command, e.action.after)

private theorem realize {p : Phase} {s : Exchange.Store} {events : List Event}
    (verified : Origin → Prop) (history : Continuous worker o p events)
    (old : Option (Phase × Command))
    (stored : s .worker .state = .state o old p)
    (agreed : old ≠ none → s .controller .state = .state o old p) :
    ∃ finish, (Exchange.network verified).MTr
        ⟨Exchange.endpoints o ((log events).map Prod.fst), s⟩
        (Exchange.labels o p (log events)) finish ∧
      Exchange.completed o (((log events).map Prod.snd).getLastD p) finish := by
  induction events generalizing p s old with
  | nil => exact ⟨_, .refl, (fun _ => rfl), old, stored, agreed⟩
  | cons e es ih =>
    obtain ⟨run, rfl, tail⟩ := history
    obtain ⟨finish, rest, done⟩ := ih tail (some (e.action.before, e.action.command))
      (s := Exchange.returned o e.action.before e.action.command e.action.after s) rfl (fun _ => rfl)
    refine ⟨finish, .stepL Exchange.request_step (.stepL
      (Exchange.compute_step stored (Event.step (worker := worker) (o := o) (e := e) run (verified o))) (.stepL Exchange.response_step rest)), ?_⟩
    simpa only [log, List.map_cons, List.getLastD_cons] using done

/-- Exact synchronous explanation of all completed handlers at one cache.
The logical labels include replies lost on the way to the client. The
controller need not have learned the whole log. -/
public theorem projection {p : Phase} {events : List Event}
    (verified : Origin → Prop) (history : Continuous worker o p events) :
    let entries := log events
    let commands := entries.map Prod.fst
    let final := (entries.map Prod.snd).getLastD p
    Trace (verified o) p commands final ∧
    ∃ finish, (Exchange.network verified).MTr (Exchange.initial o o p commands)
      (Exchange.labels o p entries) finish ∧ Exchange.completed o final finish := by
  obtain ⟨finish, run, done⟩ :=
    realize (s := fun _ _ => .state o none p) verified history none rfl (fun bad => (bad rfl).elim)
  refine ⟨?_, finish, run, done⟩
  obtain ⟨q, trace, ⟨_, _, eq, _⟩, _⟩ :=
    Exchange.sound (o := o) (p := p) (cs := (log events).map Prod.fst) run done.1
  obtain ⟨_, _, last, _⟩ := done
  rw [last] at eq
  cases eq
  exact trace

/-- The input to every prefix is justified by the same cache continuity. -/
public theorem Continuous.take {p : Phase} {events : List Event}
    (history : Continuous worker o p events) (n : Nat) :
    Continuous worker o p (events.take n) := by
  induction events generalizing p n with
  | nil => simpa using history
  | cons e es ih =>
    cases n with
    | zero => exact True.intro
    | succ n =>
      obtain ⟨ran, same, tail⟩ := history
      exact ⟨ran, same, ih tail n⟩

/-- A completed fresh Start exhibits its actual claim and handoff even if
the caller heard nothing. -/
public theorem Event.handoff {p : Phase} (ran : e.Ran worker o)
    (fresh : e.action = .start p .started) :
    ∃ u v, worker.Acquired o.2 u v ∧ worker.Handoff o.2 e.input u v e.output := by
  obtain ⟨_, journal, result⟩ := ran
  rw [fresh] at result
  exact Worker.start_handoff result.1 journal

/-- A lost successful Start still consumes the permission. No later
prefix at this continuous cache can reach pending again. -/
public theorem unanswered {p : Phase} {rest : List Event}
    (history : Continuous worker o p (e :: rest))
    (unanswered : e.delivered = false)
    (fresh : e.action = .start p .started) :
    e ∉ (e :: rest).filter (·.delivered) ∧
    (∃ u v, worker.Acquired o.2 u v ∧ worker.Handoff o.2 e.input u v e.output) ∧
    ∀ n, (((log (rest.take n)).map Prod.snd).getLastD .active).start.1 ≠ .started := by
  obtain ⟨ran, _, tail⟩ := history
  rw [fresh] at tail
  exact ⟨by simp [unanswered], Event.handoff ran fresh, fun n =>
    no_second_start (projection (fun _ => False) (Continuous.take tail n)).1⟩

open Hydra.Agent.Recovery (Permission)

/-- The claim needs accounting even after retirement disables new work. -/
@[expose] public def consumed (p : Permission) : Prop :=
  p = .claimed ∨ p = .retiredClaimed

/-- A journal explanation for completed handlers across any number of
worker caches sharing one origin. Give distinct invocation occurrences
distinct positions. The history can contain unrelated effects and hidden
claims between these positions. An acquired claim used for task submission
must correspond to a fresh transition at that invocation's position. This
is a storage and correlation premise, not a consequence of token equality. -/
public structure Shared {ι : Type}
    (workers : ι → Worker UInt64 UInt64 String Output Decision)
    (o : Origin) (events : ι → Event) where
  /-- Actual permission history at this origin. -/
  permission : Nat → Permission
  /-- Where the invocation exercised its permission, if it did so. -/
  position : ι → Nat
  /-- Replaying the receipt for one acquisition cannot justify another call. -/
  distinct : Function.Injective position
  /-- Retirement never erases the fact of consumption. -/
  retains : ∀ n, consumed (permission n) → consumed (permission (n+1))
  /-- Fresh returns from actual claim calls account for their transition. -/
  reflects : ∀ i p u v, (events i).action = .start p .started →
    (events i).Ran (workers i) o → (workers i).Acquired o.2 u v →
    (workers i).Handoff o.2 (events i).input u v (events i).output →
    permission (position i) = .unrecorded ∧ permission (position i + 1) = .claimed

variable {ι : Type} {workers : ι → Worker UInt64 UInt64 String Output Decision}
    {events : ι → Event} {i j : ι}

/-- No handler at a later position can start work once a shared claim was
consumed. This includes hidden claims without a completed Start handler. -/
public theorem Shared.excludes {n : Nat} (history : Shared workers o events)
    (used : consumed (history.permission n)) (later : n ≤ history.position i)
    (ran : (events i).Ran (workers i) o) (p : Phase) :
    (events i).action ≠ .start p .started := by
  intro fresh
  obtain ⟨u, v, acquired, posted⟩ := Event.handoff ran fresh
  have still : ∀ k, n ≤ k → consumed (history.permission k) := by
    intro k h
    induction h with
    | refl => exact used
    | step _ ih => exact history.retains _ ih
  have impossible := still _ later
  rw [(history.reflects i p u v fresh ran acquired posted).1] at impossible
  rcases impossible with bad | bad <;> contradiction

/-- Across different caches, even if both saw pending and neither caller
heard the result, at most one invocation can report a fresh launch. This
uses no global phase continuity. -/
public theorem Shared.unique_start (history : Shared workers o events)
    (ran : (events i).Ran (workers i) o) (other : (events j).Ran (workers j) o)
    {p q : Phase} (fresh : (events i).action = .start p .started)
    (again : (events j).action = .start q .started) : i = j := by
  apply history.distinct
  rcases lt_trichotomy (history.position i) (history.position j) with lt | eq | gt
  · obtain ⟨u, v, acquired, posted⟩ := Event.handoff ran fresh
    exact (history.excludes (.inl (history.reflects i p u v fresh ran acquired posted).2)
      lt other q again).elim
  · exact eq
  · obtain ⟨u, v, acquired, posted⟩ := Event.handoff other again
    exact (history.excludes (.inl (history.reflects j q u v again other acquired posted).2)
      gt ran p fresh).elim

/-- A pending cache cannot report the other worker's task as its own.
After consumption, even an entirely unobserved one, a returned Start
on that stale entry must say unavailable. -/
public theorem Shared.stale_pending {n : Nat} (history : Shared workers o events)
    (used : consumed (history.permission n)) (later : n ≤ history.position i)
    (ran : (events i).Ran (workers i) o) {reply : StartResult}
    (pending : (events i).action = .start .pending reply) :
    reply = .unavailable := by
  cases reply with
  | unavailable => rfl
  | started => exact (history.excludes used later ran .pending pending).elim
  | existing =>
    obtain ⟨_, _, result⟩ := ran
    rw [pending] at result
    exact (Worker.pending_not_existing result.2 _ result.1).elim

end Hydra.Agent.ExecutionAuthority.Caches
