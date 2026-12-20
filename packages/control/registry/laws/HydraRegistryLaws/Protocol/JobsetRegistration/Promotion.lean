module

public import HydraRegistryLaws.Protocol.JobsetRegistration.Service
public import HydraRegistryLaws.Protocol.JobsetRegistryRead.Registration
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraAuthority.AuthorityPromotion
import HydraSemantics.FencedCell

/-!
# Scoped registrations across writer promotion

One history describes one scope of a logical registry. At each append the
adapter must witness a prior invocation in the execution, compare the epoch
at commit, and serialize against the active rows. A reply need never arrive.
Only protection makes an append survive every subsequent promotion.

Here a promoted replica has applied a prefix of the old writer's log. This
sufficient replication contract rules out invented suffixes. Coverage of the
protected rows alone would allow one. The adapter must justify these cuts,
the allocator order and the association of physical listeners to the registry.
A command never includes an attempt. The issued predicate associates it
with an allocation consistent with the invocation. Timing and distinct
physical occurrences remain adapter obligations. A lost answer supplies
no independent evidence of the attempt.
-/

namespace Hydra.Protocol.JobsetRegistration.Promotion

open Hydra.Controller.JobsetRunRegistry (Run)
open Hydra.Evaluator.Journal (Attempt)
open JobsetRegistryRead (Snapshot invocation observe cursor)
open Hydra.Semantics.FencedCell (Cell)

variable {Scope Trigger Request Binding : Type}
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Registry" => Service.State (Scope × Trigger) Request Binding Attempt
local notation "Entry" => Trigger × Run Request Binding
local notation "Log" => AuthorityPromotion.State Entry

/-- A registry instance holds exactly the rows of this scope. -/
public def Represents (state : Registry) (scope : Scope) (rows : List Entry) : Prop :=
  ∀ trigger run, state.history (scope, trigger) = some run ↔ (trigger, run) ∈ rows

variable [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]

/-- The command is supplied independently of the run. The adapter witnesses
the invocation before committing, including when the reply is lost. -/
public structure Commit (issued : Input → Attempt → Prop) (scope : Scope) (before : Log)
    (epoch : Nat) (row : Entry) : Prop where
  /-- Compare inside the committing transaction. -/
  fence : epoch = before.writer.epoch
  /-- The serializer applies the actual invocation at the current cut. -/
  accepted : ∃ (cmd : Input) (registry : Registry), issued cmd row.2.attempt ∧ cmd.call.address = (scope, row.1) ∧
    Represents registry scope before.writer.observation ∧
    (Service.perform registry cmd).1 = .accepted row.2
  /-- First-page cursors start at zero. -/
  positive : 0 < invocation row
  /-- The allocator appends beyond every earlier invocation in this scope. -/
  later : ∀ earlier ∈ before.writer.observation, invocation earlier < invocation row

/-- Only a fresh registration extends this log. A read or commit can advance
protection. A new writer may discard an unprotected suffix. -/
public inductive Step (issued : Input → Attempt → Prop) (scope : Scope) : Log → Log → Prop where
  /-- Apply the accepted registration. -/
  | append {before epoch row} (commit : Commit issued scope before epoch row) :
      Step issued scope before (before.append epoch [row])
  /-- Protect an applied prefix before relying on it. -/
  | protect {before : Log} {epoch rows} (allowed : before.CanServe epoch rows) :
      Step issued scope before (before.protect epoch rows allowed)
  /-- Install a covered, applied replica under a higher epoch. -/
  | promote {before : Log} {candidate} (allowed : before.CanPromote candidate)
      (replicated : candidate.observation <+: before.writer.observation) :
      Step issued scope before (before.promote candidate allowed)

variable {issued : Service.Command (Scope × Trigger) Request Binding → Attempt → Prop} {scope : Scope}
  {before after : AuthorityPromotion.State (Trigger × Run Request Binding)} {epoch : Nat}
  {row : Trigger × Run Request Binding}

/-- Even without hearing the reply, recover the exact originating command
and establish that its trigger was unused at the commit cut. -/
public theorem Commit.origin (c : Commit issued scope before epoch row) :
    issued ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt ∧
      row.1 ∉ before.writer.observation.map Prod.fst := by
  rcases row with ⟨trigger, run⟩
  obtain ⟨⟨⟨address, submission⟩, candidate⟩, registry, sent, addr, active, accepted⟩ := c.accepted
  change address = (scope, trigger) at addr
  subst address
  let cmd : Input := ⟨⟨(scope, trigger), submission⟩, candidate⟩
  have delivered : Service.Delivered registry cmd (.accepted run) := by
    intro old
    obtain ⟨final, run, heard, done⟩ := AuthorityCall.exchange_trace (perform := Service.perform) registry cmd old
    exact ⟨_, final, run, done, heard.trans (congrArg _ accepted)⟩
  have outcome := (Service.exchange_iff registry cmd _ _).mp ⟨delivered, rfl⟩
  generalize h : (Service.perform registry cmd).2 = next at outcome
  cases outcome with
  | accepted attempt absent fresh =>
    refine ⟨sent, fun mem => ?_⟩
    obtain ⟨⟨other, r⟩, known, eq⟩ := List.mem_map.mp mem
    change other = trigger at eq
    subst other
    cases (absent.symm.trans ((active trigger r).mpr known))

/-- Forget the invocation and replication restrictions to use the general
authority watermark and fencing theorems. -/
public theorem history (steps : Relation.ReflTransGen (Step issued scope) before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before after := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | append => exact ih.tail (.append _ _ _)
    | protect h => exact ih.tail (.protect _ _ _ h)
    | promote h => exact ih.tail (.promote _ _ h)

private structure Valid (issued : Input → Attempt → Prop) (scope : Scope) (rows : List Entry) : Prop where
  origin : ∀ r ∈ rows, issued ⟨⟨(scope, r.1), r.2.request⟩, r.2.binding⟩ r.2.attempt
  positive : ∀ r ∈ rows, 0 < invocation r
  ordered : rows.Pairwise (fun x y => invocation x < invocation y)
  unique : (rows.map Prod.fst).Nodup

omit [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] in
private theorem Valid.takePrefix {xs ys : List Entry} (valid : Valid issued scope ys)
    (sub : xs <+: ys) : Valid issued scope xs :=
  ⟨fun r h => valid.origin r (sub.subset h), fun r h => valid.positive r (sub.subset h),
    valid.ordered.sublist sub.sublist, valid.unique.sublist (sub.map Prod.fst).sublist⟩

private theorem appended (commit : Commit issued scope before epoch row) :
    (before.append epoch [row]).writer.observation = before.writer.observation ++ [row] := by
  simp [AuthorityPromotion.State.append, Cell.publish, commit.fence]

private theorem Valid.step (valid : Valid issued scope before.writer.observation)
    (advance : Step issued scope before after) : Valid issued scope after.writer.observation := by
  cases advance with
  | protect => exact valid
  | promote _ replicated => exact valid.takePrefix replicated
  | append c =>
    rw [appended c]
    obtain ⟨sent, unused⟩ := c.origin
    refine ⟨?_, ?_, List.pairwise_append.mpr ⟨valid.ordered, by simp, ?_⟩, ?_⟩
    · intro r h
      rcases List.mem_append.mp h with earlier | last
      · exact valid.origin r earlier
      · exact (List.mem_singleton.mp last).symm ▸ sent
    · intro r h
      rcases List.mem_append.mp h with earlier | last
      · exact valid.positive r earlier
      · exact (List.mem_singleton.mp last).symm ▸ c.positive
    · intro x hx y hy
      exact (List.mem_singleton.mp hy).symm ▸ c.later x hx
    · rw [List.map_append]
      exact List.nodup_append.mpr ⟨valid.unique, by simp, fun _ hx _ hy eq =>
        unused ((List.mem_singleton.mp hy) ▸ eq ▸ hx)⟩

/-- An applied read at one scope, possibly behind the active writer. -/
public structure Cut (issued : Input → Attempt → Prop) (scope : Scope) where
  /-- The current writer and protection watermark. -/
  active : Log
  /-- Registration history from an empty registry at its original epoch. -/
  reached : ∃ first : Log, first.writer.observation = [] ∧
    Relation.ReflTransGen (Step issued scope) first active
  /-- Rows in the applied prefix. -/
  rows : List Entry
  /-- The epoch of the serving writer. -/
  epoch : Nat
  /-- This observation passed the active writer and coverage checks. -/
  served : active.CanServe epoch rows

private theorem Cut.valid (cut : Cut issued scope) : Valid issued scope cut.rows := by
  obtain ⟨first, empty, steps⟩ := cut.reached
  have active : Valid issued scope cut.active.writer.observation := by
    generalize cut.active = active at steps ⊢
    induction steps with
    | refl => rw [empty]; exact ⟨by simp, by simp, .nil, .nil⟩
    | tail _ step ih => exact ih.step step
  exact active.takePrefix cut.served.2.2

/-- Every observed row, including one beyond the protected prefix, has a
matching invocation for this scope, trigger, submission and original binding,
consistent with the stored attempt. -/
public theorem Cut.origin (cut : Cut issued scope) (member : row ∈ cut.rows) :
    issued ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt :=
  cut.valid.origin row member

/-- Interpret one cut per scope with inventory in registration order.
There is no common epoch or atomic cross-scope observation. -/
public def snapshot (cuts : ∀ s : Scope, Cut issued s) : Snapshot Scope Trigger Request Binding where
  rows s := (cuts s).rows
  positive s := (cuts s).valid.positive
  ordered s := (cuts s).valid.ordered
  unique s := List.pairwise_map.mp (cuts s).valid.unique
  listing s := (cuts s).rows.toArray
  complete s := by simp

/-- Protect the applied log immediately after this commit. Replication through
this position is a premise for using this state as a recovery point. -/
public def Commit.protectedState (_ : Commit issued scope before epoch row) : Log :=
  let next := before.append epoch [row]
  next.protect next.writer.epoch next.writer.observation ⟨rfl, next.covers, List.prefix_rfl⟩

/-- Commit and protection are two distinct transitions, neither requiring
an acknowledgement to the original caller. -/
public theorem Commit.protected_steps (commit : Commit issued scope before epoch row) :
    Relation.ReflTransGen (Step issued scope) before commit.protectedState :=
  .tail (.single (.append commit)) (.protect ⟨rfl, (before.append epoch [row]).covers, List.prefix_rfl⟩)

/-- At any later serving cut the original binding is still the immediate
successor of the pre-commit cursor. A replacement listener with the active
registry can deliver that run even with a different candidate or allocator.
The exchange is a possible delivery, without an assumption that either call
received a reply. -/
public theorem protected_replay (commit : Commit issued scope before epoch row)
    (cuts : ∀ s : Scope, Cut issued s)
    (steps : Relation.ReflTransGen (Step issued scope) commit.protectedState (cuts scope).active)
    (replacement : Registry)
    (active : Represents replacement scope (cuts scope).active.writer.observation)
    (candidate : Binding) :
    let retry : Input := ⟨⟨(scope, row.1), row.2.request⟩, candidate⟩
    before.writer.observation ++ [row] <+: (cuts scope).rows ∧
      observe (snapshot cuts) (.lookup scope row.1) = some row.2 ∧
      observe (snapshot cuts) (.page scope (cursor before.writer.observation) 1) = #[row] ∧
      Service.perform replacement retry = (.replayed row.2, replacement) ∧
      Service.Delivered replacement retry (.replayed row.2) := by
  intro retry
  have seen := AuthorityPromotion.State.served_prefix_of_steps (history steps) (cuts scope).served
  change (before.append epoch [row]).writer.observation <+: (cuts scope).rows at seen
  rw [appended commit] at seen
  have mem : row ∈ (cuts scope).rows := seen.subset (by simp)
  have stored := (active row.1 row.2).mpr ((cuts scope).served.2.2.subset mem)
  refine ⟨seen, (JobsetRegistryRead.lookup_iff ..).mpr ?_,
    JobsetRegistryRead.next_after_prefix _ _ _ _ seen, ?_,
    ((Service.exchange_iff replacement retry _ replacement).mpr (.replayed row.2 stored rfl)).1⟩
  · simpa [observe, snapshot] using mem
  · simp [Service.perform, Authority.perform, retry, stored]

/-- The general watermark check alone admits a newer writer with an
uninvoked suffix and lets it serve the invented row. No cut generated
from this same set of invocations can contain that row. -/
public theorem uninvoked_suffix (cut : Cut issued scope)
    (absent : ¬ issued ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt) :
    let candidate : Cell (List Entry) :=
      ⟨cut.active.writer.epoch + 1, cut.active.writer.observation ++ [row]⟩
    ∃ allowed : cut.active.CanPromote candidate,
      (cut.active.promote candidate allowed).CanServe candidate.epoch candidate.observation ∧
      row ∈ candidate.observation ∧ ∀ later : Cut issued scope, row ∉ later.rows := by
  intro candidate
  have allowed : cut.active.CanPromote candidate :=
    ⟨Nat.lt_succ_self _, cut.active.covers.trans (List.prefix_append _ _)⟩
  exact ⟨allowed, ⟨rfl, allowed.2, List.prefix_rfl⟩, by simp [candidate],
    fun later mem => absent (later.origin mem)⟩

end Hydra.Protocol.JobsetRegistration.Promotion
