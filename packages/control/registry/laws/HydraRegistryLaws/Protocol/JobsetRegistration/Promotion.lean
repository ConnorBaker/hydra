module

public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
public import HydraAuthority.AuthorityPromotion
public import HydraRegistry.JobsetRunRegistry.Allocation
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraAuthority.AuthorityPromotion
import all HydraRegistry.JobsetRunRegistry.Allocation
import HydraSemantics.FencedCell
import Mathlib.Logic.Function.Basic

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

section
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
  change address = (scope, trigger) at addr; subst address
  let cmd : Input := ⟨⟨(scope, trigger), submission⟩, candidate⟩
  have delivered : Service.Delivered registry cmd (.accepted run) := fun old =>
    let ⟨final, r, heard, done⟩ := AuthorityCall.exchange_trace (perform := Service.perform) registry cmd old
    ⟨_, final, r, done, heard.trans (congrArg _ accepted)⟩
  have outcome := (Service.exchange_iff registry cmd (.accepted run) (Service.perform registry cmd).2).mp ⟨delivered, rfl⟩
  generalize h : (Service.perform registry cmd).2 = next at outcome
  cases outcome with
  | accepted _ absent _ =>
    refine ⟨sent, fun mem => ?_⟩
    obtain ⟨⟨_, r⟩, known, rfl⟩ := List.mem_map.mp mem
    cases absent.symm.trans ((active _ r).mpr known)
/-- Forget the invocation and replication restrictions to use the general
authority watermark and fencing theorems. -/
public theorem history (steps : Relation.ReflTransGen (Step issued scope) before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before after := by
  induction steps with
  | refl => exact .refl
  | tail _ step ih => cases step with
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
    rw [appended c]; obtain ⟨sent, unused⟩ := c.origin
    refine ⟨fun r h => (List.mem_append.mp h).elim (valid.origin r) (fun l => (List.mem_singleton.mp l).symm ▸ sent),
      fun r h => (List.mem_append.mp h).elim (valid.positive r) (fun l => (List.mem_singleton.mp l).symm ▸ c.positive),
      List.pairwise_append.mpr ⟨valid.ordered, by simp, fun x hx y hy => (List.mem_singleton.mp hy).symm ▸ c.later x hx⟩, ?_⟩
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨valid.unique, by simp, fun _ hx _ hy eq => unused ((List.mem_singleton.mp hy) ▸ eq ▸ hx)⟩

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
public theorem protected_replay (commit : Commit issued scope before epoch row) (cuts : ∀ s : Scope, Cut issued s)
    (steps : Relation.ReflTransGen (Step issued scope) commit.protectedState (cuts scope).active)
    (replacement : Registry) (active : Represents replacement scope (cuts scope).active.writer.observation) (candidate : Binding) :
    let retry : Input := ⟨⟨(scope, row.1), row.2.request⟩, candidate⟩
    before.writer.observation ++ [row] <+: (cuts scope).rows ∧ observe (snapshot cuts) (.lookup scope row.1) = some row.2 ∧
      observe (snapshot cuts) (.page scope (cursor before.writer.observation) 1) = #[row] ∧
      Service.perform replacement retry = (.replayed row.2, replacement) ∧ Service.Delivered replacement retry (.replayed row.2) := by
  intro retry
  have seen := AuthorityPromotion.State.served_prefix_of_steps (history steps) (cuts scope).served
  change (before.append epoch [row]).writer.observation <+: (cuts scope).rows at seen
  rw [appended commit] at seen
  have mem : row ∈ (cuts scope).rows := seen.subset (by simp)
  have stored := (active row.1 row.2).mpr ((cuts scope).served.2.2.subset mem)
  refine ⟨seen, (JobsetRegistryRead.lookup_iff ..).mpr (by simpa [observe, snapshot] using mem),
    JobsetRegistryRead.next_after_prefix _ _ _ _ seen,
    by simp [Service.perform, Authority.perform, retry, stored],
    ((Service.exchange_iff replacement retry _ replacement).mpr (.replayed row.2 stored rfl)).1⟩
/-- The general watermark check alone admits a newer writer with an
uninvoked suffix and lets it serve the invented row. No cut generated
from this same set of invocations can contain that row. -/
public theorem uninvoked_suffix (cut : Cut issued scope)
    (absent : ¬ issued ⟨⟨(scope, row.1), row.2.request⟩, row.2.binding⟩ row.2.attempt) :
    let candidate : Cell (List Entry) := ⟨cut.active.writer.epoch + 1, cut.active.writer.observation ++ [row]⟩
    ∃ allowed : cut.active.CanPromote candidate,
      (cut.active.promote candidate allowed).CanServe candidate.epoch candidate.observation ∧
      row ∈ candidate.observation ∧ ∀ later : Cut issued scope, row ∉ later.rows := by
  intro candidate
  have allowed : cut.active.CanPromote candidate := ⟨Nat.lt_succ_self _, cut.active.covers.trans (List.prefix_append _ _)⟩
  exact ⟨allowed, ⟨rfl, allowed.2, List.prefix_rfl⟩, by simp [candidate], fun later mem => absent (later.origin mem)⟩

end
end Hydra.Protocol.JobsetRegistration.Promotion

namespace Hydra.Protocol.JobsetRegistration.AllocationHistory

/-! Derive every scope's registration order from one sequence of owner
commands. A replay, refused call or successful call in another scope
leaves the scoped sequence unchanged, even if the owner cursor advances. -/

open Hydra.Controller.JobsetRunRegistry (Allocation Run)
open JobsetRegistryRead
section
variable {Scope Trigger Request Binding : Type}
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Rows" => List (Trigger × Run Request Binding)
local notation "State" => Cursor Scope Trigger Request Binding
variable [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] {a : Allocation}

private def scan (a : Allocation) (scope : Scope) (log : List Input) : State × Rows :=
  log.foldl (fun acc cmd => let (reply, next) := register a acc.1 cmd
    (next, if cmd.call.address.1 = scope then record acc.2 cmd.call.address.2 reply else acc.2)) (empty a, [])
public def rows (a : Allocation) (log : List Input) (scope : Scope) : Rows := (scan a scope log).2
private theorem scan_first (a : Allocation) (scope : Scope) (log : List Input) :
    (scan a scope log).1 = recover a log := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih => simp only [scan, recover, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢; rw [ih]
public theorem rows_append (a : Allocation) (log : List Input) (cmd : Input) (scope : Scope) :
    rows a (log ++ [cmd]) scope = if cmd.call.address.1 = scope then
      record (rows a log scope) cmd.call.address.2 (register a (recover a log) cmd).1 else rows a log scope := by
  rw [← scan_first a scope log]; simp [rows, scan]
public theorem rows_prefix {log later : List Input} (a : Allocation) (kept : log <+: later) (scope : Scope) :
    rows a log scope <+: rows a later scope := by
  obtain ⟨tail, rfl⟩ := kept
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail cmd ih =>
    rw [← List.append_assoc, rows_append]; split
    · cases (register a (recover a (log ++ tail)) cmd).1 <;> first | exact ih | exact ih.trans (List.prefix_append _ _)
    · exact ih

public theorem mem_rows {log : List Input} {scope : Scope} {trigger : Trigger} {run : Run Request Binding} :
    (trigger, run) ∈ rows a log scope ↔ (recover a log).history (scope, trigger) = some run := by
  induction log using List.reverseRecOn with
  | nil => simp [rows, scan, recover, empty]
  | append_singleton prior cmd ih =>
    rcases cmd with ⟨⟨⟨s, t⟩, q⟩, b⟩; rw [rows_append, recover_append]
    cases h : (recover a prior).history (s, t) with
    | some r => rw [register_some h]; by_cases eq : r.request = q <;> by_cases sc : s = scope <;> simp [eq, sc, ih, record]
    | none =>
      by_cases room : (recover a prior).next ≤ a.last
      · rw [register_none_le h room]; by_cases sc : s = scope
        · subst s; by_cases same : trigger = t
          · subst trigger; simp [record, ih, Function.update, h, eq_comm]
          · simp [record, ih, Function.update, same]
        · simp [sc, ih, Function.update, Ne.symm sc]
      · rw [register_none_gt h (Nat.lt_of_not_le room)]
        by_cases sc : s = scope <;> simp [sc, ih, record]

private theorem increasing (a : Allocation) (log : List Input) (scope : Scope) :
    (rows a log scope).Pairwise (fun x y => invocation x < invocation y) ∧ (rows a log scope).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction log using List.reverseRecOn with
  | nil => simp [rows, scan]
  | append_singleton prior cmd ih =>
    rcases cmd with ⟨⟨⟨s, t⟩, q⟩, b⟩; rw [rows_append]; split
    · rename_i eq; change s = scope at eq; subst s
      cases absent : (recover a prior).history (scope, t) with
      | some r => rw [register_some absent]; by_cases eq : r.request = q <;> simp [eq, ih, record]
      | none =>
        by_cases room : (recover a prior).next ≤ a.last
        · have number : (recover a prior).next.toUInt64.toNat = (recover a prior).next := Nat.mod_eq_of_lt (room.trans_lt (fits a))
          rw [register_none_le absent room]
          simp only [record, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
          refine ⟨⟨ih.1, fun ⟨tr, run⟩ h => ?_⟩, ih.2, fun ⟨tr, run⟩ h same => ?_⟩
          · simpa only [invocation, number] using (next_number a prior).1 _ _ (mem_rows.mp h)
          · change tr = t at same; subst tr; cases absent.symm.trans (mem_rows.mp h)
        · rw [register_none_gt absent (Nat.lt_of_not_le room)]; simp [record, ih]
    · exact ih
public def snapshot (a : Allocation) (log : List Input) : Snapshot Scope Trigger Request Binding where
  rows := rows a log
  positive := fun _ _ m => (Allocation.bounds a).1.trans_le (Set.mem_Icc.mp (in_assignment (mem_rows.mp m))).1
  ordered scope := (increasing a log scope).1
  unique scope := (increasing a log scope).2
  listing scope := (rows a log scope).toArray
  complete scope := by simp
public theorem point (a : Allocation) (log : List Input) (scope : Scope) (trigger : Trigger) :
    observe (snapshot a log) (.lookup scope trigger) = (recover a log).history (scope, trigger) := by
  apply Option.ext; intro run; rw [lookup_iff]; simp [observe, snapshot, mem_rows]
public theorem accepting_occurrence {Event : Type} (command : Event → Input)
    {order : List Event} {scope : Scope} {trigger : Trigger} {run : Run Request Binding}
    (member : (trigger, run) ∈ rows a (order.map command) scope) :
    ∃ prior event tail, order = prior ++ event :: tail ∧ command event = ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ ∧
      (register a (recover a (prior.map command)) (command event)).1 = .accepted run := by
  induction order using List.reverseRecOn with
  | nil => simp [rows, scan] at member
  | append_singleton prior event ih =>
    have older (h : (trigger, run) ∈ rows a (prior.map command) scope) :
        ∃ front e tail, prior ++ [event] = front ++ e :: tail ∧
          command e = ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ ∧
          (register a (recover a (front.map command)) (command e)).1 = .accepted run := by
      obtain ⟨front, e, tail, split, rest⟩ := ih h; exact ⟨front, e, tail ++ [event], by rw [split]; simp, rest⟩
    rw [List.map_append, List.map_singleton, rows_append] at member; split at member
    case isFalse => exact older member
    rename_i same
    cases answer : (register a (recover a (prior.map command)) (command event)).1 <;>
      rw [answer] at member <;> try exact older member
    rcases List.mem_append.mp member with old | fresh
    · exact older old
    obtain ⟨key, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    refine ⟨prior, event, [], rfl, ?_, answer⟩
    generalize command event = cmd at same key answer ⊢; rcases cmd with ⟨⟨⟨s, t⟩, q⟩, b⟩
    simp only at same key; subst s t; obtain ⟨rfl, rfl⟩ := register_accepted answer; rfl

end
end Hydra.Protocol.JobsetRegistration.AllocationHistory
