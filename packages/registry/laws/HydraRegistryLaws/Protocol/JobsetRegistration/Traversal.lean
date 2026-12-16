module

public import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
public import HydraRegistryLaws.Protocol.JobsetRegistryRead.Registration
import all HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import all HydraRegistryLaws.Protocol.JobsetRegistration.Service
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryLaws.Protocol.JobsetRegistryRead.Registration
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraRegistry.JobsetRunRegistry.Allocation
import Mathlib.Logic.Function.Basic

/-! Derive every scope's registration order from one sequence of owner
commands. A replay, refused call or successful call in another scope
leaves the scoped sequence unchanged, even if the owner cursor advances. -/

namespace Hydra.Protocol.JobsetRegistration.AllocationHistory

open Hydra.Controller.JobsetRunRegistry (Allocation Run)
open JobsetRegistryRead

variable {Scope Trigger Request Binding : Type}
local notation "Input" => Service.Command (Scope × Trigger) Request Binding
local notation "Rows" => List (Trigger × Run Request Binding)
local notation "State" => Cursor Scope Trigger Request Binding
variable [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request]
  {a : Allocation}

private def scan (a : Allocation) (scope : Scope) (log : List Input) : State × Rows :=
  log.foldl (fun acc cmd =>
    let (reply, next) := register a acc.1 cmd
    (next, if cmd.call.address.1 = scope then record acc.2 cmd.call.address.2 reply else acc.2))
    (empty a, [])

/-- Only fresh acceptances in the selected scope appear, in commit order. -/
public def rows (a : Allocation) (log : List Input) (scope : Scope) : Rows :=
  (scan a scope log).2

private theorem scan_first (a : Allocation) (scope : Scope) (log : List Input) :
    (scan a scope log).1 = recover a log := by
  induction log using List.reverseRecOn with
  | nil => rfl
  | append_singleton prior cmd ih =>
    simp only [scan, recover, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

public theorem rows_append (a : Allocation) (log : List Input) (cmd : Input) (scope : Scope) :
    rows a (log ++ [cmd]) scope =
      if cmd.call.address.1 = scope then
        record (rows a log scope) cmd.call.address.2 (register a (recover a log) cmd).1
      else rows a log scope := by
  rw [← scan_first a scope log]
  simp [rows, scan]

/-- Every later owner prefix extends the earlier traversal without backfill. -/
public theorem rows_prefix {log later : List Input} (a : Allocation) (kept : log <+: later) (scope : Scope) :
    rows a log scope <+: rows a later scope := by
  obtain ⟨tail, rfl⟩ := kept
  induction tail using List.reverseRecOn with
  | nil => simp
  | append_singleton tail cmd ih =>
    rw [← List.append_assoc, rows_append]
    split
    · cases (register a (recover a (log ++ tail)) cmd).1 <;> try exact ih
      exact ih.trans (List.prefix_append _ _)
    · exact ih

/-- The complete traversal and the recovered lookup map encode the same
immutable scoped runs at every owner prefix. -/
public theorem mem_rows {log : List Input} {scope : Scope} {trigger : Trigger} {run : Run Request Binding} :
    (trigger, run) ∈ rows a log scope ↔
      (recover a log).history (scope, trigger) = some run := by
  induction log using List.reverseRecOn with
  | nil => simp [rows, scan, recover, empty]
  | append_singleton prior cmd ih =>
    obtain ⟨⟨⟨s, t⟩, q⟩, b⟩ := cmd
    rw [rows_append, show recover a (prior ++ [_]) =
      (register a (recover a prior) (⟨⟨(s, t), q⟩, b⟩ : Input)).2 by simp [recover, List.foldl_append]]
    by_cases sc : s = scope
    · subst s
      simp [register, Service.perform, Authority.perform, registry]
      split
      · split <;> exact ih
      · rename_i miss
        split
        · by_cases same : trigger = t
          · subst trigger
            simp [record, ih, miss, eq_comm]
          · simp [record, ih, Function.update, same]
        · exact ih
    · simp [sc, register, Service.perform, Authority.perform, registry]
      split
      · split <;> exact ih
      · split <;> simp [Function.update, Ne.symm sc, ih]

private theorem increasing (a : Allocation) (log : List Input) (scope : Scope) :
    (rows a log scope).Pairwise (fun x y => invocation x < invocation y) ∧
    (rows a log scope).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction log using List.reverseRecOn with
  | nil => simp [rows, scan]
  | append_singleton prior cmd ih =>
    obtain ⟨⟨⟨s, t⟩, q⟩, b⟩ := cmd
    rw [rows_append]
    split
    case isFalse => exact ih
    rename_i eq
    change s = scope at eq
    subst s
    simp only [register, Service.perform, Authority.perform, registry]
    split
    · split <;> exact ih
    · rename_i absent
      by_cases room : (recover a prior).next ≤ a.last
      case neg => simpa [room, record] using ih
      simp only [room, ite_true, Option.map_some]
      have fitsNext := room.trans_lt (fits a)
      have number : (recover a prior).next.toUInt64.toNat = (recover a prior).next :=
        Nat.mod_eq_of_lt fitsNext
      simp only [record, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
        forall_eq, true_and, ih.1, ih.2]
      constructor
      · rintro ⟨trigger, run⟩ found
        simpa only [invocation, number] using (next_number a prior).1 _ _ (mem_rows.mp found)
      · rintro ⟨trigger, run⟩ found same
        change trigger = t at same
        subst trigger
        cases absent.symm.trans (mem_rows.mp found)

omit [DecidableEq Scope] [DecidableEq Trigger] [DecidableEq Request] in
private theorem positive (a : Allocation) : 0 < a.first := by
  obtain ⟨owner, ranges, ok⟩ := a.checked
  unfold Hydra.Controller.JobsetRunRegistry.checkedFields at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i checked
  split at ok
  · contradiction
  rename_i selected found
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some found)
  simp at checked
  have bounds := checked i h
  have eq := Except.ok.inj ok
  simp only [Prod.mk.injEq] at eq
  omega

/-- One owner cut determines a valid observation in every scope.
Inventory can subsequently permute its presentation. -/
public def snapshot (a : Allocation) (log : List Input) :
    Snapshot Scope Trigger Request Binding where
  rows := rows a log
  positive := by
    rintro scope ⟨trigger, run⟩ member
    exact (positive a).trans_le (Set.mem_Icc.mp (in_assignment (mem_rows.mp member))).1
  ordered scope := (increasing a log scope).1
  unique scope := (increasing a log scope).2
  listing scope := (rows a log scope).toArray
  complete scope := by simp

/-- Every point observation at the cut is exactly the retained binding. -/
public theorem point (a : Allocation) (log : List Input) (scope : Scope) (trigger : Trigger) :
    observe (snapshot a log) (.lookup scope trigger) = (recover a log).history (scope, trigger) := by
  apply Option.ext
  intro run
  rw [lookup_iff]
  simp [observe, snapshot, mem_rows]

/-- Pick the precise fresh occurrence, rather than an arbitrary call with
the same arguments. A retry in this order cannot stand in for the first
acceptance even when the winner's reply was lost. -/
public theorem accepting_occurrence {Event : Type} (command : Event → Input)
    {order : List Event} {scope : Scope} {trigger : Trigger} {run : Run Request Binding}
    (member : (trigger, run) ∈ rows a (order.map command) scope) :
    ∃ prior event tail, order = prior ++ event :: tail ∧
      command event = ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ ∧
      (register a (recover a (prior.map command)) (command event)).1 = .accepted run := by
  induction order using List.reverseRecOn with
  | nil => simp [rows, scan] at member
  | append_singleton prior event ih =>
    have older (h : (trigger, run) ∈ rows a (prior.map command) scope) :
        ∃ front e tail, prior ++ [event] = front ++ e :: tail ∧
          command e = ⟨⟨(scope, trigger), run.request⟩, run.binding⟩ ∧
          (register a (recover a (front.map command)) (command e)).1 = .accepted run := by
      obtain ⟨front, e, tail, split, rest⟩ := ih h
      exact ⟨front, e, tail ++ [event], by rw [split]; simp, rest⟩
    rw [List.map_append, List.map_singleton, rows_append] at member
    split at member
    case isFalse => exact older member
    rename_i same
    cases answer : (register a (recover a (prior.map command)) (command event)).1 <;>
      rw [answer] at member <;> try exact older member
    rcases List.mem_append.mp member with old | fresh
    · exact older old
    obtain ⟨key, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    refine ⟨prior, event, [], rfl, ?_, answer⟩
    generalize command event = cmd at same key answer ⊢
    obtain ⟨⟨⟨s, t⟩, q⟩, b⟩ := cmd
    simp only at same key
    subst s t
    simp [register, Service.perform, Authority.perform, registry] at answer
    split at answer <;> split at answer <;> simp_all
    subst run
    simp_all

end Hydra.Protocol.JobsetRegistration.AllocationHistory
