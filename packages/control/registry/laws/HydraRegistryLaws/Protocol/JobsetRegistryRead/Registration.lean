module

public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
public import HydraRegistryLaws.Protocol.JobsetRegistration
public import HydraAuthority.AuthorityPromotion
import all HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraRegistryLaws.Protocol.JobsetRegistration
import all HydraRegistryApi.JobsetRunRegistry
import HydraSemantics.KeysetScan
import all HydraAuthority.AuthorityPromotion
import Mathlib.Logic.Function.Basic

/-! Connect one logical registration scope to its read observations.
The protection watermark concerns accepted rows in registration order.
Other scopes need no common snapshot, allocation sequence or promotion.
An adapter must establish the commit, its protection and the applied read
cut independently. A transport error does not establish any of them. -/

namespace Hydra.Protocol.JobsetRegistryRead

open Hydra.Controller.JobsetRunRegistry
open Hydra.Semantics
open Hydra.Evaluator.Journal (Attempt)
open JobsetRegistration

variable {Scope Trigger Request Binding : Type}
local notation "Entry" => Trigger × Run Request Binding
local notation "View" => Snapshot Scope Trigger Request Binding
local notation "Writer" => Authority Trigger Request Binding Attempt

/-- The authority at one scope holds exactly the given bindings.
This relation forgets order and repeated copies of the same row.
The read snapshot separately enforces order and trigger uniqueness. -/
public def Represents (authority : Writer) (rows : List Entry) : Prop :=
  ∀ trigger run, authority.history trigger = some run ↔ (trigger, run) ∈ rows

/-- Replays, conflicts and exhaustion leave the traversal unchanged. -/
public def record (rows : List Entry) (trigger : Trigger) :
    Registration Request Binding → List Entry
  | .accepted run => rows ++ [(trigger, run)]
  | _ => rows

variable [DecidableEq Trigger]

/-- Pointwise agreement at one scope suffices to recover the exact
binding map independently of the inventory presentation order. -/
public theorem represents_iff (authority : Writer) (view : View) (scope : Scope) :
    Represents authority (view.rows scope) ↔
      ∀ trigger, authority.history trigger = observe view (.lookup scope trigger) := by
  have listed (trigger : Trigger) (run : Run Request Binding) :
      observe view (.lookup scope trigger) = some run ↔ (trigger, run) ∈ view.rows scope := by
    rw [lookup_iff, observe, ← (view.complete scope).mem_iff]
    simp
  constructor
  · intro rep trigger
    exact Option.ext fun run => (rep trigger run).trans (listed trigger run).symm
  · intro exactRows trigger run
    rw [exactRows, listed]

variable [DecidableEq Request]

/-- The reference registration transition extends the represented map
exactly by the accepted row. Invocation order is an allocator obligation. -/
public theorem perform_rows {authority : Writer} {rows : List Entry}
    (rep : Represents authority rows) (call : Call Trigger Request) :
    Represents (authority.perform call).2 (record rows call.address (authority.perform call).1) := by
  unfold Represents at rep
  unfold Authority.perform
  split
  · split <;> exact rep
  · rename_i absent
    split
    · intro trigger run
      by_cases same : trigger = call.address
      · subst trigger
        simp [Function.update, record, ← rep, absent, eq_comm]
      · simp [Function.update, record, same, ← rep]
    · exact rep

/-- The exclusive cursor after a scope's current last registration. -/
public def cursor (rows : List Entry) : UInt64 :=
  (rows.getLast?.map (fun row => row.2.attempt.invocation)).getD 0

omit [DecidableEq Request] in
/-- A one-row page after a retained cut exposes the next registration,
even when additional registrations have already followed it. -/
public theorem next_after_prefix (view : View) (scope : Scope) (rows : List Entry)
    (row : Entry) (retained : rows ++ [row] <+: view.rows scope) :
    observe view (.page scope (cursor rows) 1) = #[row] := by
  obtain ⟨tail, split⟩ := retained
  rw [List.append_assoc, List.singleton_append] at split
  have ordered := view.ordered scope
  rw [← split] at ordered
  obtain ⟨sorted, _, cross⟩ := List.pairwise_append.mp ordered
  have bounds : (∀ earlier ∈ rows, invocation earlier ≤ (cursor rows).toNat) ∧
      (cursor rows).toNat < invocation row := by
    cases last : rows.getLast? with
    | none =>
      have pos := view.positive scope row (by rw [← split]; simp)
      obtain rfl := List.getLast?_eq_none_iff.mp last
      exact ⟨by simp, pos⟩
    | some cut =>
      have lt := cross cut (List.mem_of_getLast? last) row (by simp)
      have key : (cursor rows).toNat = invocation cut := by simp [cursor, last, invocation]
      rw [key]
      refine ⟨?_, lt⟩
      obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.mp last
      rw [eq] at sorted ⊢
      intro earlier mem
      rcases List.mem_append.mp mem with h | h
      · exact Nat.le_of_lt ((List.pairwise_append.mp sorted).2.2 earlier h cut (by simp))
      · exact (List.mem_singleton.mp h) ▸ le_refl _
  have skipped : KeysetScan.pending invocation (cursor rows).toNat rows = [] :=
    List.filter_eq_nil_iff.mpr fun earlier mem h =>
      Nat.not_lt_of_ge (bounds.1 earlier mem) (of_decide_eq_true h)
  unfold KeysetScan.pending at skipped
  simp [observe, KeysetScan.page, KeysetScan.pending, ← split, List.filter_append, skipped,
    bounds.2]

/-- Protect the registration before depending on it, even when its
acknowledgement is lost. A later applied snapshot may lag the writer.
It recovers the exact registration immediately after the prior cursor
and by trigger, and the replacement can replay the original receipt.
The binding comes from the reference allocator. The adapter must relate
that choice to the candidate supplied on the fresh call. -/
public theorem protected_registration_read
    (before replacement : Writer) (call : Call Trigger Request) (binding : Binding)
    (attempt : Attempt) (rows : List Entry) (view : View) (scope : Scope)
    {start finish : AuthorityPromotion.State Entry} {epoch : Nat}
    (initial : Represents before rows)
    (fresh : before.history call.address = none)
    (allocated : before.allocate before.history call = some (binding, attempt))
    (protectedRows : record rows call.address (before.perform call).1 <+: start.protectedLog)
    (steps : Relation.ReflTransGen AuthorityPromotion.State.Step start finish)
    (served : finish.CanServe epoch (view.rows scope))
    (active : Represents replacement finish.writer.observation) :
    let run : Run Request Binding := ⟨call.submission, binding, attempt⟩
    observe view (.lookup scope call.address) = some run ∧
    (call.address, run) ∈ observe view (.inventory scope) ∧
    observe view (.page scope (cursor rows) 1) = #[(call.address, run)] ∧
    replacement.perform call = (.replayed run, replacement) ∧
    ∃ events : List (Option (AuthorityCall.Event (Call Trigger Request) (Registration Request Binding))),
      events.filterMap id = [.call call, .cut call, .call call, .response call (.replayed run)] ∧
      (AuthorityCall.network Authority.perform call Preserves).MTr
        (before, .ready) events (replacement, .answered (.replayed run)) := by
  let run : Run Request Binding := ⟨call.submission, binding, attempt⟩
  have seen := protectedRows.trans (AuthorityPromotion.State.served_prefix_of_steps steps served)
  have preserved : Preserves (before.perform call).2 replacement := by
    intro trigger r known
    exact (active trigger r).mpr ((seen.trans served.2.2).subset
      ((perform_rows initial call trigger r).mp known))
  have prefixRows : rows ++ [(call.address, run)] <+: view.rows scope := by
    simpa [Authority.perform, fresh, allocated, record, run] using seen
  have listed : (call.address, run) ∈ observe view (.inventory scope) := by
    rw [observe, ← Array.mem_toList_iff, (view.complete scope).mem_iff]
    exact prefixRows.subset (by simp)
  exact ⟨(lookup_iff _ _ _ _).mpr listed, listed, next_after_prefix _ _ _ _ prefixRows,
    lost_reply_replayed before replacement call binding attempt fresh allocated preserved⟩

/-- A fresh allocation behind the retained cursor can preserve every
binding and the latest row. Both snapshots are individually ordered, but
traversal from the earlier cut misses the newly discoverable trigger. -/
public theorem backfill_behind_cursor :
    ∃ (earlier later : Snapshot Unit Bool Unit Unit)
      (before : Authority Bool Unit Unit Attempt) (added : Run Unit Unit),
      let call : Call Bool Unit := ⟨true, ()⟩
      let after := (before.perform call).2
      Represents before (earlier.rows ()) ∧ Represents after (later.rows ()) ∧
      (before.perform call).1 = .accepted added ∧ Preserves before after ∧
      observe earlier (.lookup () true) = none ∧ observe later (.lookup () true) = some added ∧
      observe earlier (.latest ()) = observe later (.latest ()) ∧
      added.attempt.invocation < cursor (earlier.rows ()) ∧
      observe later (.page () (cursor (earlier.rows ())) 1) = #[] ∧
      ¬ earlier.rows () <+: later.rows () := by
  let old : Run Unit Unit := ⟨(), (), ⟨3, 0⟩⟩
  let added : Run Unit Unit := ⟨(), (), ⟨2, 0⟩⟩
  let earlier : Snapshot Unit Bool Unit Unit := {
    rows := fun _ => [(false, old)]
    positive := by
      intro _ row h
      obtain rfl := List.mem_singleton.mp h
      exact Nat.zero_lt_succ _
    ordered := fun _ => by simp
    unique := fun _ => by simp
    listing := fun _ => #[(false, old)]
    complete := fun _ => List.Perm.refl _
  }
  let later : Snapshot Unit Bool Unit Unit := {
    rows := fun _ => [(true, added), (false, old)]
    positive := by
      intro _ row h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.zero_lt_succ _
      · obtain rfl := List.mem_singleton.mp h
        exact Nat.zero_lt_succ _
    ordered := fun _ => by simp [invocation, old, added]
    unique := fun _ => by simp
    listing := fun _ => #[(true, added), (false, old)]
    complete := fun _ => List.Perm.refl _
  }
  let before : Authority Bool Unit Unit Attempt :=
    ⟨fun t => if t then none else some old, fun _ _ => some ((), added.attempt)⟩
  refine ⟨earlier, later, before, added, ?_, ?_, rfl, ?_, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · apply (represents_iff before earlier ()).mpr
    intro t
    cases t <;> rfl
  · apply (represents_iff _ later ()).mpr
    intro t
    cases t <;> rfl
  · intro t r h
    cases t
    · exact h
    · contradiction
  · exact Nat.lt_succ_self 2
  · rintro ⟨tail, eq⟩
    cases eq

end Hydra.Protocol.JobsetRegistryRead
