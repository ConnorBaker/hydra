module

public import HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.ConcurrentGrants
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.ReservedGrant

/-! Preserve finite grant and release histories without comparing unrelated
assignments or the latest-dispatch index. -/

namespace Hydra.GrantAuthorization

open Completion ReservedGrant ConcurrentGrants

variable {Allocation Context Operation Claimant Claim Work Resource Quantity : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)

/-- Equal policy context and charges by allocation identity throughout the pool,
and equal current entries and grant lookup answers on the tested generations. -/
public structure Matches (scope : Set Key) (s t : S) : Prop where
  /-- Includes all held allocations, even those of other generations. -/
  pool : s.reservation = t.reservation
  /-- The current completion entry includes the assignment stamp. -/
  entries : ∀ k ∈ scope, s.completion.authority k = t.completion.authority k
  /-- Every supplied request must recover the same answer, including absence. -/
  receipts : ∀ k ∈ scope, ∀ op req,
    s.completion.lookupGrantReceipt k op req = t.completion.lookupGrantReceipt k op req

variable {scope : Set Key} {s t : State Allocation Context Operation Claimant Claim Work}

omit [DecidableEq Operation] in
private theorem assign_agrees (agree : Matches scope s t) (call : Call)
    (inside : call.key ∈ scope) :
    let a := s.completion.authority.assign call.key call.request.expected
    let b := t.completion.authority.assign call.key call.request.expected
    a.1 = b.1 ∧ ∀ k ∈ scope, a.2 k = b.2 k := by
  simp only [Authorized.State.assign, agree.entries _ inside]
  split
  · split
    · refine ⟨rfl, fun k hk => ?_⟩
      by_cases same : k = call.key
      · simp [same]
      · simp [same, agree.entries _ hk]
    · exact ⟨rfl, agree.entries⟩
  · exact ⟨rfl, agree.entries⟩

private theorem grant_agrees (agree : Matches scope s t) (call : Call)
    (inside : call.key ∈ scope) :
    let a := s.completion.grant call.key call.operation call.request
    let b := t.completion.grant call.key call.operation call.request
    a.1 = b.1 ∧ ∀ r : Reservation.State Allocation Context,
      Matches scope (⟨r, a.2⟩ : S) ⟨r, b.2⟩ := by
  have seen := agree.receipts _ inside call.operation call.request
  cases h : s.completion.lookupGrantReceipt call.key call.operation call.request with
  | some result =>
    simp only [s.completion.lookupGrantReceipt_agrees_with_replay _ _ _ h,
      t.completion.lookupGrantReceipt_agrees_with_replay _ _ _ (seen.symm.trans h)]
    exact ⟨trivial, fun _ => ⟨rfl, agree.entries, agree.receipts⟩⟩
  | none =>
    have l := (s.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp h
    have r := (t.completion.lookupGrantReceipt_eq_none_iff _ _ _).mp (seen.symm.trans h)
    obtain ⟨stamp, entries⟩ := assign_agrees agree call inside
    simp only [GrantRecovery.State.grant, l, r, GrantRecovery.State.remember, Prod.map, id_eq, stamp]
    refine ⟨trivial, fun _ => ⟨rfl, entries, ?_⟩⟩
    intro k hk op req
    by_cases same : (k, op) = (call.key, call.operation)
    · simp [GrantRecovery.State.lookupGrantReceipt, Hydra.Semantics.WithReceipts.updateKey, same]
    · simp only [GrantRecovery.State.lookupGrantReceipt, Hydra.Semantics.WithReceipts.updateKey,
        same, ↓reduceIte]
      exact agree.receipts _ hk op req

variable [Fintype Resource] [AddCommMonoid Quantity] [LE Quantity] [DecidableLE Quantity]
  (limit : Context → Resource → Quantity)
  (charge : Context → Allocation → Resource → Quantity)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

private theorem reserve_agrees (agree : Matches scope s t) (call : Call)
    (inside : call.key ∈ scope) :
    let a := grant limit charge authorized eligible s call
    let b := grant limit charge authorized eligible t call
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  obtain ⟨reply, next⟩ := grant_agrees agree call inside
  have fresh := iff_of_eq (congrArg (· = none) (agree.receipts _ inside call.operation call.request))
  rw [GrantRecovery.State.lookupGrantReceipt_eq_none_iff,
    GrantRecovery.State.lookupGrantReceipt_eq_none_iff] at fresh
  simp only [grant, State.reserveGrant]
  cases a : s.completion.records (call.key, call.operation) with
  | some record =>
    cases b : t.completion.records (call.key, call.operation) with
    | none => simp [a, b] at fresh
    | some other => exact ⟨congrArg Result.grant reply, agree⟩
  | none =>
    simp only [fresh.mp a, agree.pool]
    split
    · generalize ls : s.completion.grant call.key call.operation call.request = l at *
      generalize rs : t.completion.grant call.key call.operation call.request = r at *
      obtain ⟨lr, lc⟩ := l
      obtain ⟨rr, rc⟩ := r
      change lr = rr at reply
      subst rr
      cases lr with
      | recorded receipt => cases receipt <;> exact ⟨rfl, next _⟩
      | _ => exact ⟨rfl, next _⟩
    · exact ⟨rfl, agree⟩

/-- A grant uses the atomic comparison and reservation. A settlement releases
exactly one allocation, reporting whether it was held. The caller is responsible
for establishing quiescence before a release. -/
@[expose] public def effect (s : S) : Call ⊕ Allocation → (Result ⊕ Bool) × S
  | .inl call => (grant limit charge authorized eligible s call).map Sum.inl id
  | .inr a => (.inr (decide (a ∈ s.reservation.held)),
      step limit charge authorized eligible s (.release {a}))

/-- Restrict grant attempts to the covered generations. Settlement always
addresses the common pool by allocation identity. -/
@[expose] public def covered (scope : Set Key) : Call ⊕ Allocation → Prop
  | .inl call => call.key ∈ scope
  | .inr _ => True

private theorem effect_agrees (agree : Matches scope s t) (action : Call ⊕ Allocation)
    (inside : covered scope action) :
    let a := effect limit charge authorized eligible s action
    let b := effect limit charge authorized eligible t action
    a.1 = b.1 ∧ Matches scope a.2 b.2 := by
  cases action with
  | inl call =>
    obtain ⟨reply, next⟩ := reserve_agrees limit charge authorized eligible agree call inside
    exact ⟨congrArg Sum.inl reply, next⟩
  | inr a =>
    simp only [effect, step, agree.pool]
    exact ⟨trivial, rfl, agree.entries, agree.receipts⟩

local notation "execute" => effect limit charge authorized eligible
local notation "Trace" => List (Invocation (Call ⊕ Allocation) (Result ⊕ Bool))

/-- Each serial explanation keeps its observed replies and matching final
views. Operations selected for execution advance both states even when the
caller received no reply. -/
public theorem order_agrees (agree : Matches scope s t) (order : Trace)
    (inside : ∀ i ∈ order, covered scope i.call) :
    (Agrees execute s order ↔ Agrees execute t order) ∧
    Matches scope (order.foldl (fun u i => (execute u i.call).2) s)
      (order.foldl (fun u i => (execute u i.call).2) t) := by
  induction order generalizing s t with
  | nil => exact ⟨Iff.rfl, agree⟩
  | cons i rest ih =>
    obtain ⟨reply, next⟩ := effect_agrees limit charge authorized eligible agree i.call
      (inside _ List.mem_cons_self)
    obtain ⟨tail, final⟩ := ih next (fun j member => inside _ (List.mem_cons_of_mem _ member))
    refine ⟨?_, final⟩
    simp only [Agrees, reply, tail]

/-- Every finite concurrent history has the same admissibility, preserving
the order witness and the choice of which unanswered calls took effect.
The final test must depend only on the common reservation and scoped reads. -/
public theorem admits_iff (agree : Matches scope s t) (history : Trace)
    (inside : ∀ i ∈ history, covered scope i.call)
    (observed : S → Prop)
    (respects : ∀ a b, Matches scope a b → (observed a ↔ observed b)) :
    Admits execute s history observed ↔ Admits execute t history observed := by
  apply exists_congr
  intro order
  refine and_congr_right fun schedule => ?_
  obtain ⟨agrees, final⟩ := order_agrees limit charge authorized eligible agree order
    (fun i member => inside i (schedule.occurrences.1 member))
  exact and_congr agrees (respects _ _ final)

end Hydra.GrantAuthorization
