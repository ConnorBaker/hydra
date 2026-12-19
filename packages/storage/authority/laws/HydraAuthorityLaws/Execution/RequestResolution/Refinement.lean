module

public import HydraAuthorityLaws.Execution.RequestResolution
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraCompletionApi.EvidencedCompletion
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion

/-! Comparing interpretations of a registered request. Compare the same
attempt, observation and starting authority throughout. Authentication,
provenance, observation classification and binding the original policy to
the generation are separate adapter obligations. -/

namespace Hydra.RequestResolution.Request

open Completion

variable {Principal Intent Claimant Provenance Time Reference Failure : Type*}
  [Preorder Time]

/-- The provider may abstain. Every offered receipt
must match the original interpretation, including refusal by the guard.
A withdrawal may remove only demand the original owner could withdraw. -/
@[expose] public def NoExtra [DecidableEq Claimant] [DecidableEq Reference]
    (provider : Request Principal Intent Time)
    (rules : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (original : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure) : Prop :=
  (∀ key owner active, original.withdraw key owner active ⊆ provider.withdraw key owner active) ∧
  ∀ (attempt : Attempt Claimant Provenance Time) (observed : WorkerObservation Reference Failure)
    (OperationId Descriptor : Type)
    (state : Evidenced.State OperationId Claimant Descriptor Reference),
    (provider.resolve rules attempt observed state).1 = none ∨
      (provider.resolve rules attempt observed state).1 =
        (original.resolve policy attempt observed state).1

/-- Compare positive evidence only where both provider freshness checks
pass. Definitive failure has a separate rule, including before execution. -/
@[expose] public def Restricts (provider : Request Principal Intent Time)
    (rules : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (original : Request Principal Intent Time)
    (policy : Policy Principal Intent Claimant Provenance Time Reference Failure) : Prop :=
  provider.key = original.key ∧ provider.principal = original.principal ∧
  ∀ attempt : Attempt Claimant Provenance Time, attempt.key = provider.key →
    (∀ ref, provider.fresh attempt → rules.acceptsOutput provider attempt ref →
      original.fresh attempt ∧ policy.acceptsOutput original attempt ref) ∧
    (∀ reason, rules.establishesFailure provider attempt reason →
      policy.establishesFailure original attempt reason)

variable {provider middle original : Request Principal Intent Time}
  {rules interim policy : Policy Principal Intent Claimant Provenance Time Reference Failure}

/-- Restricting an already restricted interpretation is safe. -/
public theorem Restricts.trans (first : provider.Restricts rules middle interim)
    (second : middle.Restricts interim original policy) :
    provider.Restricts rules original policy := by
  refine ⟨first.1.trans second.1, first.2.1.trans second.2.1, fun a eq => ?_⟩
  obtain ⟨pos, neg⟩ := first.2.2 a eq
  obtain ⟨out, fail⟩ := second.2.2 a (eq.trans first.1)
  exact ⟨fun r h ok => (pos r h ok).elim (out r), fun r h => fail r (neg r h)⟩

/-- One-sided restriction preserves every withdrawal, including refusal.
This part of the request can therefore be substituted throughout a replay
even though the provider may abstain on a completion. -/
public theorem Restricts.withdraw_eq (h : provider.Restricts rules original policy) :
    provider.withdraw = original.withdraw := by
  obtain ⟨key, owner, _⟩ := h
  funext k p active
  have same : provider.authorizesWithdrawal k p ↔ original.authorizesWithdrawal k p := by
    simp [authorizesWithdrawal, key, owner]
  by_cases allowed : provider.authorizesWithdrawal k p
  · simp [withdraw, allowed, same.mp allowed]
  · simp [withdraw, allowed, mt same.mpr allowed]

variable [DecidableEq Claimant] [DecidableEq Reference]

private theorem receipt_iff (r : Request Principal Intent Time)
    (p : Policy Principal Intent Claimant Provenance Time Reference Failure)
    (a : Attempt Claimant Provenance Time)
    (o : WorkerObservation Reference Failure)
    (s : Evidenced.State Unit Claimant Unit Reference) :
    (r.resolve p a o s).1 ≠ none ↔ r.admits p a o := by
  classical
  by_cases ok : r.admits p a o
  · cases o with
    | unconfirmed => simp [admits] at ok
    | success | failure => simp [resolve, propose, ok, WorkerObservation.proposal]
  · simp [resolve, propose, ok]

private theorem NoExtra.admits (h : provider.NoExtra rules original policy)
    (a : Attempt Claimant Provenance Time) (o : WorkerObservation Reference Failure)
    (ok : provider.admits rules a o) : original.admits policy a o := by
  let s : Evidenced.State Unit Claimant Unit Reference := .empty
  have receipt := (receipt_iff provider rules a o s).mpr ok
  rcases h.2 a o Unit Unit s with missed | eq
  · exact False.elim (receipt missed)
  · rw [eq] at receipt
    exact (receipt_iff original policy a o s).mp receipt

/-- Comparing withdrawals and optional receipts suffices to recover the
authority and the evidence tests. A probe on an empty history distinguishes
abstention from an attempted but refused commit. -/
public theorem noExtra_iff :
    provider.NoExtra rules original policy ↔ provider.Restricts rules original policy := by
  constructor
  · intro h
    have owner : original.authorizesWithdrawal provider.key provider.principal := by
      by_contra denied
      have inc := h.1 provider.key provider.principal {provider.key}
      rw [withdrawal_without_authority _ _ _ _ denied] at inc
      have mem := inc (Set.mem_singleton provider.key)
      simp [withdraw, authorizesWithdrawal] at mem
    refine ⟨owner.1, owner.2, fun a eq => ⟨?_, ?_⟩⟩
    · intro r fresh ok
      exact (h.admits a (.success r) ⟨eq, fresh, ok⟩).2
    · intro f ok
      exact (h.admits a (.failure f) ⟨eq, ok⟩).2
  · intro h
    constructor
    · intro key owner active
      rw [h.withdraw_eq]
    · intro a o op desc state
      by_cases ok : provider.admits rules a o
      · have yes : original.admits policy a o := by
          obtain ⟨pos, neg⟩ := h.2.2 a ok.1
          refine ⟨ok.1.trans h.1, ?_⟩
          cases o with
          | success r => exact pos r ok.2.1 ok.2.2
          | failure f => exact neg f ok.2
          | unconfirmed => exact ok.2
        exact Or.inr (by simp [resolve, propose, ok, yes])
      · exact Or.inl (by simp [resolve, propose, ok])

/-- Agreement both ways preserves the full transition for every choice of
operation and descriptor. Thus the next comparison can again start from a
common authority. A one-sided restriction can leave a request pending. -/
public theorem resolve_eq_of_mutual {OperationId Descriptor : Type*}
    (forward : provider.NoExtra rules original policy)
    (back : original.NoExtra policy provider rules)
    (a : Attempt Claimant Provenance Time) (o : WorkerObservation Reference Failure)
    (state : Evidenced.State OperationId Claimant Descriptor Reference) :
    provider.resolve rules a o state = original.resolve policy a o state := by
  by_cases yes : provider.admits rules a o
  · simp [resolve, propose, yes, forward.admits a o yes]
  · simp [resolve, propose, yes, mt (back.admits a o) yes]

/-- The same current claimant and assignment can authorize an answer
under a relaxed start cutoff. Changing the owner under the same key
also changes which withdrawal removes the reason for work. -/
public theorem same_grant_changes_decision :
    let k : Key := ⟨0,0⟩
    let original : Request Bool Unit Nat := ⟨k, false, (), some 2, some 2⟩
    let provider : Request Bool Unit Nat :=
      { original with principal := true, startNotBefore := none }
    let initial : Evidenced.State Unit Unit Unit Bool := .empty
    let s := ((initial.reserve k).grant k () ⟨(), none, ()⟩).2
    let a : Attempt Unit Unit Nat := ⟨k, (), 0, (), 2, some 1⟩
    let rules : Policy Bool Unit Unit Unit Nat Bool Unit :=
      ⟨fun _ _ ref => ref = true, fun _ _ _ => False⟩
    let accepted := provider.resolve rules a (.success true) s
    original.withdraw k true {k} = {k} ∧ provider.withdraw k true {k} = ∅ ∧
      original.resolve rules a (.success true) s = (none, s) ∧ s.read k = .pending ∧
      accepted.1 = some .committed ∧ accepted.2.read k = .terminal (.succeeded true) := by
  intro k original provider initial s a rules
  have yes : provider.admits rules a (.success true) := by
    simp [admits, fresh, provider, original, a, rules]
  have no : ¬ original.admits rules a (.success true) := by
    simp [admits, fresh, original, a]
  simp only [resolve, propose, yes, no, ↓reduceIte]
  refine ⟨?_, ?_, trivial, rfl, rfl, rfl⟩ <;>
    simp [withdraw, authorizesWithdrawal, original, provider]

/-- Comparing one call at a common prestate does not suffice across a
sequence. Abstaining on a failure permits a later success that conflicts
with the original decision. No assumption about consistent reports is made. -/
public theorem abstention_changes_history :
    let req : Request Unit Unit Nat := ⟨⟨1,0⟩, (), (), none, none⟩
    let original : Policy Unit Unit Unit Unit Nat Bool Unit :=
      ⟨fun _ _ _ => True, fun _ _ _ => True⟩
    let strict := { original with establishesFailure := fun _ _ _ => False }
    let a : Attempt Unit Unit Nat := ⟨req.key, (), 0, (), 10, none⟩
    let initial : Evidenced.State Unit Unit Unit Bool := .empty
    let s := ((initial.reserve req.key).grant req.key () ⟨(), none, ()⟩).2
    let fail := fun p => req.resolve p a (.failure ()) s
    let next := fun p => req.resolve p a (.success true) (fail p).2
    req.NoExtra strict req original ∧
      (fail original).1 = some .committed ∧ (fail strict).1 = none ∧
      (next strict).1 = some .committed ∧ (next original).1 = some .conflict ∧
      (next strict).2.read req.key = .terminal (.succeeded true) ∧
      (next original).2.read req.key = .terminal .failed := by
  intro req original strict a initial s fail next
  rw [noExtra_iff]
  simp [next, fail, resolve, propose, admits, fresh, Restricts,
    original, strict, a, req, WorkerObservation.proposal]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Hydra.RequestResolution.Request
