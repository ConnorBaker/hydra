module

public import HydraAuthority.SharedAdmission
public import HydraAuthorityLaws.Execution.StandingObligation
public import HydraSemantics.TwoStageLedger
public import HydraEvaluationLaws.Execution.CausalAdmission
public import HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Capacity
import all HydraAuthority.SharedAdmission
import all HydraAuthority.WorkerExecution
import all HydraAuthorityLaws.Execution.StandingObligation
import all HydraEvaluationLaws.Execution.CausalAdmission
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraCompletionApi.ReservedGrant

/-! Check the finite roster against a standing-obligation cut, then use
the existing charged authority to admit one execution on behalf of its
remaining subscribers. -/

namespace Hydra.SharedAdmission.Ledger

open Completion StandingObligation GrantProposal WorkerExecution
open Hydra.Semantics

variable {P O I W D : Type} (ledger : Ledger P O I W D)

/-- Registration checks every field of the prepared call. -/
public theorem registered [DecidableEq I] [DecidableEq W] [DecidableEq D]
    {call : Call I W D} {entries : List (Subscriber P O × Call I W D)}
    (ok : register call entries = some ledger) :
    ledger.execution = call ∧ ledger.members = entries.map Prod.fst ∧
    ledger.withdrawn = [] ∧ ∀ pair ∈ entries, pair.2 = call := by
  simp only [register] at ok; split at ok
  · rename_i h; cases ok; exact ⟨rfl, rfl, rfl, by simpa using h.2.2.2.2⟩
  · contradiction

variable [DecidableEq O] (receipts : List (Key × O))

/-- Under that correspondence, pending revocation requires both
permission and absence of any live reason at the effect. -/
public theorem revoke_iff {Work : Type} {policy : Policy O Work}
    {journal : TwoStageLedger.Journal (Key × O)} {now : Nat} {work : Work}
    (exactCut : ∀ r, r ∈ ledger.reasons receipts ↔
      r ∈ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work)
    (interrupt : Bool) :
    (ledger.check receipts interrupt).2 = .quiescent ↔
      interrupt = true ∧ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work = ∅ := by
  have empty : ledger.reasons receipts = [] ↔
      liveReasons policy journal now {k | k ∉ ledger.withdrawn} work = ∅ := by
    rw [List.eq_nil_iff_forall_not_mem, Set.eq_empty_iff_forall_notMem]; simp only [exactCut]
  unfold check; split <;> cases interrupt <;> simp_all [Phase.advance]

/-- One authenticated withdrawal removes exactly that generation's
reasons, even on replay. A surviving occurrence keeps the original call. -/
public theorem withdraw_iff [DecidableEq P] (s : Subscriber P O) (member : s ∈ ledger.members)
    (r : Key × O) :
    r ∈ (ledger.withdraw s.key s.owner).reasons receipts ↔
      r ∈ ledger.reasons receipts ∧ r.1 ≠ s.key := by
  have own : (ledger.members.any fun m => decide (m.key = s.key ∧ m.owner = s.owner)) = true :=
    List.any_eq_true.mpr ⟨s, member, by simp⟩
  unfold withdraw; split
  · simp [reasons, and_assoc, and_comm]
  · rename_i gone; simp only [reasons, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨h, fun eq => gone ⟨eq ▸ h.2.1, own⟩⟩, And.left⟩

omit [DecidableEq O] in
/-- Without a matching authenticated owner and generation the ledger
stays unchanged. -/
public theorem refused [DecidableEq P] (key : Key) (owner : P)
    (unknown : ∀ s ∈ ledger.members, ¬ (s.key = key ∧ s.owner = owner)) :
    ledger.withdraw key owner = ledger := by
  unfold withdraw; split
  · rename_i h; obtain ⟨s, m, ok⟩ := List.any_eq_true.mp h.2; exact (unknown s m (of_decide_eq_true ok)).elim
  · rfl

open CausalAdmission

variable {R : Type} [Fintype R]
  (group : Ledger P O Nat Nat (ReservedGrant.Placement Attempt Work Work))

/-- One authority comparison. A candidate from an earlier check cannot
bypass the current demand check or change the bound execution. -/
@[expose] public def compareGrant (s : Scope R) (c : Candidate) :
    Option (ReservedGrant.Result × Scope R) :=
  if (group.check receipts false).1 = some c.call then some (submit s c) else none

/-- A stale offer cannot enter admission after withdrawal of the last
reason, nor can it substitute another call. -/
public theorem suppressed (s : Scope R) (c : Candidate)
    (stale : group.reasons receipts = [] ∨ group.execution ≠ c.call) :
    group.compareGrant receipts s c = none := by
  unfold compareGrant check; split <;> simp_all

/-- A live sibling after withdrawal keeps a pending launch and the
original grant. Losing that grant reply and submitting again returns the
same receipt with exactly the same state, including all competing holds. -/
public theorem survivor [DecidableEq P]
    {s : Scope R} {c : Candidate} (bound : group.execution = c.call)
    (a : Subscriber P O) (member : a ∈ group.members) (b : Key × O)
    (other : b.1 ≠ a.key) (live : b ∈ group.reasons receipts) (ready : Ready s c) :
    let remaining := group.withdraw a.key a.owner
    let granted := (submit s c).2
    b ∈ remaining.reasons receipts ∧ remaining.check receipts true = (some c.call, .pending) ∧
      remaining.compareGrant receipts s c = some (.grant (.recorded (.granted 0)), granted) ∧
      granted.reservation.held = insert (c.key, 0) s.reservation.held ∧
      remaining.compareGrant receipts granted c = some (.grant (.recorded (.granted 0)), granted) := by
  intro remaining granted
  have kept := (group.withdraw_iff receipts a member b).mpr ⟨live, other⟩
  have retry (flag : Bool) : remaining.check receipts flag = (some c.call, .pending) := by
    rw [check, ite_eq_right (List.ne_nil_of_mem kept), show remaining.execution = c.call by unfold remaining withdraw; split <;> exact bound]
  obtain ⟨ok, installed, held, _⟩ := admit ready
  refine ⟨kept, retry true, by simp [compareGrant, retry]; exact Prod.ext ok rfl, held, ?_⟩
  simp only [compareGrant, retry, ↓reduceIte, Option.some.injEq]
  exact granted.replay Context.limit Context.charge authorize eligible c.key c.operation c.call.request (.granted 0) installed.1

section Interruption

/-- The key and dispatch of the closed group's initial assignment. A
matching handle alone does not establish a grant or permission to stop. -/
@[expose] public def binding : Key × GrantRecovery.Dispatch I W D :=
  (ledger.execution.key, ⟨ledger.execution.operation, ledger.execution.request.claimant,
    0, ledger.execution.request.descriptor⟩)

variable [DecidableEq I] [DecidableEq W] [DecidableEq D]

/-- Recheck the exact binding, current reasons and separate permission to
interrupt at the effect. The authority supplies the phase and protects
this comparison against concurrent changes. No charge is released. -/
@[expose] public def interrupt (observed : Key × GrantRecovery.Dispatch I W D)
    (allowed : Bool) (phase : Phase) : Phase :=
  if observed = ledger.binding ∧ allowed ∧ ledger.reasons receipts = []
    then phase.advance (.revoke : Event Unit)
    else phase

/-- Across all phases, a permitted interruption test agrees with the
independently authorized active set exactly when both tests agree on
emptiness at the effect. This comparison does not cover later changes. -/
public theorem interrupt_iff {Work : Type} (policy : Policy O Work)
    (journal : TwoStageLedger.Journal (Key × O)) (now : Nat) (active : Set Key) (work : Work)
    (allowed : Bool) :
    (∀ phase, ledger.interrupt receipts ledger.binding allowed phase =
      reconcile (allowed = true) (owing policy journal now) active work phase) ↔
    (allowed = true → (ledger.reasons receipts = [] ↔
      liveReasons policy journal now active work = ∅)) := by
  have absent : work ∉ (owing policy journal now).image active ↔ liveReasons policy journal now active work = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact ⟨fun h ⟨k, o⟩ ⟨l, d⟩ => h ⟨k, l, o, d⟩, fun h ⟨k, l, o, d⟩ => h (k, o) ⟨l, d⟩⟩
  simp only [interrupt, reconcile, absent, true_and]
  cases allowed
  · simp
  · exact ⟨fun same => by specialize same .pending; split at same <;> split at same <;> simp_all [Phase.advance],
      fun eq phase => by simp only [eq]⟩

end Interruption

section Withdrawals

open RequestResolution (Request)

variable {Intent Time : Type*} [DecidableEq P] [DecidableEq I] [DecidableEq W] [DecidableEq D]

end Withdrawals

section SubscriberReplay

variable [DecidableEq P]

/-- At a fixed cut of recorded occurrences, distinguish an authenticated
withdrawal attempt from a verified receipt for one particular occurrence. -/
public inductive Change (P O : Type) where
  /-- Ask to remove demand for one generation under its recorded owner. -/
  | withdraw (key : Key) (principal : P)
  /-- Present evidence of the required effect for this generation and occurrence. -/
  | acknowledge (key : Key) (occurrence : O)

/-- Withdrawal changes demand but supplies no receipt. Only a known
occurrence can enter the delivery journal's acknowledgements. -/
@[expose] public def applyChange
    (state : Ledger P O I W D × TwoStageLedger.Journal (Key × O)) (change : Change P O) :
    Ledger P O I W D × TwoStageLedger.Journal (Key × O) :=
  match change with
  | .withdraw key principal => (state.1.withdraw key principal, state.2)
  | .acknowledge key occurrence => (state.1, state.2.acknowledge {(key, occurrence)})

variable (journal : TwoStageLedger.Journal (Key × O)) (changes : List (Change P O))
    (a : Subscriber P O) (member : a ∈ ledger.members)
    (known : (a.key, a.occurrence) ∈ journal.occurred)

/-- Every registered generation was withdrawn by its owner or paid for
its own occurrence, either previously or in this replay. -/
public def Discharged : Prop :=
  ∀ m ∈ ledger.members, m.key ∈ ledger.withdrawn ∨ .withdraw m.key m.owner ∈ changes ∨
    (m.key, m.occurrence) ∈ journal.acknowledged ∨ .acknowledge m.key m.occurrence ∈ changes

variable [DecidableEq I] [DecidableEq W] [DecidableEq D]

end SubscriberReplay

end Hydra.SharedAdmission.Ledger
