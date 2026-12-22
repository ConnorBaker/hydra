module

public import HydraEvaluationLaws.Execution.SharedAdmission

/-! System-level shared-work cancellation laws composing closed shared
admission rosters, authenticated owner withdrawal, live-sibling survival,
interruption-permission checks, and standing-obligation retirement safety. -/

namespace Hydra.SystemLaws.Queue.SharedWorkCancellation

open Hydra.Completion
open Hydra.GrantProposal
open Hydra.SharedAdmission
open Hydra.SharedAdmission.Ledger
open Hydra.StandingObligation
open Hydra.WorkerExecution
open Hydra.Semantics

section LedgerChecks

variable {P O I W D Work : Type}
  [DecidableEq P] [DecidableEq O] [DecidableEq I] [DecidableEq W] [DecidableEq D]

/-- Closed roster registration fixes the immutable execution call and member
list, while unauthenticated withdrawals leave the ledger and all live reasons
unchanged, and revoking requires both explicit interruption permission and zero
remaining live reasons at the effect cut. -/
public theorem authenticated_revocation_guard
    {ledger : Ledger P O I W D} {call : Call I W D}
    {entries : List (Subscriber P O × Call I W D)}
    (reg : register call entries = some ledger)
    (receipts : List (Key × O))
    (key : Key) (impostor : P)
    (unauthorized : ∀ s ∈ ledger.members, ¬ (s.key = key ∧ s.owner = impostor))
    {policy : Policy O Work} {journal : TwoStageLedger.Journal (Key × O)}
    {now : Nat} {work : Work}
    (exactCut : ∀ r, r ∈ ledger.reasons receipts ↔
      r ∈ liveReasons policy journal now {k | k ∉ ledger.withdrawn} work)
    (interrupt : Bool) :
    ledger.execution = call ∧
      ledger.members = entries.map Prod.fst ∧
      ledger.withdrawn = [] ∧
      ledger.withdraw key impostor = ledger ∧
      (((ledger.withdraw key impostor).check receipts interrupt).2 = .quiescent ↔
        interrupt = true ∧
          liveReasons policy journal now {k | k ∉ ledger.withdrawn} work = ∅) := by
  obtain ⟨exec, members, empty, _⟩ := registered ledger reg
  have unchanged := refused ledger key impostor unauthorized
  have rev := revoke_iff ledger receipts exactCut interrupt
  refine ⟨exec, members, empty, unchanged, ?_⟩
  rw [unchanged]
  exact rev

/-- Withdrawing one authenticated subscriber preserves every other subscriber's
live reasons and suppresses submission only once no live reasons remain; when
matched against an independently authorized active set at the bound execution,
interruption agrees exactly on emptiness whenever interruption is permitted. -/
public theorem withdraw_preserves_siblings_and_gates_interrupt
    {ledger : Ledger P O I W D} (receipts : List (Key × O))
    (owner : Subscriber P O) (member : owner ∈ ledger.members)
    (policy : Policy O Work) (journal : TwoStageLedger.Journal (Key × O))
    (now : Nat) (active : Set Key) (work : Work) (allowed : Bool) :
    (∀ r, r ∈ (ledger.withdraw owner.key owner.owner).reasons receipts ↔
      r ∈ ledger.reasons receipts ∧ r.1 ≠ owner.key) ∧
    ((∀ phase, ledger.interrupt receipts ledger.binding allowed phase =
        reconcile (allowed = true) (owing policy journal now) active work phase) ↔
      (allowed = true → (ledger.reasons receipts = [] ↔
        liveReasons policy journal now active work = ∅))) :=
  ⟨fun r => withdraw_iff ledger receipts owner member r,
   interrupt_iff ledger receipts policy journal now active work allowed⟩

end LedgerChecks

section AdmissionAndRetirement

open Hydra.CausalAdmission in
/-- When an authenticated subscriber withdraws while a sibling remains live,
the pending launch, original grant call, and competing holds all survive, and
retrying admission against the granted scope replays the exact recorded receipt
without creating duplicate work. -/
public theorem sibling_survival_replays_grant
    {P O R : Type} [DecidableEq P] [DecidableEq O] [Fintype R]
    {group : Ledger P O Nat Nat (ReservedGrant.Placement Attempt Work Work)}
    {receipts : List (Key × O)} {s : Scope R} {c : Candidate}
    (bound : group.execution = c.call)
    (a : Subscriber P O) (member : a ∈ group.members)
    (b : Key × O) (other : b.1 ≠ a.key) (live : b ∈ group.reasons receipts)
    (ready : Ready s c) :
    let remaining := group.withdraw a.key a.owner
    let granted := (submit s c).2
    b ∈ remaining.reasons receipts ∧
      remaining.check receipts true = (some c.call, .pending) ∧
      remaining.compareGrant receipts s c = some (.grant (.recorded (.granted 0)), granted) ∧
      granted.reservation.held = insert (c.key, 0) s.reservation.held ∧
      remaining.compareGrant receipts granted c = some (.grant (.recorded (.granted 0)), granted) :=
  survivor receipts group bound a member b other live ready

/-- Safe retirement across recovery holds under every subset of surviving
active subscribers and every batch of receipts iff the recovered live reasons
cover every original live reason, preserving unpaid receipt-absence matching
across subsequent journal change logs. -/
public theorem retirement_recovery_preserves_live_reasons
    {O Work : Type}
    (policy index : Policy O Work)
    (original recovered : TwoStageLedger.Journal (Key × O))
    (now : Nat) (active : Set Key) (work : Work)
    (e : Key × O) (changes : List (TwoStageLedger.Change (Key × O))) :
    ((∀ survivors ⊆ active, ∀ receipts,
        reconcile True (owing index (recovered.acknowledge receipts) now) survivors work .pending = .quiescent →
        reconcile True (owing policy (original.acknowledge receipts) now) survivors work .pending = .quiescent) ↔
      liveReasons policy original now active work ⊆ liveReasons index recovered now active work) ∧
    (MatchesUnpaid original recovered e →
      MatchesUnpaid (changes.foldl TwoStageLedger.Change.journal original)
        (changes.foldl TwoStageLedger.Change.journal recovered) e) :=
  ⟨retirement_safe_iff policy index original recovered now active work,
   fun h => h.replay changes⟩

end AdmissionAndRetirement

end Hydra.SystemLaws.Queue.SharedWorkCancellation
