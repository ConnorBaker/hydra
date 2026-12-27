module

public import HydraEvaluationLaws.Execution.SharedAdmission

/-! System-level shared-work cancellation law composing closed shared
admission rosters with authenticated owner withdrawal and explicit
revocation guards. -/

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

end LedgerChecks

end Hydra.SystemLaws.Queue.SharedWorkCancellation
