module

public import HydraAdmissionSQLite.Subscribers
public import HydraAuthority.SharedAdmission

/-! Proofs for closed one-shot groups in a dedicated evidenced realization pool. -/

namespace Hydra.Controller.SharedRealization

open Hydra.Completion Hydra.SharedAdmission

namespace Group

public theorem mayIssue_iff (ledger : Ledger String String UInt64 UInt64 String)
    (receipts : List (Key × String)) (issued : Bool) :
    mayIssue ledger receipts issued ↔ issued = false ∧
      ∃ reason, reason ∈ ledger.reasons receipts := by
  simp [mayIssue, List.eq_nil_iff_forall_not_mem]

/-- With fixed membership, growing withdrawals and exact receipts cannot
turn an empty check into a later issue. This justifies the separate release
of an unused claim after a successful empty check. -/
public theorem empty_prevents_issue
    (before after : Ledger String String UInt64 UInt64 String)
    (paid later : List (Key × String)) (issued : Bool)
    (fixed : after.members = before.members) (gone : before.withdrawn ⊆ after.withdrawn)
    (retained : paid ⊆ later) (empty : before.reasons paid = []) :
    ¬ mayIssue after later issued := by
  rw [mayIssue_iff]
  rintro ⟨_, reason, live⟩
  have earlier : reason ∈ before.reasons paid := by
    simp only [Ledger.reasons, List.mem_filter, decide_eq_true_eq, fixed] at live ⊢
    exact ⟨live.1, fun h => live.2.1 (gone h), fun h => live.2.2 (retained h)⟩
  simp [empty] at earlier

end Group

end Hydra.Controller.SharedRealization
