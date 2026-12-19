module

public import HydraWeb.Jobsets.NamedCatalog
import all HydraWeb.Jobsets.NamedCatalog

public section

namespace Hydra.Web.Jobsets.NamedCatalog

open Hydra.Controller Hydra.Completion Hydra.Jobset EvaluationEnrollment

/-- The original lookup succeeded once and the decision still names that
assignment. This only concerns the retained ledger, independently of launch. -/
theorem correlated_terminal (n : Nat) (result : Outcome) (reads : List GrantRead)
    (authority : String) (op : UInt64) (m : Nat) :
    correlated (.terminal n result) reads = .ok (some (authority, op, m)) ↔
      m = n ∧ ∃ left right,
        reads = left ++ (authority, op, some (.recorded (.granted m))) :: right ∧
        Unassigned left ∧ Unassigned right := by
  rw [← selectGrant_some, correlated]
  cases h : selectGrant reads with
  | error => simp
  | ok grant =>
    simp only [assignment, Except.ok.injEq, beq_iff_eq]
    split
    · rename_i eq
      constructor
      · intro out
        cases out
        exact ⟨Option.some.inj eq, rfl⟩
      · exact fun h => congrArg _ h.2
    · rename_i ne
      simp only [reduceCtorEq, false_iff, not_and]
      rintro rfl rfl
      simp at ne

end Hydra.Web.Jobsets.NamedCatalog
