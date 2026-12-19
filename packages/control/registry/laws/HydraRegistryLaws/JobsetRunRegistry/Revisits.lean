module

public import HydraRegistryLaws.JobsetRunRegistry.Recovery
public import Mathlib.Data.Finset.Card
import HydraSemantics.KeysetScan
import all HydraRegistryLaws.JobsetRunRegistry.Recovery

/-! Coverage of one traversal when the visible keys can change between pages. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

open Hydra.Semantics

variable {Key : Type*} [LinearOrder Key]

/-- Count successful cursor advances at a fixed cut. The visible inventory may
change within a finite set of possible keys. Assume each nonempty page
advances the cursor to its last key. A key initially
ahead and visible through the empty read must occur in a returned page. -/
public theorem coverage_at_finite_cut (keys : Finset Key) (visible : Nat → List Key)
    (cursor : Nat → Key) (limit : Nat → Nat)
    (bounded : ∀ n, ∀ k ∈ visible n, k ∈ keys)
    (ordered : ∀ n, (visible n).Pairwise (· < ·))
    (positive : ∀ n, 0 < limit n)
    (step : ∀ n, page id (cursor n) (limit n) (visible n) ≠ [] →
      cursor (n + 1) = advance id (cursor n) (page id (cursor n) (limit n) (visible n))) :
    let rows := fun n => page id (cursor n) (limit n) (visible n)
    ∃ n ≤ keys.card, rows n = [] ∧ (∀ m < n, rows m ≠ []) ∧
      ∀ k, cursor 0 < k → (∀ m ≤ n, k ∈ visible m) → ∃ m < n, k ∈ rows m :=
  KeysetScan.coverage_at_finite_cut keys visible cursor limit bounded ordered positive step

end Hydra.Controller.JobsetRunRegistry.Recovery
