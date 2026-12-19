module

public import HydraRegistryLaws.JobsetRunRegistry.Revisits
import HydraSemantics.KeysetScan
import all HydraRegistryLaws.JobsetRunRegistry.Recovery

/-! Returning to an eligible key behind an arbitrary held-grant cursor. -/

namespace Hydra.Controller.JobsetRunRegistry.Recovery

open Hydra.Semantics

/-- A round, possibly observed from the middle. Only reads through the first
empty suffix matter. Extend a finished round with empty snapshots. -/
public structure Sweep (Key : Type*) [LinearOrder Key] where
  /-- Finite set containing all keys that can appear during this round. -/
  possible : Finset Key
  /-- Ordered snapshot at each read. -/
  visible : Nat → List Key
  /-- Exclusive lower bound at each read. -/
  cursor : Nat → Key
  /-- Maximum number of keys returned at each read. -/
  limit : Nat → Nat
  /-- Every snapshot lies within the fixed set of possible keys. -/
  bounded : ∀ n, ∀ k ∈ visible n, k ∈ possible
  /-- Keys in each snapshot increase strictly. -/
  ordered : ∀ n, (visible n).Pairwise (· < ·)
  /-- The page size is positive even when no keys remain. -/
  positive : ∀ n, 0 < limit n
  /-- A nonempty page advances the cursor to its last key. -/
  step : ∀ n, page id (cursor n) (limit n) (visible n) ≠ [] →
    cursor (n + 1) = advance id (cursor n) (page id (cursor n) (limit n) (visible n))

variable {Key : Type*} [LinearOrder Key]

/-- Keys on the page queried from the retained cursor. -/
public def Sweep.rows (s : Sweep Key) (n : Nat) : List Key :=
  page id (s.cursor n) (s.limit n) (s.visible n)

private def Sweep.toKeyset (s : Sweep Key) : KeysetScan.Sweep Key :=
  ⟨s.possible, s.visible, s.cursor, s.limit, s.bounded, s.ordered, s.positive, s.step⟩

/-- Count nonempty pages when the first empty suffix of the current round
immediately starts the next round. The target need only remain visible to
fresh reads while ahead of their cursor. Other keys can come and go. -/
public theorem held_revisit (old fresh : Sweep Key) (target : Key)
    (start : fresh.cursor 0 < target)
    (stays : ∀ i, fresh.cursor i < target → target ∈ fresh.visible i) :
    ∃ n m, old.rows n = [] ∧ (∀ i < n, old.rows i ≠ []) ∧
      (∀ i < m, fresh.rows i ≠ []) ∧ target ∈ fresh.rows m ∧
      n + m ≤ (old.possible.filter (old.cursor 0 < ·)).card +
        (fresh.possible.filter (· < target)).card :=
  KeysetScan.Sweep.held_revisit old.toKeyset fresh.toKeyset target start stays

/-- Even if it immediately reappears, a missing key can fall behind the
very first fresh page. -/
public theorem absent_at_restart :
    page id 0 1 [(2 : Nat)] = [2] ∧
    let next := advance id 0 (page id 0 1 [(2 : Nat)])
    1 ∈ [1, 2] ∧ page id next 1 [1, 2] = [] :=
  KeysetScan.absent_at_restart

end Hydra.Controller.JobsetRunRegistry.Recovery
