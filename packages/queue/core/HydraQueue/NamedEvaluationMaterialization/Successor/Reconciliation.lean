module

import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! One registered token. An existing selection takes precedence over
liveness. The coordinator has no replacement grant or release callback. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

/-- Operations on one authenticated history. -/
public structure Actions (Transfer : Type) where
  /-- Confirm absence or recover an exact transfer. Uncertain reads must fail. -/
  discover : IO (Option Transfer)
  /-- Visit an original registration. -/
  ordinary : IO Bool
  /-- Look for a durable selection, including completed delivery. -/
  selected : Transfer → IO Bool
  /-- Eligibility for a fresh dispatch check. -/
  active : Transfer → Bool
  /-- Recheck dispatch and accept one continuation on the existing grant. -/
  accept : Transfer → IO Bool
  /-- Complete or recheck the exact committed child. -/
  repair : Transfer → IO Unit

/-- Only confirmed absence reaches ordinary processing. False means this
visit cannot confirm delivery. Failure propagates without fallback. -/
public def run (a : Actions α) : IO Bool := do
  let some d ← a.discover | return ← a.ordinary
  unless ← a.selected d do
    unless a.active d do return false
    unless ← a.accept d do return false
  a.repair d
  return true

local notation "World" => ST.Internal.Void IO.RealWorld

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  unfold run at ok
  obtain ⟨_ | d, u, found, ok⟩ := Hydra.EST.bind_ok.mp ok
  · exact .inl ⟨u, found, ok⟩
  dsimp only at ok
  obtain ⟨ticket, w, seen, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases ticket
  · cases active : a.active d with
    | false => simp [active] at ok; cases ok
    | true =>
      simp only [active, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_ | _, v, accepted, ok⟩ := Hydra.EST.bind_ok.mp ok
      · cases ok
      obtain ⟨_, _, repaired, ok⟩ := Hydra.EST.bind_ok.mp ok
      cases ok
      exact .inr ⟨d, u, v, found, .inr ⟨w, seen, active, accepted⟩, repaired⟩
  · obtain ⟨_, _, repaired, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases ok
    exact .inr ⟨d, u, w, found, .inl seen, repaired⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t)
    (stale : a.active d = false) : run a s = .ok false t := by
  unfold run
  apply Hydra.EST.bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply Hydra.EST.bind_ok.mpr
  refine ⟨_, _, empty, ?_⟩
  simp only [stale, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v)
    (repaired : a.repair d v = .ok () t) : run a s = .ok true t := by
  unfold run
  apply Hydra.EST.bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply Hydra.EST.bind_ok.mpr
  refine ⟨_, _, seen, ?_⟩
  apply Hydra.EST.bind_ok.mpr
  exact ⟨_, _, repaired, rfl⟩

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
