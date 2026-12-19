module

public import HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation
public import HydraFoundationProof.WP
import all HydraQueue.NamedEvaluationMaterialization.Successor.Reconciliation

namespace Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation

open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

end

/-- A confirmed transfer either reused a ticket or accepted one while
active. Both paths completed repair for that same discovered transfer. -/
public theorem confirmed {a : Actions α} {s t : World} (ok : run a s = .ok true t) :
    (∃ u, a.discover s = .ok none u ∧ a.ordinary u = .ok true t) ∨
    ∃ d u v, a.discover s = .ok (some d) u ∧
      (a.selected d u = .ok true v ∨
        ∃ w, a.selected d u = .ok false w ∧ a.active d = true ∧ a.accept d w = .ok true v) ∧
      a.repair d v = .ok () t := by
  unfold run at ok
  obtain ⟨_ | d, u, found, ok⟩ := bind_ok.mp ok
  · exact .inl ⟨u, found, ok⟩
  dsimp only at ok
  obtain ⟨ticket, w, seen, ok⟩ := bind_ok.mp ok
  cases ticket
  · cases active : a.active d with
    | false =>
      rw [active] at ok
      have ok : (pure false : IO Bool) w = .ok true t := by
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        exact ok
      rw [pure_apply] at ok
      cases ok
    | true =>
      simp only [active, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_ | _, v, accepted, ok⟩ := bind_ok.mp ok
      · have ok : (pure false : IO Bool) v = .ok true t := ok
        rw [pure_apply] at ok; cases ok
      obtain ⟨_, _, repaired, ok⟩ := bind_ok.mp ok
      rw [pure_apply] at ok
      cases ok
      exact .inr ⟨d, u, v, found, .inr ⟨w, seen, active, accepted⟩, repaired⟩
  · obtain ⟨_, _, repaired, ok⟩ := bind_ok.mp ok
    rw [pure_apply] at ok
    cases ok
    exact .inr ⟨d, u, w, found, .inl seen, repaired⟩

/-- Without a ticket the inactive path returns at the read cut. -/
public theorem inactive {a : Actions α} {s u t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (empty : a.selected d u = .ok false t)
    (stale : a.active d = false) : run a s = .ok false t := by
  unfold run
  apply bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply bind_ok.mpr
  refine ⟨_, _, empty, ?_⟩
  simp only [stale, Bool.false_eq_true, ↓reduceIte]
  exact pure_apply false t

/-- With a ticket even a terminal transfer uses only repair after the read. -/
public theorem retained {a : Actions α} {s u v t : World} {d : α}
    (found : a.discover s = .ok (some d) u) (seen : a.selected d u = .ok true v)
    (repaired : a.repair d v = .ok () t) : run a s = .ok true t := by
  unfold run
  apply bind_ok.mpr
  refine ⟨_, _, found, ?_⟩
  apply bind_ok.mpr
  refine ⟨_, _, seen, ?_⟩
  apply bind_ok.mpr
  exact ⟨_, _, repaired, pure_apply true t⟩

end Hydra.Controller.NamedEvaluationMaterialization.Successor.Reconciliation
