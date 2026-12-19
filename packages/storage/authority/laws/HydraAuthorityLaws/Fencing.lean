module

public import HydraAuthority.Fencing
import HydraSemantics.FencedCell
import all HydraAuthority.Fencing

/-! Precheck counterexample for epoch-based fencing. -/

namespace Hydra.Fencing

open Hydra.Semantics

private def State.toCell {Value : Type*} (state : State Value) : FencedCell.Cell Value :=
  ⟨state.epoch, state.observation⟩

private theorem State.toCell_install {Value : Type*} (state : State Value) (epoch : Nat) :
    (state.install epoch).toCell = state.toCell.install epoch := rfl

private theorem State.toCell_publish {Value : Type*} (state : State Value) (epoch : Nat)
    (value : Value) :
    (state.publish epoch value).toCell = state.toCell.publish epoch value := by
  by_cases eq : epoch = state.epoch <;> simp [State.publish, FencedCell.Cell.publish, State.toCell, eq]

private theorem State.toCell_inj {Value : Type*} {a b : State Value} (h : a.toCell = b.toCell) :
    a = b := by
  cases a; cases b
  simp only [State.toCell, FencedCell.Cell.mk.injEq] at h
  simp [h]

/-- The old assignment passes a precheck, then a newer assignment publishes.
A delayed unconditional write changes that new observation. The same delayed
write through the destination guard leaves the state unchanged. -/
public theorem precheck_does_not_fence {Value : Type*} (before : State Value) (checked next : Nat)
    (precheck : checked = before.epoch) (advance : before.epoch < next)
    (oldValue newValue : Value) (distinct : oldValue ≠ newValue) :
    let current := (before.install next).publish next newValue
    let delayed := { current with observation := oldValue }
    current.observation = newValue ∧ delayed.observation ≠ current.observation ∧
      current.publish checked oldValue = current := by
  obtain ⟨hObs, hNe, hGuard⟩ :=
    FencedCell.Cell.precheck_does_not_fence before.toCell checked next precheck advance
      oldValue newValue distinct
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change ((before.install next).publish next newValue).toCell.observation = newValue
    simpa [State.toCell_publish, State.toCell_install] using hObs
  · change oldValue ≠ ((before.install next).publish next newValue).toCell.observation
    simpa [State.toCell_publish, State.toCell_install] using hNe
  · apply State.toCell_inj
    simpa [State.toCell_publish, State.toCell_install] using hGuard

end Hydra.Fencing
