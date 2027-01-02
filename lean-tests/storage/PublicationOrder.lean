module

import HydraSystemLaws.Store.PublicationRefinement.Joint
import all HydraAuthority.Fencing.Publication
import all HydraFoundationAlgebras.FencedCell

/-! In the pure model, same epoch, different guarantees: the cell alone accepts a rank
regression. A publication checks the incumbent and the strict increase. -/

open Hydra.Fencing
open Hydra.Semantics.FencedCell (Cell)

private def dest : Destination := ⟨"stable", "one"⟩
private def head : Cell (Option Nat) := ⟨3, some 2⟩
private def offer (rank : Nat) : Update Nat := ⟨dest, 3, some 2, rank⟩

private theorem comparison :
    (head.publish 3 (some 1)).observation = some 1 ∧
    (offer 1).apply dest id head = head ∧
    ¬ (offer 2).accept dest id head ∧
    (offer 3).apply dest id head = ⟨3, some 3⟩ ∧
    ¬ (offer 3).accept dest id ((offer 3).apply dest id head) ∧
    let next := (offer 3).apply dest id head
    ¬ (offer 4).accept dest id next ∧ (offer 4).apply dest id next = next ∧
    {offer 4 with incumbent := some 3}.apply dest id next = ⟨3, some 4⟩ := by
  have accepted := Update.committed (show (offer 3).accept dest id head from by decide)
  let next := (offer 3).apply dest id head
  have path : Relation.ReflTransGen Cell.Step head next := by
    rw [show next = _ from accepted.1]
    exact .single (.publish head 3 (some 3))
  have visible : next.observation = some 3 := congrArg Cell.observation accepted.1
  have stale := (offer 4).delayed dest id head next path 3 visible
  let newer := {offer 4 with incumbent := some 3}
  have fresh := newer.delayed dest id head next path 3 visible
  have written := (Update.committed (show newer.accept dest id next from by decide)).1
  have advances := fresh.resolve_left fun same => by
    have eq := (congrArg Cell.observation (written.symm.trans same)).trans visible
    exact (by decide : some (4 : Nat) ≠ some 3) eq
  exact ⟨rfl, rfl, by decide, accepted.1, accepted.2, by decide,
    stale.resolve_right (fun h => (by decide : (offer 4).incumbent ≠ some 3) h.2.1), advances.2.2.2⟩
