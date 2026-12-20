module

public import HydraFoundationAlgebras.FencedCell

/-! One mutable name. Its authority compares the current name, incarnation,
epoch, incumbent and release order in the transition that changes visibility.
The caller must establish permission and usability at that transition. -/

namespace Hydra.Fencing

open Hydra.Semantics.FencedCell (Cell)

universe u

/-- Identify one history of a serving name across replacements. -/
public structure Destination where
  /-- Logical name changed by the writer. -/
  name : String
  /-- Identity of this history of the name. -/
  history : String
  deriving DecidableEq

/-- A compare-and-write request. Recover an uncertain outcome by reading
the head. Retrying with the old incumbent cannot acknowledge another write. -/
public structure Update (Value : Type u) where
  /-- Name and history selected before submission. -/
  destination : Destination
  /-- Authorized epoch of this writer. -/
  epoch : Nat
  /-- Complete previous release, or absence for the first publication. -/
  incumbent : Option Value
  /-- Proposed visible value. -/
  next : Value

variable {Value : Type u} [DecidableEq Value]

/-- Check exact identity and strict progress at the destination. -/
@[expose] public def Update.accept (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : Cell (Option Value)) : Bool :=
  decide (q.destination = atName ∧ q.epoch = current.epoch ∧
    q.incumbent = current.observation) &&
  current.observation.all fun old => decide (rank old < rank q.next)

public theorem Update.accept_iff (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : Cell (Option Value)) :
    q.accept atName rank current ↔ q.destination = atName ∧ q.epoch = current.epoch ∧
      q.incumbent = current.observation ∧
      ∀ old, current.observation = some old → rank old < rank q.next := by
  simp [accept, Option.all_eq_true, and_assoc]

/-- Guard the original epoch transition by the destination comparison. -/
@[expose] public def Update.apply (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : Cell (Option Value)) : Cell (Option Value) :=
  if q.accept atName rank current then current.publish q.epoch (some q.next) else current

/-- An accepted update keeps the installed epoch, installs exactly the
selected release, and invalidates its own incumbent comparison. -/
public theorem Update.committed {q : Update Value} {atName : Destination}
    {rank : Value → Nat} {current : Cell (Option Value)}
    (ok : q.accept atName rank current) :
    q.apply atName rank current = ⟨current.epoch, some q.next⟩ ∧
    ¬ q.accept atName rank (q.apply atName rank current) := by
  obtain ⟨_, epoch, _, _⟩ := (accept_iff ..).mp ok
  simp only [apply, ok, ite_true, Cell.publish, epoch]
  simp [accept_iff]

end Hydra.Fencing
