module

public import HydraAuthority.Fencing
import all HydraAuthority.Fencing

/-! One mutable name. Its authority compares the current name, incarnation,
epoch, incumbent and release order in the transition that changes visibility.
The caller must establish permission and usability at that transition. -/

namespace Hydra.Fencing

/-- Identify one history of a serving name across replacements. -/
public structure Destination where
  /-- Logical name changed by the writer. -/
  name : String
  /-- Identity of this history of the name. -/
  history : String
  deriving DecidableEq

/-- A compare-and-write request. Recover an uncertain outcome by reading
the head. Retrying with the old incumbent cannot acknowledge another write. -/
public structure Update (Value : Type*) where
  /-- Name and history selected before submission. -/
  destination : Destination
  /-- Authorized epoch of this writer. -/
  epoch : Nat
  /-- Complete previous release, or absence for the first publication. -/
  incumbent : Option Value
  /-- Proposed visible value. -/
  next : Value

variable {Value : Type*} [DecidableEq Value]

/-- Check exact identity and strict progress at the destination. -/
@[expose] public def Update.accept (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : State (Option Value)) : Bool :=
  decide (q.destination = atName ∧ q.epoch = current.epoch ∧
    q.incumbent = current.observation) &&
  current.observation.all fun old => decide (rank old < rank q.next)

public theorem Update.accept_iff (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : State (Option Value)) :
    q.accept atName rank current ↔ q.destination = atName ∧ q.epoch = current.epoch ∧
      q.incumbent = current.observation ∧
      ∀ old, current.observation = some old → rank old < rank q.next := by
  simp [accept, Option.all_eq_true, and_assoc]

/-- Guard the original epoch transition by the destination comparison. -/
@[expose] public def Update.apply (q : Update Value) (atName : Destination)
    (rank : Value → Nat) (current : State (Option Value)) : State (Option Value) :=
  if q.accept atName rank current then current.publish q.epoch (some q.next) else current

/-- An accepted update keeps the installed epoch, installs exactly the
selected release, and invalidates its own incumbent comparison. -/
public theorem Update.committed {q : Update Value} {atName : Destination}
    {rank : Value → Nat} {current : State (Option Value)}
    (ok : q.accept atName rank current) :
    q.apply atName rank current = ⟨current.epoch, some q.next⟩ ∧
    ¬ q.accept atName rank (q.apply atName rank current) := by
  obtain ⟨_, epoch, _, _⟩ := (accept_iff ..).mp ok
  simp only [apply, ok, ite_true, State.publish, epoch]
  simp [accept_iff]

/-- No delayed update can lower the release. A changed incumbent or a
superseded epoch leaves the whole state unchanged. -/
public theorem Update.delayed (q : Update Value) (atName : Destination) (rank : Value → Nat)
    (before after : State (Option Value)) (steps : Relation.ReflTransGen State.Step before after)
    (old : Value) (visible : after.observation = some old) :
    q.apply atName rank after = after ∨
      (q.epoch ≥ before.epoch ∧ q.incumbent = some old ∧ rank old < rank q.next ∧
        q.apply atName rank after = ⟨after.epoch, some q.next⟩) := by
  by_cases ok : q.accept atName rank after
  · obtain ⟨_, epoch, incumbent, newer⟩ := (accept_iff ..).mp ok
    exact .inr ⟨epoch.symm ▸ State.epoch_le_of_steps steps, incumbent.trans visible,
      newer old visible, (committed ok).1⟩
  exact .inl (by simp [apply, ok])

end Hydra.Fencing
