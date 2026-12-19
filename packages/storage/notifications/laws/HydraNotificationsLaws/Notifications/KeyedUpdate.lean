module

public import Init.Data.List.Perm
public import Mathlib.Logic.Function.Basic

/-! Local updates to a family of independently addressed entries. -/

namespace Hydra.KeyedUpdate

variable {Key Entry Command : Type*}

/-- Permuting a batch preserves its final state when each command depends
only on its own entry and the batch assigns at most one distinct command
to each key. This includes batches that repeat an identical command. -/
public theorem foldl_eq_of_permutation [DecidableEq Key]
    (key : Command → Key) (change : Command → Entry → Entry)
    (step : (Key → Entry) → Command → (Key → Entry)) (initial : Key → Entry)
    {original reordered : List Command} (permutation : original.Perm reordered)
    (consistent : ∀ first ∈ original, ∀ second ∈ original, key first = key second → first = second)
    (localStep : ∀ state command,
      step state command = Function.update state (key command) (change command (state (key command)))) :
    original.foldl step initial = reordered.foldl step initial := by
  refine permutation.foldl_eq' ?_ initial
  intro first firstMember second secondMember state
  by_cases same : key first = key second
  · rw [consistent first firstMember second secondMember same]
  · rw [localStep (step state first) second, localStep (step state second) first,
      localStep state first, localStep state second, Function.update_of_ne (Ne.symm same),
      Function.update_of_ne same]
    exact Function.update_comm same _ _ _

end Hydra.KeyedUpdate
