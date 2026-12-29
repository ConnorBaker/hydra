module

-- Consumers compare terminal rows positionally with Batteries `List.all₂`.
public import Batteries.Data.List.Basic
import Batteries.Data.List.Lemmas

/-! A typed evaluator report can carry repeated declarations. Selection is
local to a name and requires exactly one entry, even for a floating output. -/

namespace Hydra.Evaluator.Outputs

/-- Joint selections are nonempty and already strictly increasing. -/
public def ordered (names : List String) : Bool :=
  !names.isEmpty && decide (names.IsChain (· < ·))

public theorem ordered_iff (names : List String) :
    ordered names = true ↔ names ≠ [] ∧ names.Pairwise (· < ·) := by
  simp [ordered, List.isChain_iff_pairwise]

/-- All declarations at one name, preserving repetitions. -/
@[expose] public def named (entries : Array (String × α)) (name : String) : List α :=
  (entries.filter (·.1 == name)).toList.map Prod.snd

/-- One declaration of the requested output, with agreement on any literal path.
The optional prepared lookup must agree with the original report at every name. -/
@[expose] public def agrees (outputs : Array (String × Option String)) (name path : String)
    (reported : { get // get = named outputs } := ⟨_, rfl⟩) : Bool :=
  match reported.val name with
  | [expected] => expected.all (· == path)
  | _ => false

/-- The literal, if present, must be the realized path. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String)
    (reported : { get // get = named outputs } := ⟨_, rfl⟩) :
    agrees outputs name path reported = true ↔
      ∃ expected, named outputs name = [expected] ∧ ∀ literal ∈ expected, literal = path := by
  simp only [agrees, reported.property]
  generalize named outputs name = paths
  cases paths with
  | nil => simp
  | cons expected rest => cases rest <;> cases expected <;> simp

end Hydra.Evaluator.Outputs
