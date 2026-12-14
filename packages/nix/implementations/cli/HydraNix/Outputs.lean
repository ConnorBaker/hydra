module

/-! A typed evaluator report can carry repeated declarations. Selection is
local to a name and requires exactly one entry, even for a floating output. -/

namespace Hydra.Evaluator.Outputs

/-- All declarations at one name, preserving repetitions. -/
@[expose] public def named (entries : Array (String × α)) (name : String) : List α :=
  (entries.filter (·.1 == name)).toList.map Prod.snd

/-- One declaration of the requested output, with agreement on any literal path. -/
@[expose] public def agrees (outputs : Array (String × Option String)) (name path : String) : Bool :=
  match named outputs name with
  | [expected] => expected.all (· == path)
  | _ => false

/-- The literal, if present, must be the realized path. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String) :
    agrees outputs name path = true ↔
      ∃ expected, named outputs name = [expected] ∧ ∀ literal ∈ expected, literal = path := by
  unfold agrees
  generalize named outputs name = paths
  cases paths with
  | nil => simp
  | cons expected rest => cases rest <;> cases expected <;> simp

end Hydra.Evaluator.Outputs
