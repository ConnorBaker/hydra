module

public import Hydra.Jobset.Service

/-! Compare a realized path with the registered output declaration.
A floating output may have no literal path. -/

namespace Hydra.Web.Jobsets.OutputPath

open Hydra.Jobset

/-- One declaration of the requested output, with agreement on any literal path. -/
public def agrees (outputs : Array (String × Option String)) (name path : String) : Bool :=
  match (outputs.filter (·.1 == name)).toList.map Prod.snd with
  | [expected] => expected.all (· == path)
  | _ => false

/-- Exactly one declaration matches the name, and any literal path matches the realization. -/
public theorem agrees_iff (outputs : Array (String × Option String)) (name path : String) :
    agrees outputs name path = true ↔
      ∃ expected, (outputs.filter (·.1 == name)).toList.map Prod.snd = [expected] ∧
        ∀ literal ∈ expected, literal = path := by
  unfold agrees
  generalize (outputs.filter (·.1 == name)).toList.map Prod.snd = paths
  cases paths with
  | nil => simp
  | cons expected rest => cases rest <;> cases expected <;> simp

/-- Only expose a currently retained root consistent with the registered
selection and any surviving local realization of the same work. Neither
the report nor the local result can replace a missing current observation. -/
public def checkRetained (outputs : Array (String × Option String)) (name : String)
    (realized : Option String) (observed : Publication × Option String) :
    Publication × Option String :=
  if !observed.1.retained then (observed.1, none)
  else if observed.2.any (fun path => agrees outputs name path && realized.all (· == path)) then
    observed
  else
    ({ observed.1 with
        retained := false
        message := some "Cannot match the retained root to the selected output" }, none)

/-- The retained flag records whether a path is shown. Rejection preserves the
destination. An already unconfirmed observation retains its diagnostic. -/
public theorem checkRetained_spec (outputs : Array (String × Option String)) (name : String)
    (realized : Option String) (observed : Publication × Option String) :
    let result := checkRetained outputs name realized observed
    result.1.destination = observed.1.destination ∧
      result.1.retained = result.2.isSome ∧
      (observed.1.retained = false → result.1.message = observed.1.message) ∧
      ∀ path, result.2 = some path ↔
        observed.1.retained = true ∧ observed.2 = some path ∧
        agrees outputs name path = true ∧ ∀ localPath ∈ realized, localPath = path := by
  obtain ⟨p, root⟩ := observed
  cases retained : p.retained <;> cases root <;> simp [checkRetained, retained]
  split <;> cases realized <;> simp_all

/-- Another output, even one naming the same path, cannot supply or
invalidate this output's declaration. -/
public theorem checkRetained_other (outputs : Array (String × Option String))
    (name other : String) (distinct : other ≠ name) (extra realized : Option String)
    (observed : Publication × Option String) :
    checkRetained (outputs.push (other, extra)) name realized observed =
      checkRetained outputs name realized observed := by
  simp [checkRetained, agrees, distinct]

/-- After a restart a floating declaration alone cannot disambiguate a
retained path. A surviving realization can exclude a conflicting path. -/
public theorem floating_path (name path other : String) (distinct : other ≠ path) :
    let outputs := #[(name, none)]
    let observed : Publication × Option String := (⟨"prod", true, none⟩, some path)
    (checkRetained outputs name none observed).2 = some path ∧
      (checkRetained outputs name (some other) observed).2 = none := by
  simp [checkRetained, agrees, distinct]

end Hydra.Web.Jobsets.OutputPath
