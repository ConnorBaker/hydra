module

public import HydraQueue.NamedEvaluationMaterialization.Codec

namespace Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Eligibility

open Lean (Json)
open NamedEvaluationMaterialization (Selection)

private def retryField := "evaluationRetry"
private def retryValue := "independentAttempt"

/-- An explicit request-level permission to settle through a successor.
Authenticate each retry instruction independently. -/
public def independentAttempt : String × Json :=
  (retryField, .str retryValue)

/-- Require the permission and an explicit empty set of outputs to be
materialized. Placement and failure classification are separate choices. -/
public def verify (binding : ByteArray) : Except String Unit := do
  let some text := String.fromUTF8? binding | throw "invalid retained evaluation registration"
  let value ← Json.parse text
  let .ok permission := value.getObjValAs? String retryField
    | throw "missing or invalid original evaluation retry permission"
  unless permission == retryValue do
    throw "original registration does not permit an independent retry attempt"
  let some selections ← Selection.read value
    | throw "retry requires explicit retained materialization selections"
  unless selections.isEmpty do throw "original registration has materialization selections"

/-- A retained registration must explicitly authorize succession and carry
the empty materialization set. Omitted selections are no authorization. -/
public theorem verified {binding} (ok : verify binding = .ok ()) :
    ∃ text value,
      String.fromUTF8? binding = some text ∧ Json.parse text = .ok value ∧
      value.getObjValAs? String "evaluationRetry" = .ok "independentAttempt" ∧
      Selection.read value = .ok (some #[]) := by
  unfold verify at ok
  split at ok
  next text decoded =>
    cases parsed : Json.parse text with
    | error _ => simp [parsed, bind, Except.bind] at ok
    | ok value =>
      simp only [parsed, bind, Except.bind] at ok
      cases declared : value.getObjValAs? String retryField with
      | error _ => simp [declared] at ok
      | ok permission =>
        simp only [declared] at ok
        split at ok
        next same =>
          cases selected : Selection.read value with
          | error _ => simp [selected] at ok
          | ok valueSelections =>
            simp only [selected] at ok
            cases valueSelections with
            | none => contradiction
            | some selections =>
              simp only at ok
              split at ok
              next empty =>
                have allowed : permission = retryValue := eq_of_beq same
                have empty : selections = #[] := by simpa using empty
                exact ⟨text, value, decoded, parsed,
                  by simpa [allowed, retryField, retryValue] using declared, empty ▸ selected⟩
              next => contradiction
        next => contradiction
  next => contradiction

end Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Eligibility
