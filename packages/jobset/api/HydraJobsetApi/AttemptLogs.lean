module

public import HydraJobsetApi.Service
public import HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetApi.Protocol.JobsetGateway.Core

/-! Explicit attempt lookups, independent of current derivation logs. -/

namespace Hydra.Jobset.AttemptLogs

open Lean Hydra.Protocol.JobsetGateway

public def bindingJson (b : LogBinding) : Json :=
  Json.mkObj [("key", toJson b.key), ("derivationPath", toJson b.derivationPath), ("identity", toJson b.identity)]

/-- Decode only an explicit step, preserving segmented names and the full epoch. -/
public def parseStepKey (key : Json) : Except String LogKey := do
  let k : LogKey := ⟨← key.getObjValAs? String "project", ← key.getObjValAs? String "name",
      ← key.getObjValAs? String "epoch", ← key.getObjValAs? Nat "id",
      ← key.getObjValAs? Selection "selection", ← key.getObjValAs? LogStep "step"⟩
  unless toJson k == key && !k.epoch.trimAscii.isEmpty do throw "invalid attempt log key"
  return k

public def parseBinding (value : Json) : Except String LogBinding := do
  let key ← parseStepKey (← value.getObjVal? "key")
  let identity ← value.getObjVal? "identity"
  let b : LogBinding := ⟨key,
    ← value.getObjValAs? String "derivationPath", ⟨← identity.getObjValAs? String "authority",
      ← identity.getObjValAs? String "attempt", ← identity.getObjValAs? String "stream"⟩⟩
  unless bindingJson b == value do throw "invalid log binding"
  return b

/-- Discovery returns every retained binding for the exact key. Reading
requires the caller to select one and the provider to supply the independently
retained evidence again. -/
public structure Reader where
  bindings : LogKey → IO (Array LogBinding)
  lookup : LogBinding → IO (Option (LogBinding × LogObservation))

/-- Neither a supplied identifier nor a matching path constitutes evidence. -/
public def checked (requested retained : LogBinding) (reply : LogObservation) : Option LogObservation :=
  if requested = retained ∧ scopedLogMatches requested.key (.attempt (some retained)) reply then
    some reply
  else none

/-- Even a well-formed receipt from a different stream cannot answer this read. -/
public theorem checked_exact {requested retained reply result}
    (found : checked requested retained reply = some result) :
    requested = retained ∧ result = reply ∧ result.logScope = .attempt requested.identity ∧
    result.log.key = requested.key ∧ result.log.derivationPath = requested.derivationPath := by
  unfold checked at found
  split at found
  · rename_i h
    obtain ⟨rfl, accepted⟩ := h
    obtain ⟨id, scope, bind⟩ := scopedLogMatches_attempt accepted
    cases found
    have key : reply.log.key = requested.key := by
      simp only [scopedLogMatches, Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact accepted.1.1.1.1.1
    exact ⟨rfl, rfl, by rw [scope, congrArg LogBinding.identity (Option.some.inj bind)],
      key, (congrArg LogBinding.derivationPath (Option.some.inj bind)).symm⟩
  · contradiction

/-- An absent binding or payload is unavailable. There is no current-log fallback. -/
public def Reader.readAttemptLog (reader : Reader) (requested : LogBinding) :
    IO (Option LogObservation) := do
  let some (retained, reply) ← reader.lookup requested | return none
  return checked requested retained reply

/-- A disabled port, a missing stream and a failed or incoherent read are
different observations. Only the checked case carries any log bytes. -/
public inductive Observation where
  | unsupported
  | missing
  | unavailable
  | found (reply : LogObservation)

/-- Classify a successful lookup while keeping a crossed reply distinct
from the absence of retained evidence. -/
public def classify (requested : LogBinding) : Option (LogBinding × LogObservation) → Observation
  | none => .missing
  | some (retained, reply) =>
    match checked requested retained reply with
    | none => .unavailable
    | some result => .found result

/-- Invoke only the explicitly mounted historical reader. -/
public def observe (reader : Option Reader) (requested : LogBinding) : IO Observation := do
  let some port := reader | return .unsupported
  let .ok row ← (port.lookup requested).toBaseIO | return .unavailable
  return classify requested row

/-- Archive an observed command stream. Its exit code and the caller's
realization assessment are independent of the bytes. -/
public structure Sink where
  authority : String
  append : LogBinding → UInt32 → Status → String → IO Unit

end Hydra.Jobset.AttemptLogs
