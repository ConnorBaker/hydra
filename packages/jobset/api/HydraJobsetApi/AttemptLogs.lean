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

namespace Discovery

/-- Discovery addresses an explicit build step with a nonblank subject. -/
public abbrev StepKey := { key : LogKey // key.step.any (fun step => !step.subject.trimAscii.isEmpty) }

/-- An offered stream belongs to this exact step and has an opaque identity. -/
public def bindingMatches (key : StepKey) (binding : LogBinding) : Bool :=
  decide (binding.key = key.val) && key.val.step.any (·.subject == binding.derivationPath) &&
    !binding.identity.authority.trimAscii.isEmpty && !binding.identity.attempt.trimAscii.isEmpty &&
    !binding.identity.stream.trimAscii.isEmpty

/-- Each physical stream may appear once in a response. An empty collection
reports that the reader returned no retained bindings for this step. -/
public def valid (key : StepKey) (rows : Array LogBinding) : Bool :=
  rows.all (bindingMatches key) && decide (rows.toList.map (·.identity)).Nodup

/-- Discovery outcomes at the requested step. -/
public inductive Result (key : StepKey) where
  /-- This listener has no discovery reader. -/
  | unsupported
  /-- The reader failed or did not return a coherent set of bindings. -/
  | unavailable
  /-- The reader returned an exact list of bindings, possibly empty. -/
  | found (bindings : { rows : Array LogBinding // valid key rows })

/-- Read only the mounted discovery port. A crossed or ambiguous reply
fails as a whole, so a contradictory port cannot appear as an empty archive. -/
public def observe (reader : Option Reader) (key : StepKey) : IO (Result key) := do
  let some port := reader | return .unsupported
  let .ok rows ← (port.bindings key.val).toBaseIO | return .unavailable
  if h : valid key rows then return .found ⟨rows, h⟩ else return .unavailable

/-- A checked discovery response can only offer the requested step. -/
public theorem exactKey {key : StepKey} {rows : Array LogBinding}
    (accepted : valid key rows) {binding : LogBinding} (member : binding ∈ rows) :
    binding.key = key.val ∧ key.val.step.any (·.subject == binding.derivationPath) = true := by
  simp only [valid, Bool.and_eq_true] at accepted
  have matched := Array.all_eq_true_iff_forall_mem.mp accepted.1 binding member
  simp only [bindingMatches, Bool.and_eq_true, decide_eq_true_eq] at matched
  exact matched.1.1.1

end Discovery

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
