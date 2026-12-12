module

public import Hydra.Denotation.GrantProposal
public import Hydra.Evaluator.JournalAuthority
public import Hydra.Evaluator.Profiles.Binding
import Hydra.Evaluator.IetsInventoryProfile.Binding

/-! Canonical bytes for the evaluation work accepted by a grant. Check
the original profile, attempt and any inventory partition without invoking
a producer or interpreting the resulting report pages. -/

namespace Hydra.Controller.RemoteEvaluationWork

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt)
open Lean (FromJson Json ToJson fromJson? toJson)

/-- Immutable work to present to the assigned journal authority. -/
public structure Descriptor where
  private mk ::
  /-- The attempt registered for this logical evaluator invocation. -/
  attempt : Attempt
  /-- The configured logical journal authority, stable across reconnects. -/
  authority : String
  /-- The profile selected at registration. -/
  profile : String
  /-- The exact configured profile binding, encoded in UTF-8. -/
  profileBinding : String
  /-- The operation token recorded with the invocation. -/
  operation : ByteArray
  /-- This grant requires an authority-qualified endpoint even after restart. -/
  requiresAuthority : Bool
  deriving DecidableEq

-- Interpret provider-specific partition metadata at the existing descriptor
-- boundary. The scheduling caller only needs to know whether the report
-- format fixes the journal. Ordinary profiles have no such constraint.
private def Descriptor.bindingInfo (binding : ByteArray) : Except String (String × Option String) := do
  let some text := String.fromUTF8? binding
    | throw "evaluation profile binding is not UTF-8"
  let mode ← IetsInventoryProfile.ofBinding text
  return (text, mode.map (·.authority))

private def Descriptor.build (attempt : Attempt) (authority profile : String)
    (binding : String × Option String) (operation : ByteArray) (requiresAuthority : Bool) :
    Except String Descriptor := do
  unless !authority.trimAscii.isEmpty && Profiles.validKey profile do
    throw "evaluation placement requires a journal authority and valid profile"
  let requiresAuthority := requiresAuthority || authority.startsWith JournalAuthority.marker
  if requiresAuthority && !JournalAuthority.valid authority then
    throw "protected evaluation requires a provisioned journal authority"
  unless !binding.1.isEmpty && Profiles.validOperation operation do
    throw "evaluation placement requires a profile binding and operation token"
  unless binding.2.all (· == authority) do
    throw "mixed evaluation profile belongs to a different journal authority"
  return ⟨attempt, authority, profile, binding.1, operation, requiresAuthority⟩

/-- Validate an original producer binding before offering it to the planner. -/
public def Descriptor.create (attempt : Attempt) (authority profile : String)
    (binding operation : ByteArray) (requiresAuthority := false) : Except String Descriptor := do
  build attempt authority profile (← bindingInfo binding) operation requiresAuthority

/-- Decode shared inputs once for a roster of alternative journals. Ordinary
report encoding is required even when the roster contains just one entry.
Each constructed option still checks its provisioned authority. -/
public def Descriptor.forRoster (attempt : Attempt) (profile : String)
    (binding operation : ByteArray) : Except String (String → Except String Descriptor) := do
  let checked ← bindingInfo binding
  if checked.2.isSome then throw "evaluator alternatives require ordinary reports"
  return fun authority => build attempt authority profile checked operation true

private theorem Descriptor.bindingInfo_bytes {binding : ByteArray} {info : String × Option String}
    (ok : bindingInfo binding = .ok info) : info.1.toUTF8 = binding := by
  unfold bindingInfo at ok
  split at ok
  case h_2 => cases ok
  rename_i text utf
  cases parsed : IetsInventoryProfile.ofBinding text with
  | error why => rw [parsed] at ok; cases ok
  | ok mode =>
    rw [parsed] at ok
    cases ok
    unfold String.fromUTF8? at utf
    split at utf <;> cases utf
    simp

/-- The expected report source incorporates the exact immutable operation. -/
public def Descriptor.source (descriptor : Descriptor) : ByteArray :=
  Profiles.journalBinding descriptor.profileBinding.toUTF8 (some descriptor.operation)

private structure Encoded where
  invocation : UInt64
  attempt : UInt64
  authority : String
  profile : String
  profileBinding : String
  operation : Array Nat
  deriving FromJson, ToJson

/-- The exact string committed by the existing grant stores. -/
public def Descriptor.encode (descriptor : Descriptor) : String :=
  let fields := toJson (⟨descriptor.attempt.invocation, descriptor.attempt.number, descriptor.authority,
    descriptor.profile, descriptor.profileBinding, descriptor.operation.data.map UInt8.toNat⟩ : Encoded)
  -- Preserve the original bytes for ordinary grants. Older canonical
  -- decoders reject the extra field on any protected attempt.
  if descriptor.requiresAuthority then (fields.setObjVal! "requiresAuthority" (toJson true)).compress
  else fields.compress

/-- Interpret one canonical retained work descriptor. -/
public def Descriptor.decode (encoded : String) : Except String Descriptor := do
  let json ← Json.parse encoded
  let fields : Encoded ← fromJson? json
  let requiresAuthority := (json.getObjValAs? Bool "requiresAuthority").toOption.getD false
  unless fields.operation.all (· < 256) do throw "invalid evaluation operation byte"
  let descriptor ← create ⟨fields.invocation, fields.attempt⟩ fields.authority fields.profile
    fields.profileBinding.toUTF8 ⟨fields.operation.map UInt8.ofNat⟩ requiresAuthority
  unless descriptor.encode == encoded do throw "noncanonical evaluation work descriptor"
  return descriptor

/-- Interpret an exact grant descriptor at the evaluator boundary. The
decoded work supplies the journal address and Start arguments. Authority
comparisons use the original descriptor in the call. -/
public abbrev DescriptorInterpreter := String → Except String Descriptor

/-- The exact durable call prepared by the existing placement machinery. -/
public abbrev GrantCall := Hydra.GrantProposal.Call UInt64 UInt64 String

end Hydra.Controller.RemoteEvaluationWork
