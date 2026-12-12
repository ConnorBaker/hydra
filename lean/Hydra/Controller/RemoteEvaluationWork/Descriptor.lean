module

public import Hydra.Denotation.GrantProposal
public import Hydra.Evaluator.JournalAuthority
public import Hydra.Evaluator.Profiles.Binding
public import Hydra.Evaluator.IetsInventoryProfile.Binding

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

/-- Validate an original producer binding before offering it to the planner. -/
public def Descriptor.create (attempt : Attempt) (authority profile : String)
    (binding operation : ByteArray) (requiresAuthority := false) : Except String Descriptor := do
  unless !authority.trimAscii.isEmpty && Profiles.validKey profile do
    throw "evaluation placement requires a journal authority and valid profile"
  let requiresAuthority := requiresAuthority || authority.startsWith JournalAuthority.marker
  if requiresAuthority && !JournalAuthority.valid authority then
    throw "protected evaluation requires a provisioned journal authority"
  let some profileBinding := String.fromUTF8? binding
    | throw "evaluation profile binding is not UTF-8"
  unless !profileBinding.isEmpty && Profiles.validOperation operation do
    throw "evaluation placement requires a profile binding and operation token"
  let mode ← IetsInventoryProfile.ofBinding profileBinding
  unless mode.all (·.authority == authority) do
    throw "mixed evaluation profile belongs to a different journal authority"
  return ⟨attempt, authority, profile, profileBinding, operation, requiresAuthority⟩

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
