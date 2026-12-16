module

public import HydraAuthority.GrantProposal
public import HydraEvaluationApi.JournalAuthority
public import HydraEvaluationApi.Profiles.Binding
import HydraNixReportApi.Partition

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
  /-- Derived from the retained bytes on every decode. Never serialized separately. -/
  reportKind : Profiles.ReportKind
  /-- The operation token recorded with the invocation. -/
  operation : ByteArray
  /-- This grant requires an authority-qualified endpoint even after restart. -/
  requiresAuthority : Bool
  deriving DecidableEq

/-- Classify the original binding without interpreting a report or
deciding what evidence a terminal command will require. -/
public def Descriptor.classifyReports (binding : String) : Except String Profiles.ReportKind := do
  match ← IetsInventoryProfile.boundAuthority binding with
  | none => return .ordinary
  | some authority => return .partitioned authority

private def Descriptor.bindingInfo (binding : ByteArray) : Except String (String × Profiles.ReportKind) := do
  let some text := String.fromUTF8? binding
    | throw "evaluation profile binding is not UTF-8"
  return (text, ← classifyReports text)

private def Descriptor.build (attempt : Attempt) (authority profile : String)
    (binding : String × Profiles.ReportKind) (operation : ByteArray) (requiresAuthority : Bool) :
    Except String Descriptor := do
  unless !authority.trimAscii.isEmpty && Profiles.validKey profile do
    throw "evaluation placement requires a journal authority and valid profile"
  let requiresAuthority := requiresAuthority || authority.startsWith JournalAuthority.marker
  if requiresAuthority && !JournalAuthority.valid authority then
    throw "protected evaluation requires a provisioned journal authority"
  unless !binding.1.isEmpty && Profiles.validOperation operation do
    throw "evaluation placement requires a profile binding and operation token"
  unless binding.2.authority?.all (· == authority) do
    throw "mixed evaluation profile belongs to a different journal authority"
  return ⟨attempt, authority, profile, binding.1, binding.2, operation, requiresAuthority⟩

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
  if checked.2.authority?.isSome then throw "evaluator alternatives require ordinary reports"
  return fun authority => build attempt authority profile checked operation true

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y}
    (ok : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => cases ok
  | ok a => exact ⟨a, rfl, ok⟩

private theorem Descriptor.bindingInfo_checked {binding : ByteArray} {info : String × Profiles.ReportKind}
    (ok : bindingInfo binding = .ok info) :
    info.1.toUTF8 = binding ∧ classifyReports info.1 = .ok info.2 := by
  unfold bindingInfo at ok
  split at ok
  case h_2 => cases ok
  rename_i text utf
  obtain ⟨kind, parsed, returned⟩ := bind_ok ok
  cases returned
  refine ⟨?_, parsed⟩
  unfold String.fromUTF8? at utf
  split at utf <;> cases utf
  simp

/-- The checked work preserves its exact inputs. Its report classification
comes from the same bytes that identify the producer journal. -/
public theorem Descriptor.created {attempt : Attempt} {authority profile : String}
    {binding token : ByteArray} {protectedRoute : Bool} {work : Descriptor}
    (ok : create attempt authority profile binding token protectedRoute = .ok work) :
    work.attempt = attempt ∧ work.authority = authority ∧ work.profile = profile ∧
    work.profileBinding.toUTF8 = binding ∧ work.operation = token ∧
    work.requiresAuthority = (protectedRoute || authority.startsWith JournalAuthority.marker) ∧
    work.reportKind.authority?.all (· == work.authority) ∧
    classifyReports work.profileBinding = .ok work.reportKind := by
  unfold Descriptor.create at ok
  obtain ⟨info, parsed, built⟩ := bind_ok ok
  unfold Descriptor.build at built
  dsimp only at built
  split at built
  case isFalse => cases built
  split at built
  case isTrue => cases built
  split at built
  case isFalse => cases built
  split at built
  case isFalse => cases built
  rename_i matching
  cases built
  obtain ⟨bytes, kind⟩ := Descriptor.bindingInfo_checked parsed
  exact ⟨rfl, rfl, rfl, bytes, rfl, rfl, matching, kind⟩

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

/-- Recovery derives the report kind from the retained binding. No
independent classification can enter through the wire descriptor. -/
public theorem Descriptor.decoded_reports {encoded : String} {work : Descriptor}
    (ok : decode encoded = .ok work) :
    work.encode = encoded ∧ classifyReports work.profileBinding = .ok work.reportKind := by
  unfold decode at ok
  obtain ⟨json, _, parsed⟩ := bind_ok ok
  obtain ⟨fields, _, checked⟩ := bind_ok parsed
  dsimp only at checked
  split at checked
  case isFalse => cases checked
  obtain ⟨result, made, returned⟩ := bind_ok checked
  split at returned
  case isFalse => cases returned
  rename_i canonical
  cases returned
  obtain ⟨_, _, _, _, _, _, _, kind⟩ := created made
  exact ⟨eq_of_beq canonical, kind⟩

/-- Interpret an exact grant descriptor at the evaluator boundary. The
decoded work supplies the journal address and Start arguments. Authority
comparisons use the original descriptor in the call. -/
public abbrev DescriptorInterpreter := String → Except String Descriptor

/-- The exact durable call prepared by the existing placement machinery. -/
public abbrev GrantCall := Hydra.GrantProposal.Call UInt64 UInt64 String

end Hydra.Controller.RemoteEvaluationWork
