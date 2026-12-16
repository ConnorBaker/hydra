module

public import HydraEvaluationApi.Journal
public import Lean.Data.Json

/-! The immutable bytes retained for a profile and the caller's operation.
This interface checks identities without choosing or starting a producer.
A provider resolves its executable and interprets any descriptor before Start. -/

namespace Hydra.Evaluator.Profiles

open Lean Journal

/-- Which reports the retained profile permits a consumer to read. -/
public inductive ReportKind where
  /-- Ordinary reports can be placed on any otherwise eligible journal. -/
  | ordinary
  /-- A partition fixes its journal before placement. -/
  | partitioned (authority : String)
  deriving DecidableEq, Repr

/-- The journal constraint imposed by the report format. -/
public def ReportKind.authority? : ReportKind → Option String
  | .ordinary => none
  | .partitioned authority => some authority

/-- The inputs to a single evaluation profile, supplied at service construction. -/
public structure Profile where
  key : String
  source : String
  evaluationArgs : Array String := #[]
  /-- Optional producer configuration that must agree exactly before a start
  can run. Its meaning is specified by the caller of the profile service. -/
  bindingDescriptor : Option Json := none
  deriving ToJson

public instance : FromJson Profile where
  fromJson? json := do
    let fields ← json.getObj?
    let evaluationArgs ← (fields.get? "evaluationArgs").mapM (fromJson? (α := Array String))
    let bindingDescriptor := match fields.get? "bindingDescriptor" with
      | some .null => none
      | value => value
    return {
      key := ← json.getObjValAs? String "key"
      source := ← json.getObjValAs? String "source"
      evaluationArgs := evaluationArgs.getD #[]
      bindingDescriptor }

/-- The configured profile values recorded by the journal and available through
report pages. The operator supplies a stable executable, source, and evaluation
environment for the intended observation interval. -/
public def Profile.binding (profile : Profile) (executable : String) : ByteArray :=
  let fields := [
    ("profile", toJson profile.key), ("source", toJson profile.source),
    ("evaluationArgs", toJson profile.evaluationArgs), ("executable", toJson executable)
  ]
  let fields := fields ++ (profile.bindingDescriptor.map fun value => ("bindingDescriptor", value)).toList
  (Json.mkObj fields).compress.toUTF8

/-- Profile keys are opaque UTF-8 text with a small fixed wire bound. -/
public def validKey (key : String) : Bool :=
  !key.trimAscii.isEmpty && key.utf8ByteSize ≤ 256

/-- The opaque registration token supplied by the authority that first retained
the operation. Exact retries use the retained token. -/
public def validOperation (operation : ByteArray) : Bool :=
  operation.size == 32

/-- Namespace the journal binding for an attributed operation. The NUL prefix
separates attributed bindings from the configured profile's JSON. A valid
operation token has a fixed width, so it and the exact profile bytes can be
compared independently by comparing the stored binding. -/
public def journalBinding (profileBinding : ByteArray) (operation : Option ByteArray) : ByteArray :=
  match operation with
  | none => profileBinding
  | some token => ByteArray.empty.push 0 ++ "hydra.jobset-operation.v1".toUTF8 ++ token ++ profileBinding

/-- Equal attributed bindings give both the same operation and the same profile. -/
public theorem journalBinding_attributed_eq {profile₁ profile₂ token₁ token₂ : ByteArray}
    (size₁ : validOperation token₁) (size₂ : validOperation token₂)
    (binding : journalBinding profile₁ (some token₁) = journalBinding profile₂ (some token₂)) :
    profile₁ = profile₂ ∧ token₁ = token₂ := by
  have first : token₁.size = 32 := by simpa [validOperation] using size₁
  have second : token₂.size = 32 := by simpa [validOperation] using size₂
  have body : token₁ ++ profile₁ = token₂ ++ profile₂ := by
    simpa only [journalBinding, ByteArray.append_assoc, ByteArray.append_right_inj] using binding
  have data := congrArg ByteArray.data body
  simp only [ByteArray.data_append] at data
  obtain ⟨token, profile⟩ := Array.append_inj data (first.trans second.symm)
  exact ⟨ByteArray.ext profile, ByteArray.ext token⟩

/-- The profile and attempt selected by a start caller. -/
public structure Request where
  attempt : Attempt
  profile : String
  deriving DecidableEq, Repr

/-- The meaning of a successful start reply. -/
public inductive Admission where
  /-- The worker observed the first successful journal begin for this binding.
  The capture task can proceed from that begin. -/
  | admitted
  /-- An exact binding was already present. Its producer is not restarted. -/
  | existing
  deriving DecidableEq, Repr

/-- Evidence available before reading an evaluator journal. A matching
observation alone gives no receipt for Start or guarantee of prior history. -/
public inductive Opening where
  /-- The evaluator answered Start. -/
  | admission (answer : Admission)
  /-- A read confirmed the expected journal without a Start reply. -/
  | observed
  deriving DecidableEq, Repr

/-- The configured profile did not authorize a new capture under this attempt. -/
public inductive Refusal where
  | unknownProfile
  /-- The caller's expected binding differs from the configured profile. -/
  | bindingMismatch
  /-- Operation attribution requires a valid token and expected profile binding. -/
  | invalidOperation
  /-- The attempt already has another binding in the journal. -/
  | bindingConflict
  deriving DecidableEq, Repr

end Hydra.Evaluator.Profiles
