module

public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraAdmission.LiveAdmission.Placement
public import HydraAdmission.RemoteEvaluationWork.Descriptor
public import HydraRegistryRealizationApi.RealizationRegistration
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraFoundation.Config
import HydraFoundation.Hex
import all Lean.Data.Json.Basic

/-! Relate registered named launch alternatives to the selection that
owns the completion key, before planning and during proposal recovery. -/

public section

namespace Hydra.Controller.DurableQueue

open Hydra.Agent.LaunchDescriptor
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Lean (Json FromJson fromJson?)

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

/-- A first-grant proposal must repeat an entire registered alternative. -/
def hasExactOffer (offers : Array Offer) (call : Hydra.GrantProposal.Call UInt64 UInt64 String) : Bool :=
  call.request.expected.isNone && offers.any (fun offer =>
    offer.operation == call.operation && offer.claimant == call.request.claimant &&
    offer.descriptor == call.request.descriptor)

namespace RealizationEnrollment

/-- The part of a headless report paired with one launch. Replacement
producers can have a different attempt from the parent registration. -/
structure Citation where
  /-- Attribute path of the selected job in the evaluation. -/
  name : List String
  /-- Decimal representation of the registered selection ordinal. -/
  ordinal : String
  /-- Name of the output selected for realization. -/
  output : String
  /-- Derivation path supplied by the evaluation. -/
  derivation : String
  /-- Reported output names and their paths, where known. -/
  outputs : Array (String × Option String)
  /-- Store named as the source of the derivation. -/
  originStore : String
  deriving FromJson

/-- Compare only the producer coordinates present in the charged evaluator work.
Its operation token is part of the journal source, distinct from the ledger operation. -/
def cites (reference : Json) (work : RemoteEvaluationWork.Descriptor) : Bool :=
  (reference.getObjValAs? String "invocation").toOption == some (toString work.attempt.invocation) &&
  (reference.getObjValAs? String "attempt").toOption == some (toString work.attempt.number) &&
  (reference.getObjValAs? String "authority").toOption == some work.authority &&
  ((reference.getObjValAs? String "binding").toOption.bind Hex.decode) == some work.source

/-- A producer may differ from the parent registration. Compare against the
independent charged evaluator descriptor wherever that evidence is retained.
Managed selections must retain it even after evaluator replacement. -/
private def checkProducer (json : Json) : Except String Unit :=
  Hydra.Config.decodeObj json fun fields =>
    match fields.get? "firstEvaluation" with
    | none =>
      Hydra.Config.Validate.guard
        (!fields.contains "managedEvaluation" && !fields.contains "predecessorEvaluation")
        "missing selected evaluator"
    | some raw =>
      (Hydra.Config.Validate.ofExcept (fromJson? (α := UInt64 × String × String) raw)).andThen
        fun (_, descriptor, _) =>
          (Hydra.Config.Validate.ofExcept
            (RemoteEvaluationWork.NamedCapacity.interpret descriptor)).andThen fun work =>
              Hydra.Config.fieldWith fields "headlessReport" fun reference =>
                Hydra.Config.Validate.guard (cites reference work)
                  "report citation differs from its evaluator"

/-- No citation is required for direct enrollments. A malformed citation
cannot be interpreted as a direct enrollment. -/
def citation (json : Json) : Except String (Option Citation) := do
  checkProducer json
  Hydra.Config.decodeObj json (Hydra.Config.optField · "headlessReport")

/-- When the registration carries evaluator evidence, a successful citation
check identifies its exact producer attempt, authority and effective input bytes. -/
def Attributed (json : Json) : Prop :=
  ∀ raw, json.getObjVal? "firstEvaluation" = .ok raw →
    ∃ claimant descriptor line work reference,
      fromJson? (α := UInt64 × String × String) raw = .ok (claimant, descriptor, line) ∧
      RemoteEvaluationWork.NamedCapacity.interpret descriptor = .ok work ∧
      json.getObjVal? "headlessReport" = .ok reference ∧
      (reference.getObjValAs? String "invocation").toOption = some (toString work.attempt.invocation) ∧
      (reference.getObjValAs? String "attempt").toOption = some (toString work.attempt.number) ∧
      (reference.getObjValAs? String "authority").toOption = some work.authority ∧
      ((reference.getObjValAs? String "binding").toOption.bind Hex.decode) = some work.source

theorem attributed {json report} (ok : citation json = .ok report) : Attributed json := by
  intro raw first
  unfold citation checkProducer Hydra.Config.decodeObj at ok
  cases json <;> simp [Json.getObjVal?] at first
  rename_i fields
  cases hFirst : fields.get? "firstEvaluation" with
  | none => simp [hFirst] at first
  | some raw' =>
    rw [hFirst] at first
    cases first
    simp only [Json.getObj?, bind, Except.bind, Pure.pure, Except.pure,
      Hydra.Config.Validate.ofExcept, Hydra.Config.Validate.andThen,
      Hydra.Config.Validate.toExceptString, Hydra.Config.Validate.toExcept] at ok
    rw [hFirst] at ok
    dsimp only at ok
    cases parsed : fromJson? (α := UInt64 × String × String) raw with
    | error => rw [parsed] at ok; cases ok
    | ok tuple =>
      obtain ⟨claimant, descriptor, line⟩ := tuple
      rw [parsed] at ok
      dsimp only at ok
      cases decoded : RemoteEvaluationWork.NamedCapacity.interpret descriptor with
      | error => rw [decoded] at ok; cases ok
      | ok work =>
        rw [decoded] at ok
        dsimp only at ok
        unfold Hydra.Config.fieldWith at ok
        cases hRef : fields.get? "headlessReport" with
        | none =>
          rw [hRef] at ok
          simp [Hydra.Config.Validate.fail] at ok
        | some reference =>
          rw [hRef] at ok
          dsimp only at ok
          cases accepted : cites reference work with
          | false =>
            simp [accepted, Hydra.Config.Validate.guard, Hydra.Config.Validate.mapErrors] at ok
          | true =>
            refine ⟨claimant, descriptor, line, work, reference, rfl, decoded, ?_, ?_⟩
            · simp [Json.getObjVal?, hRef]; rfl
            · simpa only [cites, Bool.and_eq_true, beq_iff_eq, and_assoc] using accepted

/-- The registered selection and the exact launch agree on the selected
entry, including whether the evaluation supplied a path. -/
def Citation.matchesWork (report : Citation) (intent : SelectedIntent) (work : Expected) : Bool :=
  report.name == intent.origin.name && report.ordinal == toString intent.ordinal &&
    report.output == intent.origin.selection && report.output == work.outputName &&
    report.derivation == work.derivationPath &&
    work.originStore == some report.originStore &&
    report.outputs.filter (·.1 == work.outputName) == #[(work.outputName, work.outputPath)]

private def agrees (intent : SelectedIntent) (report : Citation) (descriptor : String) : Bool :=
  match NamedCapacity.interpret descriptor with
  | .ok (_, work) => report.matchesWork intent work
  | .error _ => false

/-- A cited job must have a matching exact launch. Direct enrollments
can use opaque selection identities, including a destination or policy. -/
def filter (intent : SelectedIntent) (report : Option Citation) (offers : Array Offer) :
    Array Offer :=
  match report with
  | none => offers
  | some c => offers.filter fun p => agrees intent c p.descriptor

/-- The exact first-grant check on filtered placements retains the original
operation, claimant and charged descriptor and enforces the citation. -/
theorem exact_offer_iff (intent : SelectedIntent) (report : Citation) (offers : Array Offer)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) :
    hasExactOffer (filter intent (some report) offers) call = true ↔
      call.request.expected = none ∧
      (∃ p ∈ offers, p.operation = call.operation ∧ p.claimant = call.request.claimant ∧
        p.descriptor = call.request.descriptor) ∧
      ∃ inner work, NamedCapacity.interpret call.request.descriptor = .ok (inner, work) ∧
        report.name = intent.origin.name ∧ report.ordinal = toString intent.ordinal ∧
        report.output = intent.origin.selection ∧ report.output = work.outputName ∧
        report.derivation = work.derivationPath ∧ work.originStore = some report.originStore ∧
        report.outputs.filter (·.1 == work.outputName) = #[(work.outputName, work.outputPath)] := by
  have agree : agrees intent report call.request.descriptor = true ↔
      ∃ inner work, NamedCapacity.interpret call.request.descriptor = .ok (inner, work) ∧
        report.matchesWork intent work = true := by
    unfold agrees
    cases NamedCapacity.interpret call.request.descriptor with
    | error => simp
    | ok pair => cases pair; simp
  simp only [Citation.matchesWork, Bool.and_eq_true, beq_iff_eq, and_assoc] at agree
  rw [← agree]
  simp only [hasExactOffer, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Array.any_eq_true, beq_iff_eq, filter]
  constructor
  · rintro ⟨initial, i, hi, ⟨op, who⟩, same⟩
    obtain ⟨member, ok⟩ := Array.mem_filter.mp (Array.getElem_mem hi)
    exact ⟨initial, ⟨_, member, op, who, same⟩, same ▸ ok⟩
  · rintro ⟨initial, ⟨p, member, op, who, same⟩, ok⟩
    have kept : p ∈ offers.filter (fun p => agrees intent report p.descriptor) :=
      Array.mem_filter.mpr ⟨member, by simpa only [same]⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp kept
    exact ⟨initial, i, hi, ⟨op, who⟩, same⟩

end RealizationEnrollment
end Hydra.Controller.DurableQueue
