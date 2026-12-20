module

public import HydraFoundationProof.WP

public import HydraNixApi.Report
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.Capacity.Placements
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraRegistryLaws.Execution.RealizationRegistration
import all HydraQueueLaws.Registry.ReportMaterialization.Recovery
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraRegistryLaws.Execution.RealizationRegistration

/-! Relate a confirmed producer receipt to a later realization alternative.
The authorities may use independent histories and generation numbers. -/

namespace Hydra.Controller.DurableQueue.ReportAssociation

open Hydra.Completion Hydra.Evaluator Hydra.Controller.ReportMaterialization
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.Protocol.ReportMaterialization (recorded)
open RealizationEnrollment (Citation)

local notation "Row" => Journal.ReportAt (Iets.Report × String)
open Hydra.WP
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String

/-- The original evaluator comparison, including its independent authority.
A replacement producer need not have the registered parent attempt. -/
public structure Producer (Evaluation : Type) where
  /-- Protected history that issued the evaluation grant. -/
  authority : Evaluation
  /-- Exact generation, operation, claimant and charged evaluator work. -/
  call : Call
  /-- Assignment returned for that comparison. -/
  assignment : Nat

/-- A positive lookup is scoped by the realization authority and generation.
The retained association is independent of the work decoded from the report. -/
public abbrev Lookup (Evaluation Realization : Type) :=
  Realization → Key → Option (Producer Evaluation × SelectedIntent)

variable {E R : Type}

/-- The provider must preserve the child registry and faithfully project
the protected producer association into the same by-key answer. -/
public def Faithful (read : Lookup E R) (links : R → Key → Option (Producer E))
    (view : World → Model → Prop) (finish : World) (owner : R) : Prop :=
  ∀ prior, view finish prior → ∀ key parent item,
    read owner key = some (parent, item) →
      links owner key = some parent ∧
      ∃ now, now.Valid ∧ Runtime.Keeps prior now ∧ recorded now item key

/-- A cited first-grant candidate from one retained enrollment. The provider
supplies both the parent assignment and the selected intent at this key. -/
public def Eligible (read : Lookup E R) (owner : R) (parent : Producer E)
    (limits : Array ResourceReservation.Limit) (child : Call) (item : SelectedIntent)
    (report : Citation) (offers : Array Offer) : Prop :=
  read owner child.key = some (parent, item) ∧
  (∃ text json, String.fromUTF8? item.evidence = some text ∧ Lean.Json.parse text = .ok json ∧
    (Capacity.Mode.named limits).decodePlacements json = .ok offers ∧
    RealizationEnrollment.citation json = .ok (some report)) ∧
  hasExactOffer (RealizationEnrollment.filter item (some report) offers) child = true

/-- Observation supplied by the producer. Earlier diagnostics at this name
also exclude firstness. The original line stays with the parsed answer. -/
public def First (rows : List Row) (item : SelectedIntent) (job : Iets.Job) : Prop :=
  ∃ earlier row later, rows = earlier ++ row :: later ∧ earlier.length = item.ordinal ∧
    item.origin.name ∉ earlier.map (·.report.1.name) ∧ row.report.1.name = item.origin.name ∧
    row.ordinal = item.ordinal ∧ row.report.1.result = .ok job

/-- Transfer the original report witness through an ordered registration
receipt and a later checked alternative. The producer proof can be the
first occurrence on an open page. No journal append or worker Start is needed. -/
public theorem eligible {registry : Writer} {start finish : World}
    {pairs : List (SelectedIntent × Key)} {initial : Model} {view : World → Model → Prop}
    {read : Lookup E R} {links : R → Key → Option (Producer E)} {owner : R}
    {issued observed : Producer E} {original item : SelectedIntent} {child : Call}
    {report : Citation} {offers : Array Offer} {limits : Array ResourceReservation.Limit}
    {stream : Producer E → List Row} {job : Iets.Job} {index : Nat}
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) start pairs finish)
    (atIndex : pairs[index]? = some (original, child.key))
    (source : First (stream issued) original job)
    (codec : ∀ text json citation, String.fromUTF8? original.evidence = some text →
      Lean.Json.parse text = .ok json → RealizationEnrollment.citation json = .ok (some citation) →
        citation.derivation = job.drvPath ∧ citation.outputs = job.outputs)
    (attached : links owner child.key = some issued)
    (beginning : view start initial)
    (sound : Runtime.Reflects view registry (fun _ _ => pure ()))
    (lookup : Faithful read links view finish owner)
    (accepted : Eligible read owner observed limits child item report offers) :
    issued = observed ∧ original = item ∧ First (stream observed) item job ∧
    child.request.expected = none ∧
    (∃ p ∈ offers, p.operation = child.operation ∧ p.claimant = child.request.claimant ∧
      p.descriptor = child.request.descriptor) ∧
    ∃ inner work, Hydra.Agent.LaunchDescriptor.NamedCapacity.interpret child.request.descriptor =
        .ok (inner, work) ∧
      report.name = original.origin.name ∧ report.ordinal = toString original.ordinal ∧
      original.origin.selection = work.outputName ∧ job.drvPath = work.derivationPath ∧
      work.originStore = some report.originStore ∧
      job.outputs.filter (·.1 == work.outputName) = #[(work.outputName, work.outputPath)] := by
  obtain ⟨answer, ⟨text, json, raw, parsed, _, cited⟩, checked⟩ := accepted
  obtain ⟨prior, represented, _, receipts⟩ := calls.retained beginning sound
  obtain ⟨association, now, valid, kept, later⟩ := lookup prior represented _ _ _ answer
  have parent := Option.some.inj (attached.symm.trans association)
  have earlier := kept _ _ (receipts _ (List.mem_of_getElem? atIndex))
  have same := valid.2 original.origin item.origin _ _ earlier later rfl
  have exactItem : original = item := by
    unfold recorded at earlier later
    change now.bindings original.origin = _ at earlier
    rw [same, later] at earlier
    obtain ⟨ordinal, bytes, _⟩ := Hydra.Realization.Registration.Binding.mk.inj (Option.some.inj earlier)
    cases original
    cases item
    exact Hydra.Realization.Registration.Intent.mk.injEq .. |>.mpr ⟨same, ordinal.symm, bytes.symm⟩
  subst item observed
  obtain ⟨drv, outputs⟩ := codec text json report raw parsed cited
  obtain ⟨fresh, alternative, inner, work, decoded, name, ordinal, selection, output, path, store, inventory⟩ :=
    (RealizationEnrollment.exact_offer_iff ..).mp checked
  exact ⟨rfl, rfl, source, fresh, alternative, inner, work, decoded, name, ordinal,
    selection.symm.trans output, drv.symm.trans path, store, outputs ▸ inventory⟩

/-- Changing only the producer assignment leaves the complete child
enrollment check unchanged. The same lookup cannot attest that other parent. -/
public theorem crossed_assignment {read : Lookup E R} {owner : R} {parent : Producer E}
    {limits : Array ResourceReservation.Limit} {child : Call} {item : SelectedIntent}
    {report : Citation} {offers : Array Offer}
    (accepted : Eligible read owner parent limits child item report offers) :
    hasExactOffer (RealizationEnrollment.filter item (some report) offers) child = true ∧
    ¬ Eligible read owner {parent with assignment := parent.assignment + 1}
      limits child item report offers := by
  refine ⟨accepted.2.2, fun crossed => ?_⟩
  have eq := congrArg (fun pair => pair.1.assignment)
    (Option.some.inj (accepted.1.symm.trans crossed.1))
  exact Nat.ne_of_lt (Nat.lt_succ_self _) eq

end Hydra.Controller.DurableQueue.ReportAssociation
