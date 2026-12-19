module

public import HydraEvaluationLaws.Execution.PublishedRelease
public import HydraSystemLaws.Web.Jobsets.PublicationReads.Capture
import all HydraSystemLaws.Web.Jobsets.PublicationReads
import all HydraSystemLaws.Web.Jobsets.PublicationReads.Capture

/-! Compare a whole durable display with a release policy. Each job has
its own joint receipt. All receipts must describe one destination view.
A successful historical verdict cannot supply that observation. -/

namespace Hydra.Web.Jobsets.PublicationReads

open Hydra.Jobset Hydra.Evaluator Hydra.Store
open PublicationEvidence PublicationRefinement

local notation "Input" => Evaluation.InputObservation Nat String (Array String)
local notation "History" => Evaluation.MembershipHistory Journal.Attempt Nat String (Array String)
  (List String) Iets.Job Iets.Diagnostic

/-- Group the registered direct outputs by their full segmented job names. -/
public def registeredJobs (run : DurableReceipt) : Finset (List String) :=
  (run.binding.selections.toList.map Selection.name).toFinset

/-- Once the bundle checks and joint deliveries hold, the registered
answers are usable together and resolve at the displayed paths. Eligibility
requires exactly a matching job inventory, no fatal diagnostic and one
admitted interpretation per job supplying all its displayed rows. Output
names come from registration. Other outputs need not agree. -/
public theorem run_eligible_iff {Fact : Type*}
    {run : DurableReceipt} {evaluation : EvaluationStatus} {builds : Array Build}
    {accounting : DurableEvaluator.Accounting} {message : Option String}
    (success : (displayRun run evaluation builds accounting message).val.status = .succeeded)
    {history : History} {result} (recorded : history run.attempt = some result)
    (source : result.source =
      ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩)
    (job : List String → Iets.Job)
    (member : ∀ n : registeredJobs run, result.discovery.lookup n.val = .present (job n.val))
    {transcript : registeredJobs run → Store.Realization.ChainObservation}
    {origin receiving : registeredJobs run → Receipt}
    (query : ∀ n : registeredJobs run, Joint.Query (request run n.val (job n.val))
      (transcript n) (origin n))
    (checked : ∀ n, matchesBundle n.val (job n.val) (transcript n).terminal.output? builds = true)
    (delivered : ∀ n, Protocol.JointObservation.Delivered Joint.check (query n) (receiving n))
    {view : JobPublication.DestinationObservation Artifact String}
    (coherent : ∀ n, Coherent (receiving n).table view.references view.resolve view.accepted) :
    let chosen := fun n => (query n).selected.result.output
    let names := fun name => ((request run name (job name)).names : Set String)
    let rows := fun name => builds.toList.filter (·.selection.name == name)
    let original : Input :=
      ⟨run.attempt.invocation.toNat, run.binding.source, run.binding.arguments⟩
    AddressedClosure.usable view.references view.resolve view.accepted
      (⋃ n, Set.range (chosen n)) ∧
    (∀ (n : registeredJobs run) (k : names n.val),
      view.resolve (chosen n k).path = some (chosen n k) ∧
      ∀ drv path, (∃ b ∈ rows n.val, b.selection.output = k.val ∧
        b.derivationPath = drv ∧ b.outputPath = path) ↔
        drv = (job n.val).drvPath ∧ path = some (chosen n k).path) ∧
    ∀ (inventory : Set (List String)) (fatal : List String → Iets.Diagnostic → Prop)
      (allowed : Input → Iets.Job →
        Demand Fact (Hydra.Realization.Interpretation String String Artifact))
      (facts : Set Fact),
    chosen ∈ (Release.published history run.attempt result inventory fatal allowed Iets.Job.drvPath
      (fun _ => none) (fun _ => []) names view facts recorded).eligible (registeredJobs run) ↔
      (↑(registeredJobs run) : Set (List String)) = inventory ∧
      (∀ name d, result.discovery.report name = some (.error d) → ¬ fatal name d) ∧
      ∀ n : registeredJobs run, ∃ i ∈ allowed original (job n.val) facts, ∀ b ∈ rows n.val,
        i.output (job n.val).drvPath b.selection.output = b.outputPath.bind view.resolve := by
  intro chosen names rows original
  have usable : AddressedClosure.usable view.references view.resolve view.accepted
      (⋃ n, Set.range (chosen n)) := by
    apply (Release.usable_iUnion view _).mpr
    intro n
    have ok := Protocol.JointObservation.delivered_iff.mp (delivered n)
    unfold Joint.check at ok
    exact checkDestination_usable (query n).selected ok (coherent n)
  have resolved (n : registeredJobs run) (k : names n.val) :
      view.resolve (chosen n k).path = some (chosen n k) := by
    apply resolves (receipt := receiving n) (coherent n)
    change chosen n k ∈ {a | a ∈ (receiving n).roots}
    rw [Joint.roots_eq (delivered n)]
    exact Set.mem_range_self k
  have paths (n : registeredJobs run) (b : Build) (hb : b ∈ rows n.val) (k : names n.val)
      (same : b.selection.output = k.val) :
      b.derivationPath = (job n.val).drvPath ∧ b.outputPath = some (chosen n k).path := by
    obtain ⟨drv, path, _⟩ := (matchesBundle_iff ..).mp (checked n) b hb
    exact ⟨drv, path.trans (by rw [same]; exact (query n).selected.terminalOutputs k)⟩
  refine ⟨usable, ?_, ?_⟩
  · intro n k
    refine ⟨resolved n k, ?_⟩
    intro drv path
    constructor
    · rintro ⟨b, hb, same, rfl, rfl⟩
      exact paths n b hb k same
    · rintro ⟨rfl, rfl⟩
      obtain ⟨b, hb, same⟩ := (selected_outputs success n.val (job n.val) _).mp k.property
      exact ⟨b, hb, same, paths n b hb k same⟩
  intro inventory fatal allowed facts
  rw [Release.mem_published_iff, and_iff_left usable]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun n => ?_
  have outputs := selected_outputs success n.val (job n.val)
  rw [member n]
  simp only [Evaluation.Outcome.present.injEq, exists_eq_left', source,
    Hydra.Realization.mem_admissibleResults_iff, Hydra.Realization.Interpretation.resolveChain_nil,
    Option.some.injEq]
  constructor
  · rintro ⟨i, admitted, supplies⟩
    refine ⟨i, admitted, ?_⟩
    intro b hb
    let k : names n.val := ⟨b.selection.output, (outputs _).mpr ⟨b, hb, rfl⟩⟩
    rw [(paths n b hb k rfl).2, Option.bind_some, resolved n k]
    exact supplies k
  · rintro ⟨i, admitted, supplies⟩
    refine ⟨i, admitted, ?_⟩
    intro k
    obtain ⟨b, hb, same⟩ := (outputs _).mp k.property
    have answer := supplies b hb
    rw [same, (paths n b hb k same).2, Option.bind_some, resolved n k] at answer
    exact answer

end Hydra.Web.Jobsets.PublicationReads
