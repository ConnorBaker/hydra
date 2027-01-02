module
public import HydraWeb.Jobsets.NamedPublication
public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.NamedQueue
public import HydraWeb.Jobsets.CatalogSql
public import HydraWebLocalLaws.Jobsets
import HydraFoundationProof.WP
import all HydraWeb.Jobsets.NamedPublication
import all HydraWeb.Jobsets.Publication
import all HydraWeb.Jobsets.NamedQueue.Core
import all HydraWeb.Jobsets.CatalogSql

namespace Hydra.Web.Jobsets.NamedPublication
open Hydra.Controller Hydra.Completion
local notation "World" => ST.Internal.Void IO.RealWorld

/-- A successful optional observation consults the registration and original
checkpoint in order, then requests this exact winner at the configured
receiver. Faithful protected storage and reader interpretation are separate. -/
public theorem read_confirmed {cap : Capability} {sqlite db : System.FilePath} {cfg : NamedQueue.Config}
    {lineage : LedgerLineage} {scope : String} {run : DurableReceipt} {grant : NamedQueue.EvaluationGrant}
    {intent : RealizationHandoff.SelectedIntent} {q : NamedResult.Query} {r : NamedResult.Result q}
    {deadline : Nat} {s t : World} {pub : Hydra.Jobset.Publication}
    (success : (bind cap sqlite db cfg lineage scope).read run grant intent q r deadline s =
      ⟨some pub, t⟩) :
    ∃ raw registered citation evidence a b c clock root,
      registration sqlite db run s = .ok raw a ∧
      NamedDelivery.SQLite.Registration.read sqlite db cfg.ledger lineage.identity scope cfg.resourceLimits
        run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
        q.selection.name q.selection.output a = .ok (citation, evidence, registered) b ∧ (registered == raw) = true ∧
      NamedQueue.citedReport run grant.authority grant.operation grant.assignment
        { intent with evidence := (Lean.Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 } =
        .ok (q.derivationPath, q.outputs) ∧
      citation.request = q.key.request ∧ citation.generation = q.key.generation ∧
      IO.monoMsNow b = ⟨clock, c⟩ ∧ 0 < deadline - clock ∧
      cap.reader (deadline - clock) {
        selection := ⟨db.toString, run.scope.1, run.scope.2, run.triggerId,
          toString run.attempt.invocation, q.selection.name, q.selection.output⟩
        attempt := run.attempt.number, citation, evidence, winner := r.handle, receiver := cap.receiver
        workerPath := some r.evidence.outputPath, registration := some raw } c = ⟨.observed root, t⟩ ∧
      root.path = r.evidence.outputPath ∧ pub = ⟨cap.receiver, true, none⟩ := by
  open Hydra.WP Std.WP in
  have ok : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s = .ok (some pub) t := by
    change ((fun e : Except IO.Error (Option Jobset.Publication) => e.toOption.join) <$>
      (observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline).toBaseIO) s = ⟨some pub, t⟩ at success
    rw [BaseIO.map_eq, EIO.toBaseIO_eq] at success
    rcases hobs : observe cap sqlite db cfg lineage.identity scope run grant intent q r deadline s with _ | (_ | _) <;>
      rw [hobs] at success <;> cases success; rfl
  apply Triple.of_OptionT_some ok; set_option experimental.vcgen true in (vcgen; subst_vars)
  · obtain ⟨_, hw1⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) _) s = _›
    obtain ⟨h2, hw2⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == raw) = true)) _ = _›
    obtain ⟨h3, hw3⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ && citation.offers.contains _ = true))) _ = _›
    obtain ⟨h4, hw4⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((remaining != 0) = true)) _ = _›
    obtain ⟨h5, hw5⟩ := OptionT.guard_some ‹OptionT.run (guard (f := OptionT (EIO IO.Error)) ((_ == r.evidence.outputPath) = true)) _ = _›
    simp only [OptionT.lift_some_iff, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at *
    obtain ⟨hcit_ok, hwcit⟩ := IO.ofExcept_ok ‹IO.ofExcept (NamedQueue.citedReport run grant.authority grant.operation grant.assignment _) _ = _›
    subst hw1 hw2 hwcit hw3 hw4 hw5; rcases h3 with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hcr⟩, hcg⟩, _⟩, _⟩, _⟩
    exact ⟨_, _, _, _, _, _, _, _, _, ‹registration _ _ _ _ = _›,
      ‹NamedDelivery.SQLite.Registration.read _ _ _ _ _ _ _ _ _ _ _ _ _ = _›, h2, hcit_ok,
      hcr, hcg, ‹IO.monoMsNow _ = _›, Nat.pos_of_ne_zero h4, ‹cap.reader _ _ _ = _›, h5, trivial⟩
end Hydra.Web.Jobsets.NamedPublication

namespace Hydra.Web.Jobsets.Publication
open Hydra.Completion Hydra.Store
open Hydra.Completion.GrantRecovery (Dispatch)

/-- A successful projection neither drops nor reorders roots. Every row
keeps its original decision and selection and displays exactly its own
receiving path and destination. Equal paths do not collapse two rows. -/
public theorem display_supported {destination requests history receipt builds}
    (shown : display destination requests history receipt = some builds) :
    receipt.scope.destination = destination ∧
    builds.size = history.size ∧ builds.size = receipt.roots.size ∧
      ∀ (i : Nat) (h : i < builds.size) (j : i < history.size) (k : i < receipt.roots.size),
        builds[i] = { history[i] with
          outputPath := some receipt.roots[i].path
          publication := some ⟨destination, true, none⟩ } := by
  simp only [display, Option.dite_none_right_eq_some, Option.ite_some_none_eq_some] at shown
  obtain ⟨⟨roots, rows, same, _⟩, _, rfl⟩ := shown
  exact ⟨same, by simp [rows, roots], by simp [rows, roots], fun i h j k => by rw [Array.getElem_zipWith]⟩

/-- Each row answers the request at that position. A cached success and
an evaluator literal can rule out a path but cannot supply it. -/
public theorem display_registered {destination requests history receipt builds}
    (shown : display destination requests history receipt = some builds) :
    requests.size = builds.size ∧ ∀ (i : Nat) (h : i < requests.size) (k : i < builds.size),
      let r := requests[i]
      builds[i].selection = ⟨r.work.name, r.work.output⟩ ∧ builds[i].status = .succeeded ∧
      builds[i].derivationPath = r.work.derivationPath ∧
      (∀ cached ∈ r.cached.bind Except.toOption, builds[i].outputPath = some cached.path) ∧
      ∀ literal ∈ r.work.reportedPath, builds[i].outputPath = some literal := by
  simp only [display, Option.dite_none_right_eq_some, Option.ite_some_none_eq_some] at shown
  obtain ⟨⟨roots, rows, _⟩, aligned, rfl⟩ := shown
  refine ⟨by simp [roots, rows], fun i h k => ?_⟩; rw [Array.getElem_zipWith]
  simp only [Option.all_eq_true, beq_iff_eq] at aligned
  obtain ⟨sel, ok, drv, cached, literal⟩ := aligned i h
  exact ⟨sel, ok, drv, fun x hx => congrArg some (cached x hx).symm,
    fun x hx => congrArg some (literal x hx).symm⟩

end Hydra.Web.Jobsets.Publication

namespace Hydra.Web.Jobsets.PublicationReads
open Hydra.Jobset Hydra.Evaluator
/-- Each row uses the cited derivation and a single declaration of its
output. A known literal path must agree with the realized path. -/
public theorem matchesBundle_iff (name : List String) (job : Iets.Job)
    (terminal : String → Option String) (builds : Array Build) :
    matchesBundle name job terminal builds = true ↔
      ∀ b ∈ builds.toList.filter (·.selection.name == name),
        b.derivationPath = job.drvPath ∧ b.outputPath = terminal b.selection.output ∧
        ∃ path expected, b.outputPath = some path ∧
          (job.outputs.filter (·.1 == b.selection.output)).toList.map Prod.snd = [expected] ∧
          ∀ literal ∈ expected, literal = path := by
  simp only [matchesBundle, List.all_eq_true]
  exact forall_congr' fun b => forall_congr' fun _ => by
    cases b.outputPath <;> simp only [Option.any_some, Option.any_none] <;>
      simp [Outputs.agrees_iff _ _ _ ((Outputs.prepare job.outputs _).named _), Outputs.named, and_assoc]
end Hydra.Web.Jobsets.PublicationReads
