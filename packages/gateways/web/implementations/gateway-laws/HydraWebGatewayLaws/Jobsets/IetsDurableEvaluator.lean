module

public import HydraWeb.Jobsets.IetsDurableEvaluator
public import HydraFoundationProof.WP
import all HydraWeb.Jobsets.IetsDurableEvaluator
import all HydraWeb.Jobsets.DurableEvaluator

namespace Hydra.Web.Jobsets.IetsDurableEvaluator

open Lean Hydra.Controller Hydra.Evaluator

open Hydra.Evaluator.Journal (Reader)

/-- A receipt with no registered authority cannot select a direct route. -/
public theorem no_default (authority endpoint pool encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (pending : run.binding.producer.authority = none) :
    (resolver authority endpoint pool encode reconstructionBytes).available run = false := by
  simp [resolver, journalResolver, accepts, pending]

/-- The scheduled reader requires the winning authority. For a roster
receipt the journal must be provisioned. An existing single-owner
registration instead requires the exact original name. -/
public theorem observer_available (authority endpoint winner encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (observer authority endpoint winner encode reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧
      (run.binding.producer.authority = some authority ∨
        (run.binding.producer.authority = none ∧ JournalAuthority.valid authority)) ∧
      run.binding.producer.operation.isSome := by
  cases h : run.binding.producer.authority <;>
    simp [observer, journalResolver, accepts, h, and_assoc]

/-- An opened observer exposes the retained receipt and a journal reader
for the requested endpoint. The result says nothing about remote delivery. -/
public theorem observer_connected {authority endpoint winner encode reconstructionBytes}
    {run : DurableReceipt} {s t : Hydra.WP.World}
    {attached : DurableEvaluator.Session ByteArray}
    (ok : (observer authority endpoint winner encode reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v, ∃ ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray,
      EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
      attached = DurableEvaluator.session run ev ∧ ev.source = run.binding.producer.reportSource ∧
      ev.reader = journal provider route.reader := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok
  simp only [observer, journalResolver]; set_option experimental.vcgen true in vcgen; simp_all [EIO.pure_ok_iff]
  exact ⟨_, _, ⟨_, ‹EvaluationAdmission.endpointFor _ _ _ _ = _›⟩,
    _, ‹DurableEvaluator.session _ _ = attached›.symm, rfl, rfl⟩

end Hydra.Web.Jobsets.IetsDurableEvaluator
