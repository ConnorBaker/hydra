module

public import HydraDirect.Controller
import HydraIngestion.Ingestion
import HydraIngestion.EvaluationIngestion

/-! Conformance proofs for direct jobset controller sealing. -/

namespace Hydra.Controller

open Hydra.Evaluation
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion (ReportTable)

/-- Any suffix of reports offered after sealing leaves the invocation unchanged.
Each offer in that suffix takes the closed branch, before selection or observation. -/
public theorem sealed_reports {Id Key Provenance Job Diagnostic : Type}
    [DecidableEq (Except Diagnostic Job)]
    (table : ReportTable Id Key Provenance Job Diagnostic Unit)
    (events : List (List String × Except Diagnostic Job)) :
    events.foldl (fun t e => (t.offer e.1 e.2).2) (table.finish ()) = table.finish () ∧
    ∀ name answer, ((table.finish ()).offer name answer).1 = .closed := by
  have step (name answer) :
      (table.finish ()).offer name answer = (.closed, table.finish ()) := by
    cases h : table.phase <;>
      simp [ReportTable.offer, ReportTable.finish, h, Evaluation.Phase.finish,
        Evaluation.Phase.offerDisposition]
  refine ⟨?_, fun name answer => by rw [step]⟩
  exact List.foldlRecOn (motive := (· = table.finish ())) events _ rfl
    fun _ closed _ _ => by rw [closed, step]
