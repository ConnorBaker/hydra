module

public import HydraEvaluationApi.Backend
public import HydraNix.Iets

/-! The pinned nix-eval-jobs and Iets share the job and diagnostic JSONL
fields, including segmented attribute paths and the diagnostic fatal bit.
Keep the original line for additional observations such as the system. -/

namespace Hydra.Evaluator.NixEvalJobs

/-- Decode the same projection that the journal reader will replay. -/
public abbrev parseLine := Iets.parseLine

/-- Execute nix-eval-jobs directly with its configured argument vector.
The collector delivers each parsed record synchronously and stops the
process group if decoding or delivery fails. Exit gives no coverage. -/
public def backend (executable : String) (args : Array String) :
    Backend (Iets.Report × String) Iets.Job Iets.Diagnostic (Except Iets.RunError Unit) where
  interpret := fun (report, _) => (report.name, report.result)
  run := fun emit =>
    Iets.runCommand { cmd := executable, args, setsid := true } pure fun report line =>
      emit (report, line)

end Hydra.Evaluator.NixEvalJobs
