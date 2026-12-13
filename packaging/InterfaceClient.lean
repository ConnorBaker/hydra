import HydraJobsetApi.Service

open Hydra.Jobset

-- Check a downstream proof and execute the imported implementation.
example (selection status drv outputs message) :
    (Build.scheduled selection status drv outputs message).outputPath = none :=
  (Build.scheduled_path selection status drv outputs message "/out").2.1

def main : IO Unit := do
  let build := Build.scheduled ⟨["ci", "docs"], "out"⟩ .succeeded "/drv"
    #[("dev", some "/dev"), ("out", some "/out")] none
  unless build.reportedPath == some "/out" && build.outputPath.isNone do
    throw (IO.userError "expected a reported path without a realized output")
