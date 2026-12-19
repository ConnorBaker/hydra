module

public import HydraJobsetApi.Service

open Hydra.Jobset

-- Check a downstream proof and execute the imported implementation.
example (selection status drv outputs message) :
    (Build.scheduled selection status drv outputs message).outputPath = none :=
  (Build.scheduled_path selection status drv outputs message "/out").2.1

public def main : IO Unit := do
  let build := Build.scheduled ⟨["ci", "docs"], "out"⟩ .succeeded "/drv"
    #[("dev", some "/dev"), ("out", some "/out")] none
  unless build.reportedPath == some "/out" && build.outputPath.isNone do
    throw (IO.userError "expected a reported path without a realized output")
  let report := fun (paths : Array (Option String)) => Build.scheduled build.selection .succeeded "/drv"
    (paths.map fun path => ("out", path)) none
  for path in #["", "relative", "C:/remote", "\\remote"] do
    unless (report #[some path]).reportedPath.isNone do
      throw (IO.userError "expected a literal beginning with a slash")
  unless (report #[some "/a/../b"]).reportedPath == some "/a/../b" do
    throw (IO.userError "expected the original evaluator literal")
  unless (report #[none]).reportedPath.isNone &&
      (report #[some "/out", some "/out"]).reportedPath.isNone do
    throw (IO.userError "expected floating or duplicate entries to remain unresolved")
