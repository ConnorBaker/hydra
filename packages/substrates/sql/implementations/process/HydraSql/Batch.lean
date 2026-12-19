module

public import Init.System.IO
public import HydraSqlApi.Batch

/-! SQL batch subprocess execution shared by PostgreSQL and SQLite adapters. -/

namespace Hydra.Sql

private def runBatch (args : IO.Process.SpawnArgs)
    (input : Option String) (rejectStderr : Bool) : IO String := do
  let result ← IO.Process.output args input
  if result.exitCode != 0 then
    throw (IO.userError s!"{args.cmd} exited with status {result.exitCode}\n{result.stderr}")
  if rejectStderr && !result.stderr.trimAscii.isEmpty then
    throw (IO.userError s!"{args.cmd} reported an uncertain SQL operation\n{result.stderr}")
  return result.stdout.trimAscii.toString

/-- Run a batch client with an explicit process configuration. -/
public def runConfigured (args : IO.Process.SpawnArgs) (rejectStderr : Bool := false) :
    IO String :=
  runBatch args none rejectStderr

/-- Send a batch to a configured client's standard input. -/
public def runConfiguredInput (args : IO.Process.SpawnArgs) (input : String)
    (rejectStderr : Bool := false) : IO String :=
  runBatch args (some input) rejectStderr

/-- Run a batch client and interpret output only after its successful exit.
Some backends also need to treat warnings as an uncertain operation outcome. -/
public def run (executable : System.FilePath) (args : Array String)
    (rejectStderr : Bool := false) : IO String :=
  runConfigured { cmd := executable.toString, args } rejectStderr

/-- Send the command to a batch client's standard input. Read its output and
errors while writing the command, and apply the same exit checks as `run`. -/
public def runInput (executable : System.FilePath) (args : Array String) (input : String)
    (rejectStderr : Bool := false) : IO String :=
  runConfiguredInput { cmd := executable.toString, args } input rejectStderr

end Hydra.Sql

namespace Hydra.Completion.Sql

export Hydra.Sql (run)

end Hydra.Completion.Sql
