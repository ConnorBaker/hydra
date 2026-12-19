import HydraEvaluationLinux.Usage

open Hydra.Evaluator.Usage

private def execution : Execution :=
  ⟨"evaluator-test", ⟨6, 2⟩, "physical-start"⟩

private def observe (directory : System.FilePath) : IO Observation := do
  let .ok observation ← observeLinuxCgroup execution directory
    | throw (IO.userError "expected a finished evaluation scope")
  unless observation.execution = execution do
    throw (IO.userError "observation changed its execution identity")
  return observation

private def checkCounters (directory : System.FilePath) : IO Unit := do
  IO.FS.writeFile (directory / "cgroup.events") "populated 0\nfrozen 1\n"
  IO.FS.writeFile (directory / "cpu.stat") "user_usec 25\nusage_usec\t123\n"
  let missingMemory ← observe directory
  unless (match missingMemory.cpuMicros, missingMemory.peakMemoryBytes with
    | .ok 123, .error _ => true
    | _, _ => false) do
    throw (IO.userError s!"missing memory must leave the CPU metric usable: {repr missingMemory}")

  IO.FS.writeFile (directory / "cpu.stat") "usage_usec 123\nusage_usec 456\n"
  IO.FS.writeFile (directory / "memory.peak") "0\n"
  let zeroMemory ← observe directory
  unless (match zeroMemory.cpuMicros, zeroMemory.peakMemoryBytes with
    | .error _, .ok 0 => true
    | _, _ => false) do
    throw (IO.userError s!"zero memory is a reading and ambiguous CPU is unavailable: {repr zeroMemory}")

  IO.FS.writeFile (directory / "cgroup.events") "populated 1\n"
  if let .ok _ ← observeLinuxCgroup execution directory then
    throw (IO.userError "a populated scope cannot yield a finished observation")

private def checkLiveCgroup (directory : System.FilePath) : IO Unit := do
  let observation ← observe directory
  let (.ok cpuMicros, .ok peakMemoryBytes) := (observation.cpuMicros, observation.peakMemoryBytes)
    | throw (IO.userError s!"expected both live-kernel counters: {repr observation}")
  unless cpuMicros > 0 && peakMemoryBytes > 0 do
    throw (IO.userError s!"expected a recorded workload: {repr observation}")
  IO.println (repr observation)

def main (args : List String) : IO Unit :=
  match args with
  | ["files", directory] => checkCounters ⟨directory⟩
  | ["cgroup", directory] => checkLiveCgroup ⟨directory⟩
  | _ => throw (IO.userError "usage: EvaluatorUsage (files | cgroup) DIRECTORY")
