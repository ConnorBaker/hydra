import HydraMeteringDarwin.ProcessTelemetry

open Hydra.Usage Hydra.Usage.PhaseSampler

private def checkConversion : IO Unit := do
  let decode := Darwin.reading "test" 10
  let some sample := decode "10 24000 18446744073709551615 1 0 125 3\n"
    | throw (IO.userError "valid reading dropped")
  unless sample.clockUsec == 1000 && sample.cpuUsec == some (2^64 / 24) &&
      sample.memoryBytes == some 0 && sample.runnableMilli.isNone do
    throw (IO.userError "conversion or metric availability")
  for invalid in ["11 24000 1 1 3 125 3", "10 9 1 1 3 125 3", "10 11 1 1 3 125 0",
      "10 11 1 1 3 0 3", "10 11 1 1 3 125", "10 11 -1 1 3 125 3"] do
    if (decode invalid).isSome then throw (IO.userError s!"accepted {invalid}")

private def live (helper worker : String) : IO Unit := do
  let child ← IO.Process.spawn { cmd := worker, stdin := .piped, stdout := .piped }
  try
    let some start := (← child.stdout.getLine).trimAscii.toString.toNat?
      | throw (IO.userError "no supervised start token")
    let attach := fun token => Darwin.source helper child token ⟨"test", "1", "child"⟩ "mac" "cpu"
    let ⟨none, .sourceUnavailable⟩ ← collect (attach (start + 1)) 1 (pure ())
      | throw (IO.userError "accepted another incarnation")
    let source := attach start
    let ⟨some profile, .sampleLimit⟩ ← collect source 1 (do
      child.stdin.putStr "g"
      child.stdin.flush
      unless (← child.stdout.getLine) == "done\n" do throw (IO.userError "worker incomplete"))
      | throw (IO.userError "missing supervised interval")
    let some scope := profile.scope | throw (IO.userError "missing scope")
    let #[point] := profile.points | throw (IO.userError "expected one interval")
    let some cpu := point.cpuUsec | throw (IO.userError "missing cumulative CPU")
    unless scope.domain == .process && scope.memoryBasis == some .physicalFootprint &&
        profile.clock == some .elapsed && profile.kind == .realization &&
        profile.execution == source.execution && profile.citation.build == source.incarnation &&
        cpu ≥ 80000 && cpu ≤ 200000 && point.memoryBytes.any (· > 0) &&
        point.runnableMilli.isNone do throw (IO.userError "invalid process accounting")
    child.stdin.putStr "q"
    child.stdin.flush
    unless (← child.wait) == 0 && (← source.read).isNone do
      throw (IO.userError "failed worker or reading after exit")
  finally
    child.kill
    discard child.wait

def main (args : List String) : IO Unit := do
  checkConversion
  match args with
  | [] => pure ()
  | [helper, worker] => live helper worker
  | _ => throw (IO.userError "expected helper and worker paths")
