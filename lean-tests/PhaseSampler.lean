import Hydra.Usage.PhaseSampler
import Hydra.Scheduler.PhaseTelemetry

open Lean Hydra.Usage.PhaseSampler
open Hydra.Usage.PhaseProfile (Scope)
open Hydra.Scheduler.PhaseTelemetry (Config Grid Offer generate)

private def expect (holds : Bool) (label : String) : IO Unit :=
  unless holds do throw (IO.userError label)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an output profile path")
  let readings : Array Reading := #[
    ⟨"first", 0, some 250, none, some 17⟩,
    ⟨"first", 10, some 250, none, some 17⟩,
    ⟨"first", 20, none, none, some 0⟩,
    ⟨"replacement", 30, some 260, none, some 900⟩]
  let next ← IO.mkRef (0 : Nat)
  let scope : Scope := ⟨"owned-process-fixture", "scope-a", .ownedProcesses, some .physicalFootprint⟩
  let source : Source := {
    execution := ⟨"worker-authority", "9/0", "owned-process-run"⟩
    incarnation := "first"
    worker := "worker-a"
    workKey := "build-class"
    scope
    clock := .running
    read := do
      let index ← next.get
      next.set (index + 1)
      return readings[index]?
  }
  let captured ← collect source 8 (pure ())
  expect (captured.stopped == .sourceUnavailable) "a replaced incarnation must end the observed prefix"
  let some profile := captured.profile | throw (IO.userError "expected one profile")
  let #[first, second] := profile.points | throw (IO.userError "expected only original incarnation's intervals")
  expect (profile.citation.build == "first" && profile.execution == source.execution &&
    profile.scope == some scope && profile.clock == some .running)
    "portable collection must retain the provider's identity, scope and clock"
  expect (first.cpuUsec == some 0 && first.memoryBytes == some 17 && first.runnableMilli.isNone &&
    second.cpuUsec.isNone && second.memoryBytes == some 0 && second.runnableMilli.isNone)
    "portable observations must retain zero, unknown and sampled readings distinctly"
  IO.FS.writeFile path (toJson #[profile]).compress
  let offer : Offer := ⟨"9/0", "worker-a", false, profile.citation⟩
  let grid : Grid := ⟨profile.citation.recordedAtMs, 10, 1, #[⟨"worker-a", .cpuMilli, 1000, #[some 0]⟩]⟩
  let config : Config := ⟨none, none, some path, "fixture", grid, #[offer]⟩
  let accepted ← generate none config
  expect ((accepted.offers[0]?.map (·.charges)) == some #[0] &&
    (accepted.observed[0]?.bind (·.scope)) == some scope)
    "portable CPU telemetry should be projected with its attributed scope"
  let memory ← generate none { config with grid :=
    { grid with series := #[⟨"worker-a", .memoryBytes, 1000, #[some 0]⟩] } }
  expect (memory.offers.isEmpty &&
    (memory.issues[0]?.map (·.reason)) == some "profile supplies no charged memory measurement")
    "sampled footprint bytes must not stand in for a charged-memory dimension"
