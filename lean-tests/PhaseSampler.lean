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
  let offer : Offer := ⟨"9/0", "worker-a", false, profile.citation, none⟩
  let grid : Grid := ⟨profile.citation.recordedAtMs, 10, 1,
    #[⟨"worker-a", .cpuMilli, 1000, #[some 0], some ⟨.ownedProcesses, none⟩⟩], some .running⟩
  let config : Config := ⟨none, none, some path, "fixture", grid, #[offer]⟩
  let accepted ← generate none config
  expect ((accepted.offers[0]?.map (·.charges)) == some #[0] &&
    (accepted.observed[0]?.bind (·.scope)) == some scope)
    "portable CPU telemetry should be projected with its attributed scope"
  let footprint := { grid with series :=
    #[⟨"worker-a", .memoryBytes, 1000, #[some 0], some ⟨.ownedProcesses, some .physicalFootprint⟩⟩] }
  let forecast ← generate none { config with grid := footprint }
  expect (forecast.issues.isEmpty && (forecast.offers[0]?.map (·.charges)) == some #[17])
    "a declared footprint grid should accept footprint readings"
  let differentMemory := { grid with series :=
    #[⟨"worker-a", .memoryBytes, 1000, #[some 0], some ⟨.ownedProcesses, some .charged⟩⟩] }
  let rejected ← generate none { config with grid := differentMemory }
  expect (rejected.offers.isEmpty &&
    (rejected.issues[0]?.map (·.reason)) == some "profile memory basis is incompatible with the grid")
    "equal byte units do not make footprint bytes compatible with charged memory"
  let differentDomain := { grid with series :=
    #[⟨"worker-a", .cpuMilli, 1000, #[some 0], some ⟨.process, none⟩⟩] }
  let rejected ← generate none { config with grid := differentDomain }
  expect (rejected.offers.isEmpty &&
    (rejected.issues[0]?.map (·.reason)) == some "profile measurement domain is incompatible with the grid")
    "whole owned-process measurements must not supply an individual-process series"
  next.set 0
  let otherScope : Scope := { scope with provider := "another-provider", identity := "other-scope" }
  let captured ← collect { source with scope := otherScope } 8 (pure ())
  let some other := captured.profile | throw (IO.userError "expected alternate-provider profile")
  let elapsed := { other with clock := some .elapsed, citation :=
    { other.citation with build := "elapsed-history", recordedAtMs := profile.citation.recordedAtMs } }
  IO.FS.writeFile path (toJson #[other, elapsed]).compress
  let runningOffer := { offer with profile := other.citation }
  let elapsedOffer := { offer with request := "10/0", profile := elapsed.citation }
  let sharedGrid := { footprint with originMs := other.citation.recordedAtMs }
  let forecast ← generate none { config with
    grid := sharedGrid
    offers := #[runningOffer, elapsedOffer] }
  expect (forecast.offers.size == 1 && (forecast.offers[0]?.map (·.charges)) == some #[17] &&
    (forecast.observed[0]?.bind (·.scope)) == some otherScope)
    "a distinct provider with the same measurement basis should yield the same vector"
  expect (forecast.issues.size == 1 &&
    (forecast.issues[0]?.map (·.reason)) == some "profile clock is incompatible with the grid")
    "a second offer on the same grid must retain its own clock basis"
