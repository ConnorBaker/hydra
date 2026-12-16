import HydraMetering.PhaseCharges

/-! Portable replay of the JSON following "Darwin departed fixture " in the
native check log. Keep the roster fixed across the exit. Only the parent has
a live interval, even when the terminal grandchild CPU is positive. -/

open Lean Hydra.Usage.PhaseRecording Hydra.Usage.PhaseProfile

private def replay (json : Json) : Except String Unit := do
  let #[parent, departed] ← json.getObjValAs? (Array String) "roster"
    | throw "expected the worker and its grandchild"
  let r ← json.getObjValAs? Recording "recording"
  let terminal ← json.getObjValAs? Nat "wait4Usec"
  let p := r.profile
  let some scope := p.scope | throw "missing scope"
  let #[point] := p.points | throw "expected one parent interval"
  let some cpu := point.cpuUsec | throw "missing parent CPU"
  unless parent != departed && !departed.trimAscii.isEmpty && scope.identity == parent &&
      scope.domain == .process && scope.memoryBasis == some .physicalFootprint &&
      r.reference == .postSpawn && terminal ≥ 80000 && cpu < terminal do
    throw "expected an independently reaped process and a distinct parent scope"
  let window : CpuWindow := ⟨p.execution, p.citation.worker, p.citation.key, .realization,
    .postSpawn, r.offsetUsec, r.offsetUsec + point.runningUsec⟩
  let scopeFor := fun id => { scope with identity := id }
  let retained := fun id => if id == parent then some r else none
  unless window.total {parent} scopeFor retained == some cpu &&
      (window.total {parent, departed} scopeFor retained).isNone do
    throw "missing population member changed the live charge"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a native departed fixture JSON path")
  let input ← IO.FS.readFile path
  IO.ofExcept ((Json.parse input >>= replay).mapError IO.userError)
