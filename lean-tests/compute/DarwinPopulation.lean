import HydraMeteringLaws.PhaseCharges

/-! Replay an authentic native log or an extracted departed fixture.
Check the reported fork handshake and keep the roster fixed across exit.
Only the parent has a live interval, even when the terminal grandchild CPU
is positive. Full logs also bind the busy interval to that parent. -/

open Lean Hydra.Usage.PhaseRecording Hydra.Usage.PhaseProfile

private def replay (json : Json) (live : Option RetainedProfile) : Except String Unit := do
  let #[parent, departed] ← json.getObjValAs? (Array String) "roster"
    | throw "expected the worker and its grandchild"
  let (workerPid, workerBirth) ← json.getObjValAs? (Nat × Nat) "worker"
  let (childPid, childBirth) ← json.getObjValAs? (Nat × Nat) "grandchild"
  let r ← json.getObjValAs? Recording "recording"
  let terminal ← json.getObjValAs? Nat "wait4Usec"
  let p := r.profile
  let some scope := p.scope | throw "missing scope"
  let #[point] := p.points | throw "expected one parent interval"
  let some cpu := point.cpuUsec | throw "missing parent CPU"
  unless workerPid > 0 && childPid > 0 && workerPid != childPid &&
      workerBirth > 0 && childBirth ≥ workerBirth &&
      parent == s!"{p.execution.occurrence}:{workerPid}:{workerBirth}" &&
      departed == s!"{p.execution.occurrence}:{childPid}:{childBirth}" do
    throw "roster disagrees with the fork handshake"
  unless scope.provider == "darwin-libproc-v0" && scope.identity == parent &&
      scope.domain == .process && scope.memoryBasis == some .physicalFootprint &&
      r.reference == .postSpawn && r.stopped == .sampleLimit && point.runnableMilli.isNone &&
      terminal ≥ 80000 && cpu < terminal do
    throw "expected an independently reaped process and a distinct parent scope"
  if let some initial := live then
    let #[busy] := initial.points | throw "expected one busy interval"
    unless initial.execution == p.execution && initial.scope == p.scope &&
        initial.clock == p.clock && initial.kind == p.kind &&
        initial.citation.build == parent && initial.citation.worker == p.citation.worker &&
        initial.citation.key == p.citation.key && busy.runningUsec > 0 &&
        busy.cpuUsec.any (fun n => 80000 ≤ n && n ≤ 200000) &&
        busy.memoryBytes.any (· > 0) && busy.runnableMilli.isNone do
      throw "busy profile and fork fixture must identify the same supervised process"
  let window : CpuWindow := ⟨p.execution, p.citation.worker, p.citation.key, .realization,
    .postSpawn, r.offsetUsec, r.offsetUsec + point.runningUsec⟩
  let scopeFor := fun id => { scope with identity := id }
  let retained := fun id => if id == parent then some r else none
  unless window.total {parent} scopeFor retained == some cpu &&
      (window.total {parent, departed} scopeFor retained).isNone &&
      (window.total {parent, departed} scopeFor (fun _ => some r)).isNone do
    throw "missing population member changed the live charge"
  -- The child observation cannot cover a different worker or a population
  -- delegated to it. No second live recording was made for this interval.
  let delegated := { window with worker := window.worker ++ "-other" }
  let population := fun _ : String => { scope with domain := .ownedProcesses }
  unless (delegated.total {parent} scopeFor retained).isNone &&
      (window.total {parent} population retained).isNone do
    throw "accepted process CPU outside its observed worker or scope"

private def unique (log marker : String) : Except String Json := do
  let [_, suffix] := log.splitOn marker | throw s!"expected exactly one {marker}record"
  Json.parse ((suffix.takeWhile (· != '\n')).toString.trimAscii.toString)

private def replayLog (log : String) : Except String Unit := do
  let live ← fromJson? (← unique log "Darwin process profile ")
  replay (← unique log "Darwin departed fixture ") (some live)

def main (args : List String) : IO Unit := do
  let result ← match args with
    | ["--log", path] => pure (replayLog (← IO.FS.readFile path))
    | [path] => pure ((Json.parse (← IO.FS.readFile path)).bind (replay · none))
    | _ => throw (IO.userError "expected --log LOG or a native departed fixture JSON path")
  IO.ofExcept result
  IO.println "Darwin CPU replay passed for the supervised worker only."
