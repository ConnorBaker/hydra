module

public import HydraElasticityScheduler.WarmPool.Settings
import HydraElasticity.WarmPool.Inspection
public import HydraElasticity.WarmPool.Fleet
public import HydraElasticity.WarmPool.Storage
public import HydraPlanning.Planning.Baseline.Json
public import HydraElasticityFiles.WarmPool.Pressure
public import HydraElasticity.WarmPool.Pressure.Observe
import all HydraElasticity.WarmPool.Pressure.Observe
import Std.Sync.Mutex

/-! Kubernetes reconciliation and inspection. The caller binds both storage
operations to the ordered claimants in the validated settings and supplies
the corresponding wire history and activation scope. -/

namespace Hydra.Controller.WarmPool

open Lean

private def actionName : Action → String
  | .warming => "warming"
  | .activated => "activated"
  | .running => "running"
  | .waiting => "waiting"
  | .raced => "raced"
  | .scaledDown => "scaledDown"
  | .cold => "cold"

private def report (state : Fleet.State) (signal : Option Nat) (action : Action) : String :=
  let descriptor := state.descriptor
  let pressure := descriptor.link.toList.map fun rule =>
    -- Only a positive signal identifies an interval that contributed to this turn.
    let endpoint := signal.toList.map fun _ => ("clockUsec", toJson state.seen)
    ("pressure", Json.mkObj ([("source", toJson rule.source), ("cpuMilli", toJson signal)] ++ endpoint))
  (Json.mkObj ([("claimant", toJson descriptor.worker.claimant), ("name", toJson descriptor.name),
    ("action", toJson (actionName action))] ++ pressure)).compress

-- Cancellation is cooperative. A long interval must not delay a join
-- until the next scheduled sweep.
private def pause (intervalMs : Nat) : BaseIO Unit := do
  let mut remaining := intervalMs
  while remaining > 0 && !(← IO.checkCanceled) do
    let chunk := min remaining 100
    IO.sleep chunk.toUInt32
    remaining := remaining - chunk

private def runLane (ledger : Ledger) (graceMs intervalMs : Nat) (started : Option Nat)
    (read : UInt64 → IO (Option Planning.Baseline.Pair))
    (write : Bool → String → IO Unit) (once : Bool) (lane : Array Fleet.State) : IO UInt32 := do
  let check := fun (rule : Pressure.Rule) worker => checkPressure ledger (read rule.standby) rule worker started
  let mut progress := lane
  repeat
    let mut next := #[]
    let mut failed := false
    for state in progress do
      if !once && (← IO.checkCanceled) then return 0
      let (updated, signal, outcome) ← Fleet.turn ledger graceMs check state
      match outcome with
      | .error error =>
        write true s!"hydra-scheduler: warm-pool {state.descriptor.name}: {error}"
        failed := true
      | .ok action => write false (report updated signal action)
      next := next.push updated
    if once then return if failed then 1 else 0
    progress := next
    pause intervalMs

-- Each job is a continuous serial lane. Stop the others on an unexpected
-- exit, including an output failure. Join even a partially started roster.
private def supervise (jobs : Array (IO Unit)) : IO Unit := do
  let running ← IO.mkRef (#[] : Array (Task (Except IO.Error Unit)))
  try
    for job in jobs do
      if ← IO.checkCanceled then return
      let task ← IO.asTask job .dedicated
      running.modify (·.push task)
    let tasks ← running.get
    while !(← IO.checkCanceled) do
      for task in tasks do
        if ← IO.hasFinished task then
          match ← IO.wait task with
          | .error error => throw error
          | .ok () => throw (IO.userError "warm pool lane exited unexpectedly")
      IO.sleep 100
  finally
    let tasks ← running.get
    for task in tasks do IO.cancel task
    for task in tasks do discard <| IO.wait task

private def Settings.prepare (settings : Settings) (history scope : String) :
    IO (Array Fleet.Descriptor × (UInt64 → IO (Option Planning.Baseline.Pair))) := do
  let sources := Pressure.fileSources (settings.pressure.getD #[])
  let roster ← settings.workers.mapM fun target => do
    let provider ← Kubernetes.provider settings.kubernetes history scope target
    let link := (sources target.claimant).map Prod.fst
    return (⟨⟨target.claimant, target.baseline⟩, target.name, provider, link⟩ : Fleet.Descriptor)
  return (roster, fun standby => ((sources standby).map Prod.snd).getD (pure none))

private def providerJson (observation : Option (View × Bool)) : Json :=
  match observation with
  | none => .null
  | some (view, matched) => Json.mkObj [
      ("version", toJson view.version), ("desired", toJson view.desired),
      ("ready", toJson view.ready), ("serving", toJson (view.serving.map (·.text))),
      ("matched", toJson matched)]

private def pressureJson (read : IO (Option Planning.Baseline.Pair)) (snapshot : Array Observation)
    (worker : Worker) (rule : Pressure.Rule) : IO Json := do
  let sample : IO Json := do
    let some (_, _, source) := snapshot.find? (·.1 == rule.source) | return .null
    let some pair ← read | return .null
    let some cut ← utcMs | return .null
    let some (rate, candidate) := Inspection.pressure rule worker source pair cut | return .null
    return Json.mkObj [("clockUsec", toJson pair.last.clockUsec),
      ("cpuMilli", toJson rate), ("candidate", toJson candidate)]
  let observation ← try sample catch _ => pure Json.null
  return Json.mkObj [("source", toJson rule.source), ("observation", observation)]

/-- Inspect an already enrolled roster without acquiring a scaler epoch.
A failed provider read preserves the ledger observation and yields a
nonzero exit after the pass. Pressure is optional. -/
public def inspectPrepared (storage : Storage) (settings : Settings) (wireHistory scope : String) :
    IO UInt32 := do
  let (roster, read) ← settings.prepare wireHistory scope
  let snapshot ← storage.inspect
  unless snapshot.map Prod.fst == roster.map (·.worker.claimant) do
    throw (IO.userError "unexpected warm pool inspection roster")
  let mut failed := false
  for descriptor in roster, (claimant, epoch, demand) in snapshot do
    let provider ← Inspection.observe descriptor.provider.observe descriptor.worker demand
    if provider.isNone then
      IO.eprintln s!"hydra-scheduler: warm-pool {descriptor.name}: provider observation unavailable"
      failed := true
    let pressure ← descriptor.link.toList.mapM fun rule => do
      return ("pressure", ← pressureJson (read rule.standby) snapshot descriptor.worker rule)
    let row := Json.mkObj ([("claimant", toJson claimant), ("name", toJson descriptor.name),
      ("epoch", toJson epoch), ("charged", toJson demand.charged),
      ("generation", toJson demand.generation), ("admitted", toJson (demand.admitted.map (·.text))),
      ("provider", providerJson provider)] ++ pressure)
    IO.println row.compress
    (← IO.getStdout).flush
  return if failed then 1 else 0

/-- The operator preserves a single writer, the same route and worker
bindings, and one continuous monotonic clock per process. Failed turns and
restarts discard idle evidence. A single sweep never waits for convergence. -/
public def runPrepared (storage : Storage) (settings : Settings) (wireHistory scope : String)
    (once : Bool) : IO UInt32 := do
  -- Never reuse a reading from before this process. Pressure requires
  -- synchronized clocks and a UTC cut that cannot regress across restarts.
  let started ← if settings.pressure.isSome then utcMs else pure none
  let (roster, read) ← settings.prepare wireHistory scope
  let ledger ← storage.openLedger
  let out ← IO.getStdout
  let err ← IO.getStderr
  let lock ← Std.Mutex.new ()
  let write := fun failed line => show IO Unit from lock.atomically do
    let stream := if failed then err else out
    stream.putStrLn line
    stream.flush
  let lanes := Fleet.lanes (if once then 1 else settings.parallelism) roster
  let run := runLane ledger settings.graceMs settings.intervalMs started read write once
  if let #[lane] := lanes then return ← run lane
  supervise (lanes.map fun lane => discard (run lane))
  return 0

end Hydra.Controller.WarmPool
