module

public import HydraElasticity.WarmPool.Kubernetes
import HydraElasticity.WarmPool.SQLite
import HydraElasticity.WarmPool.SQLite.Inspection
import HydraElasticity.WarmPool.Inspection
public import HydraElasticity.WarmPool.Fleet
public import HydraPlanning.Planning.Baseline.Json
import Std.Data.HashMap.Basic
import Std.Sync.Mutex
import Std.Time
import HydraWorker.ReservationScope.Core
import HydraCompletionSql.SQLiteHistory

/-! The opt-in scheduler command for a single trusted warm pool operator. -/

namespace Hydra.Controller.WarmPool

open Lean

/-- The operator assigns a sample file to each standby independently of the lane layout. -/
public structure Pressure.FileRule where
  /-- Claimant whose held work and meter supply the pressure evidence. -/
  source : UInt64
  /-- Claimant to warm when the rule accepts that evidence. -/
  standby : UInt64
  /-- The expected meter, timing bounds and file selection for the rule. -/
  meter : Planning.Baseline.FilePolicy
  /-- Minimum duration of the measured interval in microseconds. -/
  minIntervalUsec : Nat
  /-- Minimum rounded-up CPU rate in milli-threads. -/
  cpuMilli : Nat
  deriving FromJson

private structure Config where
  sqlite : Option System.FilePath := none
  ledger : System.FilePath
  history : String
  scope : String
  parallelism : Nat
  intervalMs : Nat
  graceMs : Nat
  kubernetes : Kubernetes.Config
  workers : Array Kubernetes.Target
  pressure : Option (Array Pressure.FileRule) := none
  deriving FromJson

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected warm pool field {key}"

private def validateRule (workers : List Kubernetes.Target) (rule : Pressure.FileRule) : Except String Unit := do
  let some source := workers.find? (·.claimant == rule.source)
    | throw "unknown pressure source"
  let some standby := workers.find? (·.claimant == rule.standby)
    | throw "unknown pressure standby"
  unless source.claimant != standby.claimant && !standby.baseline do
    throw "pressure requires a distinct standby outside the warm baseline"
  let meter := rule.meter
  let expected := meter.expected
  unless meter.sample.isAbsolute && !meter.sample.toString.contains '\x00' &&
      expected.worker == source.name && Pressure.identified expected do
    throw "pressure requires an absolute sample path and the source worker's meter"
  unless 0 < rule.cpuMilli && 0 < rule.minIntervalUsec &&
      rule.minIntervalUsec ≤ meter.maxAgeUsec && 0 < meter.persistUsec do
    throw "expected positive pressure threshold and windows covering the minimum interval"

private def parseConfig (json : Json) : Except String Config := do
  onlyFields json ["sqlite", "ledger", "history", "scope", "parallelism", "intervalMs", "graceMs",
    "kubernetes", "workers", "pressure"]
  onlyFields (← json.getObjVal? "kubernetes") ["k3s", "kubectl", "kubeconfig", "namespace"]
  for worker in ← json.getObjValAs? (Array Json) "workers" do
    onlyFields worker ["name", "uid", "claimant", "baseline"]
  if let some raw := (← json.getObj?).get? "pressure" then
    for rule in ← raw.getArr? do
      onlyFields rule ["source", "standby", "meter", "cpuMilli", "minIntervalUsec"]
      let meter ← rule.getObjVal? "meter"
      onlyFields meter ["sample", "expected", "maxAgeUsec", "persistUsec"]
      let expected ← meter.getObjVal? "expected"
      onlyFields expected ["worker", "scope", "clockId", "incarnation"]
      onlyFields (← expected.getObjVal? "scope") ["provider", "identity", "domain", "memoryBasis"]
  let config : Config ← fromJson? <|
    if (← json.getObj?).contains "parallelism" then json else json.setObjVal! "parallelism" (toJson 1)
  unless Agent.ReservationScope.valid config.history && Agent.ReservationScope.valid config.scope do
    throw "expected retained warm pool history and scope"
  unless 0 < config.intervalMs && config.intervalMs < UInt32.size && 0 < config.graceMs do
    throw "expected a positive uint32 intervalMs and positive graceMs"
  unless 0 < config.parallelism do throw "expected positive warm pool parallelism"
  let workers := config.workers.toList
  unless !workers.isEmpty && (workers.map (·.claimant)).Nodup &&
      (workers.map (·.name)).Nodup && (workers.map (·.uid)).Nodup do
    throw "expected a nonempty warm pool with distinct claimants, names and UIDs"
  let rules := config.pressure.getD #[]
  unless (rules.toList.map (·.standby)).Nodup do
    throw "configure at most one pressure rule per standby"
  for rule in rules do validateRule workers rule
  return config

/-- Select one pinned Kubernetes target for an independent observer.
Parsing the scaler configuration acquires no epoch and opens no gates. -/
public def readTarget (file ledger : System.FilePath) (history scope : String) (claimant : UInt64) :
    IO (Kubernetes.Config × Kubernetes.Target) := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  unless config.ledger == ledger && config.history == history && config.scope == scope do
    throw (IO.userError "warm pool does not match the named queue")
  let some target := config.workers.find? (·.claimant == claimant)
    | throw (IO.userError "expected a configured warm pool claimant")
  return (config.kubernetes, target)

private def actionName : Action → String
  | .warming => "warming"
  | .activated => "activated"
  | .running => "running"
  | .waiting => "waiting"
  | .raced => "raced"
  | .scaledDown => "scaledDown"
  | .cold => "cold"

private def utcMs : IO (Option Nat) := do
  let .ok stamp ← Std.Time.Timestamp.now.toBaseIO | return none
  let .ofNat ms := stamp.toMillisecondsSinceUnixEpoch.val | return none
  return some ms

/-- The operator publishes a complete pair by atomic replacement in a
protected directory. A meter outage must not interrupt hard demand. -/
public def Pressure.readFile (path : System.FilePath) : IO (Option Planning.Baseline.Pair) := do
  unless (← path.metadata).type == .file do return none
  IO.FS.withFile path .read fun file => do
    let bytes ← file.read 65536
    unless (← file.read 1).isEmpty do return none
    let some text := String.fromUTF8? bytes | return none
    return ((Json.parse text).bind fromJson?).toOption

/-- Bind a policy and its reader to the same standby. Two standbys may
measure the same source through different files. The command validates
standby uniqueness before creating the index. -/
public def Pressure.fileSources (rules : Array Pressure.FileRule) :
    UInt64 → Option (Pressure.Rule × IO (Option Planning.Baseline.Pair)) :=
  let sources := rules.foldl (fun index file =>
    let rule : Pressure.Rule := ⟨file.source, file.standby, file.meter.toPolicy, file.minIntervalUsec, file.cpuMilli⟩
    index.insert file.standby (rule, Pressure.readFile file.meter.sample))
    (∅ : Std.HashMap UInt64 (Pressure.Rule × IO (Option Planning.Baseline.Pair)))
  fun standby => sources[standby]?

/-- Read one optional reason to prewarm. Only readings newer than the
controller startup time are eligible. Keep the previous elapsed watermark
when the sample, source observation or clock is unavailable. -/
public def checkPressure (ledger : Ledger) (read : IO (Option Planning.Baseline.Pair))
    (rule : Pressure.Rule) (worker : Worker)
    (started : Option Nat) (seen : Nat) : IO (Nat × Option Nat) := do
  let noneAvailable : Nat × Option Nat := (seen, none)
  let some start := started | return noneAvailable
  let acquire : IO (Nat × Option Nat) := do
    let some pair ← read | return noneAvailable
    unless pair.lastAtMs > start do return noneAvailable
    let source ← ledger.observe rule.source
    let some cut ← utcMs | return noneAvailable
    return Pressure.evaluate rule worker source pair cut seen
  try acquire catch _ => pure noneAvailable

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

private def Config.prepare (config : Config) :
    IO (System.FilePath × Array Fleet.Descriptor × Completion.LedgerLineage ×
      (UInt64 → IO (Option Planning.Baseline.Pair))) := do
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute && !sqlite.toString.contains '\x00' &&
      !config.ledger.toString.contains '\x00' do
    throw (IO.userError "expected absolute sqlite and ledger paths")
  let sources := Pressure.fileSources (config.pressure.getD #[])
  let roster ← config.workers.mapM fun target => do
    let provider ← Kubernetes.provider config.kubernetes config.history config.scope target
    let link := (sources target.claimant).map Prod.fst
    return (⟨⟨target.claimant, target.baseline⟩, target.name, provider, link⟩ : Fleet.Descriptor)
  let lineage := Completion.SQLiteHistory.atIdentity "hydra_resource_reserved" config.history sqlite config.ledger
  return (sqlite, roster, lineage, fun standby => ((sources standby).map Prod.snd).getD (pure none))

private def providerJson (observation : Option (View × Bool)) : Json :=
  match observation with
  | none => .null
  | some (view, matched) => Json.mkObj [
      ("version", toJson view.version), ("desired", toJson view.desired),
      ("ready", toJson view.ready), ("serving", toJson (view.serving.map (·.text))),
      ("matched", toJson matched)]

private def pressureJson (read : IO (Option Planning.Baseline.Pair)) (snapshot : Array (UInt64 × Nat × Demand))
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
public def inspectFile (file : System.FilePath) : IO UInt32 := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  let (sqlite, roster, lineage, read) ← config.prepare
  let snapshot ← SQLite.inspect sqlite config.ledger lineage config.scope (config.workers.map (·.claimant))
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
public def runFile (file : System.FilePath) (once : Bool) : IO UInt32 := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  -- Never reuse a reading from before this process. Pressure requires
  -- synchronized clocks and a UTC cut that cannot regress across restarts.
  let started ← if config.pressure.isSome then utcMs else pure none
  let (sqlite, roster, lineage, read) ← config.prepare
  let ledger ← SQLite.openLedger sqlite config.ledger lineage config.scope (config.workers.map (·.claimant))
  let out ← IO.getStdout
  let err ← IO.getStderr
  let lock ← Std.Mutex.new ()
  let write := fun failed line => show IO Unit from lock.atomically do
    let stream := if failed then err else out
    stream.putStrLn line
    stream.flush
  let lanes := Fleet.lanes (if once then 1 else config.parallelism) roster
  let run := runLane ledger config.graceMs config.intervalMs started read write once
  if let #[lane] := lanes then return ← run lane
  supervise (lanes.map fun lane => discard (run lane))
  return 0

end Hydra.Controller.WarmPool
