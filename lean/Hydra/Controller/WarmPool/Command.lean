module

import Hydra.Controller.WarmPool.Kubernetes
import Hydra.Controller.WarmPool.SQLite
public import Hydra.Controller.WarmPool.Pressure
import Std.Time
import Hydra.Agent.ReservationScope.Core
import Hydra.Completion.SQLiteHistory

/-! The opt-in scheduler command for a single trusted warm pool operator. -/

namespace Hydra.Controller.WarmPool

open Lean

private structure Config where
  sqlite : Option System.FilePath := none
  ledger : System.FilePath
  history : String
  scope : String
  intervalMs : Nat
  graceMs : Nat
  kubernetes : Kubernetes.Config
  workers : Array Kubernetes.Target
  pressure : Option (Array Pressure.Rule) := none
  deriving FromJson

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected warm pool field {key}"

private def validateRule (workers : List Kubernetes.Target) (rule : Pressure.Rule) : Except String Unit := do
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
  onlyFields json ["sqlite", "ledger", "history", "scope", "intervalMs", "graceMs", "kubernetes", "workers",
    "pressure"]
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
  let config : Config ← fromJson? json
  unless Agent.ReservationScope.valid config.history && Agent.ReservationScope.valid config.scope do
    throw "expected retained warm pool history and scope"
  unless 0 < config.intervalMs && config.intervalMs < UInt32.size && 0 < config.graceMs do
    throw "expected a positive uint32 intervalMs and positive graceMs"
  let workers := config.workers.toList
  unless !workers.isEmpty && (workers.map (·.claimant)).Nodup &&
      (workers.map (·.name)).Nodup && (workers.map (·.uid)).Nodup do
    throw "expected a nonempty warm pool with distinct claimants, names and UIDs"
  let rules := config.pressure.getD #[]
  unless (rules.toList.map (·.standby)).Nodup do
    throw "configure at most one pressure rule per standby"
  for rule in rules do validateRule workers rule
  return config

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

-- The operator publishes a complete pair by atomic replacement in a
-- protected directory. A meter outage must not interrupt hard demand.
private def readPair (path : System.FilePath) : IO (Option Planning.Baseline.Pair) := do
  unless (← path.metadata).type == .file do return none
  IO.FS.withFile path .read fun file => do
    let bytes ← file.read 65536
    unless (← file.read 1).isEmpty do return none
    let some text := String.fromUTF8? bytes | return none
    return ((Json.parse text).bind fromJson?).toOption

/-- Read one optional reason to prewarm. Only readings newer than the
controller startup time are eligible. Keep the previous elapsed watermark
when the sample, source observation or clock is unavailable. -/
public def checkPressure (ledger : Ledger) (rule : Pressure.Rule) (worker : Worker)
    (started : Option Nat) (seen : Nat) : IO (Nat × Option Nat) := do
  let noneAvailable : Nat × Option Nat := (seen, none)
  let some start := started | return noneAvailable
  let acquire : IO (Nat × Option Nat) := do
    let some pair ← readPair rule.meter.sample | return noneAvailable
    unless pair.lastAtMs > start do return noneAvailable
    let source ← ledger.observe rule.source
    let some cut ← utcMs | return noneAvailable
    return Pressure.evaluate rule worker source pair cut seen
  try acquire catch _ => pure noneAvailable

/-- The operator preserves a single writer, the same route and worker
bindings, and one continuous monotonic clock per process. Failed turns and
restarts discard idle evidence. A single sweep never waits for convergence. -/
public def runFile (file : System.FilePath) (once : Bool) : IO UInt32 := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  -- Never reuse a reading from before this process. Pressure requires
  -- synchronized clocks and a UTC cut that cannot regress across restarts.
  let started ← if config.pressure.isSome then utcMs else pure none
  let some sqlite ← (match config.sqlite with
    | some path => pure (some path)
    | none => return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
    | throw (IO.userError "configure sqlite or set HYDRA_SCHEDULER_SQLITE")
  unless sqlite.isAbsolute && config.ledger.isAbsolute && !sqlite.toString.contains '\x00' &&
      !config.ledger.toString.contains '\x00' do
    throw (IO.userError "expected absolute sqlite and ledger paths")
  let providers ← config.workers.mapM (Kubernetes.provider config.kubernetes config.history config.scope)
  let lineage := Completion.SQLiteHistory.atIdentity "hydra_resource_reserved" config.history sqlite config.ledger
  let ledger ← SQLite.openLedger sqlite config.ledger lineage config.scope (config.workers.map (·.claimant))
  let rules := config.pressure.getD #[]
  let links := config.workers.map fun target => rules.find? (·.standby == target.claimant)
  let mut progress : Array (Option Idle × Nat) := Array.replicate config.workers.size (none, 0)
  repeat
    let mut next := #[]
    let mut failed := false
    for target in config.workers, provider in providers, link in links, (since, seen) in progress do
      let worker : Worker := ⟨target.claimant, target.baseline⟩
      let (watermark, signal) ← match link with
        | some rule => checkPressure ledger rule worker started seen
        | none => pure (seen, none)
      let effective := Pressure.effective worker signal
      match ← (reconcile ledger provider config.graceMs IO.monoMsNow effective since).toBaseIO with
      | .error error =>
        IO.eprintln s!"hydra-scheduler: warm-pool {target.name}: {error}"
        failed := true
        -- Forget idle evidence but never reuse a measurement on retry.
        next := next.push (none, watermark)
      | .ok (sample, action) =>
        let pressure := link.toList.map fun rule =>
          -- Only a positive signal identifies an interval that contributed to this turn.
          let endpoint := signal.toList.map fun _ => ("clockUsec", toJson watermark)
          ("pressure", Json.mkObj ([("source", toJson rule.source), ("cpuMilli", toJson signal)] ++ endpoint))
        IO.println (Json.mkObj ([("claimant", toJson target.claimant), ("name", toJson target.name),
          ("action", toJson (actionName action))] ++ pressure)).compress
        next := next.push (sample, watermark)
    (← IO.getStdout).flush
    if once then return if failed then 1 else 0
    progress := next
    IO.sleep config.intervalMs.toUInt32

end Hydra.Controller.WarmPool
