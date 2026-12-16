module

public import HydraElasticityKubernetes.WarmPool
public import HydraElasticityFiles.WarmPool.Pressure
import HydraWorker.ReservationScope.Core

/-! Read a target binding without opening the scheduler's SQLite ledger. -/

namespace Hydra.Controller.WarmPool

open Lean

/-- Policy, Kubernetes targets and optional pressure samples shared by the
warm-pool commands. Storage configuration belongs to the caller. -/
public structure Settings where
  /-- Number of serial lanes used during continuous reconciliation. -/
  parallelism : Nat
  /-- Delay between successive sweeps of a lane, in milliseconds. -/
  intervalMs : Nat
  /-- Minimum uninterrupted idle interval before contraction. -/
  graceMs : Nat
  /-- Trusted Kubernetes provider credentials and client. -/
  kubernetes : Kubernetes.Config
  /-- Ordered and pinned fleet, with one target per claimant. -/
  workers : Array Kubernetes.Target
  /-- Optional file-based pressure evidence for selected targets. -/
  pressure : Option (Array Pressure.FileRule) := none
  deriving FromJson

/-- Legacy SQLite command and directory-observer configuration. -/
public structure Config where
  /-- Optional path to the SQLite client. -/
  sqlite : Option System.FilePath
  /-- Retained SQLite ledger path. -/
  ledger : System.FilePath
  /-- Expected ledger identity. -/
  history : String
  /-- Expected activation scope. -/
  scope : String
  /-- Provider and controller settings. -/
  settings : Settings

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

/-- Read provider and policy fields. The calling adapter checks its
own top-level field inventory and storage binding. -/
public def parseSettings (json : Json) : Except String Settings := do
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
  let config : Settings ← fromJson? <|
    if (← json.getObj?).contains "parallelism" then json else json.setObjVal! "parallelism" (toJson 1)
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

/-- Read the original SQLite command format, also used by the directory
observer to check the scheduler's retained binding. -/
public def parseConfig (json : Json) : Except String Config := do
  onlyFields json ["sqlite", "ledger", "history", "scope", "parallelism", "intervalMs", "graceMs",
    "kubernetes", "workers", "pressure"]
  let history : String ← json.getObjValAs? String "history"
  let scope : String ← json.getObjValAs? String "scope"
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw "expected retained warm pool history and scope"
  return ⟨← json.getObjValAs? (Option System.FilePath) "sqlite",
    ← json.getObjValAs? System.FilePath "ledger", history, scope, ← parseSettings json⟩

/-- Select one pinned Kubernetes target for an independent observer.
Parsing the scaler configuration acquires no epoch and opens no gates. -/
public def readTarget (file ledger : System.FilePath) (history scope : String) (claimant : UInt64) :
    IO (Kubernetes.Config × Kubernetes.Target) := do
  let config ← IO.ofExcept ((Json.parse (← IO.FS.readFile file)).bind parseConfig)
  unless config.ledger == ledger && config.history == history && config.scope == scope do
    throw (IO.userError "warm pool does not match the named queue")
  let some target := config.settings.workers.find? (·.claimant == claimant)
    | throw (IO.userError "expected a configured warm pool claimant")
  return (config.settings.kubernetes, target)

end Hydra.Controller.WarmPool
