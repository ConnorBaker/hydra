module

public import HydraElasticityKubernetes.WarmPool
public import HydraElasticityFiles.WarmPool.Pressure

/-! Kubernetes roster, lane policy and optional pressure inputs for a warm pool. -/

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

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected warm pool field {key}"

private def checkFieldObj (obj : Std.TreeMap.Raw String Json compare) (key : String)
    (allowed : List String) : Except String (Std.TreeMap.Raw String Json compare) := do
  let some raw := obj.get? key | throw s!"property not found: {key}"
  onlyFields raw allowed
  raw.getObj?

private structure SettingsEnvelope where
  kubernetes : Kubernetes.Config
  workers : Array Json
  pressure : Option (Array Json) := none
  deriving FromJson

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
  let obj ← json.getObj?
  discard <| checkFieldObj obj "kubernetes" ["k3s", "kubectl", "kubeconfig", "namespace"]
  let envelope : SettingsEnvelope ← fromJson? json
  for worker in envelope.workers do
    onlyFields worker ["name", "uid", "claimant", "baseline"]
  if let some rules := obj.get? "pressure" then
    for rule in ← rules.getArr? do
      onlyFields rule ["source", "standby", "meter", "cpuMilli", "minIntervalUsec"]
      let meterObj ← checkFieldObj (← rule.getObj?) "meter" ["sample", "expected", "maxAgeUsec", "persistUsec"]
      let expectedObj ← checkFieldObj meterObj "expected" ["worker", "scope", "clockId", "incarnation"]
      discard <| checkFieldObj expectedObj "scope" ["provider", "identity", "domain", "memoryBasis"]
  let config : Settings ← fromJson? <|
    if obj.contains "parallelism" then json else json.setObjVal! "parallelism" (toJson 1)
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

end Hydra.Controller.WarmPool
