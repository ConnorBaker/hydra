module

public import HydraElasticityKubernetes.WarmPool
public import HydraElasticityFiles.WarmPool.Pressure
import HydraFoundation.Config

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

private def checkObjFields (allowed : Array String) (json : Json) :
    Hydra.Config.Validate String Hydra.Config.JsonObj :=
  match json.getObj? with
  | .error err => .fail err
  | .ok obj => Hydra.Config.rejectUnknownFields obj allowed *> .ok obj

private def checkObj [FromJson α] (allowed : Array String) (json : Json) :
    Hydra.Config.Validate String α :=
  (checkObjFields allowed json).andThen fun _ => Hydra.Config.Validate.ofExcept (fromJson? json)

private def checkRule (json : Json) : Hydra.Config.Validate String Pressure.FileRule :=
  (checkObjFields #["source", "standby", "meter", "cpuMilli", "minIntervalUsec"] json).andThen
    fun ruleObj =>
      let meterCheck := Hydra.Config.fieldWith ruleObj "meter" fun raw =>
        (checkObjFields #["sample", "expected", "maxAgeUsec", "persistUsec"] raw).andThen
          fun meterObj =>
            Hydra.Config.fieldWith meterObj "expected" fun expRaw =>
              (checkObjFields #["worker", "scope", "clockId", "incarnation"] expRaw).andThen
                fun expObj =>
                  Hydra.Config.fieldWith expObj "scope"
                    (checkObjFields #["provider", "identity", "domain", "memoryBasis"])
      meterCheck *> Hydra.Config.Validate.ofExcept (fromJson? json)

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
  let config : Settings ← Hydra.Config.decodeObj json fun obj =>
    let kubernetes := Hydra.Config.fieldWith obj "kubernetes"
      (checkObj (α := Kubernetes.Config) #["k3s", "kubectl", "kubeconfig", "namespace"])
    let workers := Hydra.Config.fieldWith obj "workers" fun raw =>
      Hydra.Config.decodeArray raw
        (checkObj (α := Kubernetes.Target) #["name", "uid", "claimant", "baseline"])
    let pressure := match obj.get? "pressure" with
      | none => .ok none
      | some raw =>
        (some <$> Hydra.Config.decodeArray raw checkRule).mapErrors fun err => s!"pressure: {err}"
    (fun parallelism intervalMs graceMs kubernetes workers pressure =>
        { parallelism, intervalMs, graceMs, kubernetes, workers, pressure }) <$>
      Hydra.Config.fieldD obj "parallelism" 1 <*>
      Hydra.Config.field obj "intervalMs" <*>
      Hydra.Config.field obj "graceMs" <*>
      kubernetes <*>
      workers <*>
      pressure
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
