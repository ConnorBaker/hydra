module

public import HydraElasticityFiles.Planning.Baseline.Relay
public import HydraElasticityRpc.Planning.Baseline.Grpc

/-! Poll the operator's fixed baseline endpoint independently of the scaler. -/

public section

namespace Hydra.Controller.Planning.Baseline.Relay

open Lean

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected baseline relay field {key}"

private def checkFieldObj (obj : Std.TreeMap.Raw String Json compare) (key : String)
    (allowed : List String) : Except String (Std.TreeMap.Raw String Json compare) := do
  let some raw := obj.get? key | throw s!"property not found: {key}"
  onlyFields raw allowed
  raw.getObj?

private def parseConfig (json : Json) : Except String Config := do
  onlyFields json ["host", "port", "timeoutMs", "intervalMs", "meter"]
  let obj ← json.getObj?
  let meterObj ← checkFieldObj obj "meter" ["sample", "expected", "maxAgeUsec", "persistUsec"]
  let expectedObj ← checkFieldObj meterObj "expected" ["worker", "scope", "clockId", "incarnation"]
  discard <| checkFieldObj expectedObj "scope" ["provider", "identity", "domain", "memoryBasis"]
  let config : Config ← fromJson? json
  config.validate
  return config

private def report : Option Pair → Json
  | none => Json.mkObj [("published", toJson false)]
  | some pair => Json.mkObj [
    ("published", toJson true),
    ("cpuMilli", toJson (WarmPool.Pressure.rate pair)),
    ("lastAtMs", toJson pair.lastAtMs),
    ("clockUsec", toJson pair.last.clockUsec),
    ("intervalUsec", toJson (pair.last.clockUsec - pair.first.clockUsec))]

/-- Poll once or continuously. A missing reading leaves the previous
publication intact. One-shot success means a file was replaced. -/
def runFile (path : System.FilePath) (once : Bool) : IO UInt32 := do
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= parseConfig)
  let read := Grpc.read ⟨config.host, config.port.toUInt16, config.timeoutMs⟩
  repeat
    let result ← relayOnce config read
    IO.println (report result).compress
    (← IO.getStdout).flush
    if once then return if result.isSome then 0 else 1
    IO.sleep config.intervalMs.toUInt32

end Hydra.Controller.Planning.Baseline.Relay
