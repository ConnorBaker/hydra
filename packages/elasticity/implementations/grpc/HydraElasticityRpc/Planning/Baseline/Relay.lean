import HydraElasticityFiles.Planning.Baseline.Relay
import HydraElasticityRpc.Planning.Baseline.Grpc

/-! Poll the operator's fixed baseline endpoint independently of the scaler. -/

namespace Hydra.Controller.Planning.Baseline.Relay

open Lean

private def onlyFields (json : Json) (allowed : List String) : Except String Unit := do
  for (key, _) in ← json.getObj? do
    unless allowed.contains key do throw s!"unexpected baseline relay field {key}"

private def parseConfig (json : Json) : Except String Config := do
  onlyFields json ["host", "port", "timeoutMs", "intervalMs", "meter"]
  let meter ← json.getObjVal? "meter"
  onlyFields meter ["sample", "expected", "maxAgeUsec", "persistUsec"]
  let expected ← meter.getObjVal? "expected"
  onlyFields expected ["worker", "scope", "clockId", "incarnation"]
  onlyFields (← expected.getObjVal? "scope") ["provider", "identity", "domain", "memoryBasis"]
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
