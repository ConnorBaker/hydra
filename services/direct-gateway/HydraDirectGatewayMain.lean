import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraWebLocal.Command

open Lean Hydra.Web Hydra.Jobset

namespace Archive

open Hydra.Jobset.SQLite.AttemptLogs

private def json (file : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

private def config (file : String) : IO Config := do
  let value ← json file
  let c : Config ← IO.ofExcept (fromJson? value)
  unless toJson c == value do throw (IO.userError "invalid attempt archive configuration")
  return c

end Archive

private def usage := String.intercalate "\n" [
  "usage: hydra-direct-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-direct-gateway --init-attempt-logs SQLITE DATABASE > ARCHIVE.json",
  "       hydra-direct-gateway --record-attempt-logs ARCHIVE.json CONFIG [PORT]",
  "       hydra-direct-gateway --attempt-bindings ARCHIVE.json STEP.json",
  "       hydra-direct-gateway --read-attempt-log ARCHIVE.json BINDING.json",
  "Keep archive files private. Log bytes can contain secrets.",
  "Runs jobsets in this process. For remote jobsets or external planners,",
  "use hydra-web with this gateway configuration or hydra-local-web with a deployment."]

private def readConfig (config : Json) : IO Jobsets.Config := do
  let fields ← IO.ofExcept config.getObj?
  for (field, value) in fields do
    unless ["tools", "jobsets", "workers", "localBuildLogs", "localBuildProgress"].contains field ||
        (field == "realizationPlanner" && value == .null) do
      throw (IO.userError s!"unsupported direct gateway field {field}\n{usage}")
  Command.directConfig config (← Command.readTools config)

def main : List String → IO Unit
  | ["--init-attempt-logs", sqlite, database] => do
    IO.println (toJson (← SQLite.AttemptLogs.provision sqlite database)).compress
  | ["--attempt-bindings", archive, file] => do
    let key ← IO.ofExcept (AttemptLogs.parseStepKey (← Archive.json file))
    let reader ← SQLite.AttemptLogs.reader (← Archive.config archive)
    IO.println (Json.arr ((← reader.bindings key).map AttemptLogs.bindingJson)).compress
  | ["--read-attempt-log", archive, file] => do
    let binding ← IO.ofExcept (AttemptLogs.parseBinding (← Archive.json file))
    let reader ← SQLite.AttemptLogs.reader (← Archive.config archive)
    IO.println (toJson (← reader.readAttemptLog binding)).compress
  | "--record-attempt-logs" :: archive :: args =>
    Command.listen usage readConfig (fun config serve => do
      let sink ← SQLite.AttemptLogs.sink (← Archive.config archive)
      Jobsets.withAttemptLogs config sink serve) args
  | "--reconcile" :: _ => throw (IO.userError "use hydra-web --reconcile for remote reconciliation")
  | args => Command.listen usage readConfig (fun config serve => Jobsets.withLocalService config serve) args
