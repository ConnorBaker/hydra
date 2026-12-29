module

import HydraFoundation.Cli
import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraSqlSQLite.Client
import HydraWebLocal.Command

open Lean Hydra.Web Hydra.Jobset

private def archiveConfig (file : String) : IO SQLite.AttemptLogs.Config :=
  Hydra.Cli.readJsonFile file "invalid attempt archive configuration"

private def usage := String.intercalate "\n" [
  "usage: hydra-direct-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
  "       hydra-direct-gateway --init-attempt-logs [SQLITE] DATABASE > ARCHIVE.json",
  "       hydra-direct-gateway --record-attempt-logs ARCHIVE.json CONFIG [PORT]",
  "       hydra-direct-gateway --serve-attempt-logs ARCHIVE.json CONFIG [PORT]",
  "Only --serve-attempt-logs exposes archived logs to loopback HTTP clients.",
  "       hydra-direct-gateway --attempt-bindings ARCHIVE.json STEP.json",
  "       hydra-direct-gateway --attempt-result ARCHIVE.json BINDING.json",
  "       hydra-direct-gateway --read-attempt-log ARCHIVE.json BINDING.json",
  "Keep archive files private. Log bytes can contain secrets.",
  "Runs jobsets in this process. For remote jobsets or external planners,",
  "use hydra-web with this gateway configuration or hydra-local-web with a deployment."]

private def readConfig (config : Json) : IO Jobsets.Config := do
  IO.ofExcept <| Hydra.Config.decodeObj config fun fields =>
    Hydra.Config.checkFields fields
        #["tools", "jobsets", "workers", "localBuildLogs", "localBuildProgress", "realizationPlanner"]
        (fun field => s!"unsupported direct gateway field {field}\n{usage}") *>
      Hydra.Config.Validate.guard ((fields.get? "realizationPlanner").all (· == .null))
        s!"unsupported direct gateway field realizationPlanner\n{usage}"
  Command.directConfig config (← Command.readTools config)

private def withArchiveReader (archive file : String) (decode : Json → Except String α)
    (act : AttemptLogs.Reader → α → IO Json) : IO Unit := do
  let input ← Hydra.Cli.readJsonWith file decode
  let reader ← SQLite.AttemptLogs.reader (← archiveConfig archive)
  IO.println (← act reader input).compress

private def initAttemptLogs (sqlite? : Option String) (database : String) : IO Unit := do
  let sqlite ← match sqlite? with
    | some path => pure path
    | none => do
      let some path ← IO.getEnv "HYDRA_WEB_SQLITE" | throw (IO.userError "supply the SQLite executable")
      pure path
  IO.println (toJson (← SQLite.AttemptLogs.provision sqlite database)).compress

private def parseArgs : List String → Except String (IO Unit)
  | ["--init-attempt-logs", database] => .ok (initAttemptLogs none database)
  | ["--init-attempt-logs", sqlite, database] => .ok (initAttemptLogs (some sqlite) database)
  | ["--attempt-bindings", archive, file] => .ok <|
    withArchiveReader archive file AttemptLogs.parseStepKey fun reader key =>
      return Json.arr ((← reader.bindings key).map AttemptLogs.bindingJson)
  | ["--attempt-result", archive, file] => .ok <|
    withArchiveReader archive file AttemptLogs.parseBinding fun reader binding => do
      let some lookup := reader.result? | throw (IO.userError "attempt results unavailable")
      let result ← AttemptLogs.readResult lookup binding
      return toJson (result.map AttemptLogs.CommandResult.json)
  | ["--read-attempt-log", archive, file] => .ok <|
    withArchiveReader archive file AttemptLogs.parseBinding fun reader binding =>
      toJson <$> reader.readAttemptLog binding
  | "--serve-attempt-logs" :: archive :: args => .ok do
    -- Nested help must not open the archive, even for a missing or invalid pin.
    if let [arg] := args then
      if Hydra.Cli.isHelpFlag arg then
        IO.println usage
        return
    let pin ← archiveConfig archive
    let reader ← SQLite.AttemptLogs.reader pin
    let sink ← SQLite.AttemptLogs.sink pin
    Command.listen usage readConfig (fun config serve => Jobsets.withAttemptLogs config sink serve)
      args (some reader)
  | "--record-attempt-logs" :: archive :: args => .ok <|
    Command.listen usage readConfig (fun config serve => do
      let sink ← SQLite.AttemptLogs.sink (← archiveConfig archive)
      Jobsets.withAttemptLogs config sink serve) args
  | "--reconcile" :: _ => .ok (throw (IO.userError "use hydra-web --reconcile for remote reconciliation"))
  | args => .ok (Command.listen usage readConfig (fun config serve => Jobsets.withLocalService config serve) args)

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun action =>
    try action finally Hydra.Sql.SQLite.closePool
