module

import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraSqlSQLite.Client
import HydraWebLocal.Command

open Lean Hydra.Web Hydra.Jobset

private def archiveConfig (file : String) : IO SQLite.AttemptLogs.Config :=
  Hydra.Cli.readJsonWith file <|
    Hydra.Config.decodeCanonical (fromJson? (α := SQLite.AttemptLogs.Config)) toJson
      (message := "invalid attempt archive configuration")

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

private inductive DirectCommand where
  | initAttemptLogs (sqlite : Option String) (database : String)
  | attemptBindings (archive file : String)
  | attemptResult (archive file : String)
  | readAttemptLog (archive file : String)
  | serveAttemptLogs (archive : String) (args : List String)
  | recordAttemptLogs (archive : String) (args : List String)
  | reconcile
  | listen (args : List String)

private def parseArgs : List String → Except String DirectCommand
  | ["--init-attempt-logs", database] => .ok (.initAttemptLogs none database)
  | ["--init-attempt-logs", sqlite, database] => .ok (.initAttemptLogs (some sqlite) database)
  | ["--attempt-bindings", archive, file] => .ok (.attemptBindings archive file)
  | ["--attempt-result", archive, file] => .ok (.attemptResult archive file)
  | ["--read-attempt-log", archive, file] => .ok (.readAttemptLog archive file)
  | "--serve-attempt-logs" :: archive :: args => .ok (.serveAttemptLogs archive args)
  | "--record-attempt-logs" :: archive :: args => .ok (.recordAttemptLogs archive args)
  | "--reconcile" :: _ => .ok .reconcile
  | args =>
    let rest := match args with
      | [cfg, port] =>
        match Cli.ParseableType.parse? (τ := Hydra.ServiceCli.NonZeroPort) port with
        | some p => [cfg, toString p.val]
        | none => args
      | _ => args
    .ok (.listen rest)

private def withArchiveReader (archive file : String) (decode : Json → Except String α)
    (act : AttemptLogs.Reader → α → IO Json) : IO Unit := do
  let input ← Hydra.Cli.readJsonWith file decode
  let reader ← SQLite.AttemptLogs.reader (← archiveConfig archive)
  IO.println (← act reader input).compress

private def execute : DirectCommand → IO Unit
  | .initAttemptLogs sqlite? database => do
    let sqlite ← match sqlite? with
      | some path => pure path
      | none => do
        let some path ← IO.getEnv "HYDRA_WEB_SQLITE" | throw (IO.userError "supply the SQLite executable")
        pure path
    IO.println (toJson (← SQLite.AttemptLogs.provision sqlite database)).compress
  | .attemptBindings archive file =>
    withArchiveReader archive file AttemptLogs.parseStepKey fun reader key =>
      return Json.arr ((← reader.bindings key).map AttemptLogs.bindingJson)
  | .attemptResult archive file =>
    withArchiveReader archive file AttemptLogs.parseBinding fun reader binding => do
      let some lookup := reader.result? | throw (IO.userError "attempt results unavailable")
      let result ← AttemptLogs.readResult lookup binding
      return toJson (result.map AttemptLogs.CommandResult.json)
  | .readAttemptLog archive file =>
    withArchiveReader archive file AttemptLogs.parseBinding fun reader binding =>
      toJson <$> reader.readAttemptLog binding
  | .serveAttemptLogs archive args => do
    if args.length == 1 && (args.head?.any Hydra.Cli.isHelpFlag) then
      IO.println usage
      return
    let pin ← archiveConfig archive
    let reader ← SQLite.AttemptLogs.reader pin
    let sink ← SQLite.AttemptLogs.sink pin
    Command.listen usage readConfig (fun config serve => Jobsets.withAttemptLogs config sink serve)
      args (some reader)
  | .recordAttemptLogs archive args =>
    Command.listen usage readConfig (fun config serve => do
      let sink ← SQLite.AttemptLogs.sink (← archiveConfig archive)
      Jobsets.withAttemptLogs config sink serve) args
  | .reconcile => throw (IO.userError "use hydra-web --reconcile for remote reconciliation")
  | .listen args =>
    Command.listen usage readConfig (fun config serve => Jobsets.withLocalService config serve) args

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun cmd =>
    try execute cmd
    finally Hydra.Sql.SQLite.closePool
