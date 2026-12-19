module

import HydraFoundation.Cli
import HydraJobsetApi.AttemptLogs
import HydraJobsetSQLite.AttemptLogs
import HydraWebLocal.Command

open Lean Hydra.Web Hydra.Jobset

namespace Archive

open Hydra.Jobset.SQLite.AttemptLogs

private def json (file : String) : IO Json :=
  Hydra.Cli.parseJsonFile file

private def config (file : String) : IO Config := do
  let value ← json file
  let c : Config ← IO.ofExcept (fromJson? value)
  unless toJson c == value do throw (IO.userError "invalid attempt archive configuration")
  return c

end Archive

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
    fields.foldl (init := .ok ()) fun acc field value =>
      if ["tools", "jobsets", "workers", "localBuildLogs", "localBuildProgress"].contains field ||
          (field == "realizationPlanner" && value == .null) then
        acc
      else
        acc *> .fail s!"unsupported direct gateway field {field}\n{usage}"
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
  | args => .ok (.listen args)

private def execute : DirectCommand → IO Unit
  | .initAttemptLogs none database => do
    let some sqlite ← IO.getEnv "HYDRA_WEB_SQLITE" | throw (IO.userError "supply the SQLite executable")
    IO.println (toJson (← SQLite.AttemptLogs.provision sqlite database)).compress
  | .initAttemptLogs (some sqlite) database => do
    IO.println (toJson (← SQLite.AttemptLogs.provision sqlite database)).compress
  | .attemptBindings archive file => do
    let key ← IO.ofExcept (AttemptLogs.parseStepKey (← Archive.json file))
    let reader ← SQLite.AttemptLogs.reader (← Archive.config archive)
    IO.println (Json.arr ((← reader.bindings key).map AttemptLogs.bindingJson)).compress
  | .attemptResult archive file => do
    let binding ← IO.ofExcept (AttemptLogs.parseBinding (← Archive.json file))
    let reader ← SQLite.AttemptLogs.reader (← Archive.config archive)
    let some lookup := reader.result? | throw (IO.userError "attempt results unavailable")
    let result ← AttemptLogs.readResult lookup binding
    IO.println (toJson (result.map AttemptLogs.CommandResult.json)).compress
  | .readAttemptLog archive file => do
    let binding ← IO.ofExcept (AttemptLogs.parseBinding (← Archive.json file))
    let reader ← SQLite.AttemptLogs.reader (← Archive.config archive)
    IO.println (toJson (← reader.readAttemptLog binding)).compress
  | .serveAttemptLogs archive args => do
    let pin ← Archive.config archive
    let reader ← SQLite.AttemptLogs.reader pin
    let sink ← SQLite.AttemptLogs.sink pin
    Command.listen usage readConfig (fun config serve => Jobsets.withAttemptLogs config sink serve)
      args (some reader)
  | .recordAttemptLogs archive args =>
    Command.listen usage readConfig (fun config serve => do
      let sink ← SQLite.AttemptLogs.sink (← Archive.config archive)
      Jobsets.withAttemptLogs config sink serve) args
  | .reconcile => throw (IO.userError "use hydra-web --reconcile for remote reconciliation")
  | .listen args =>
    Command.listen usage readConfig (fun config serve => Jobsets.withLocalService config serve) args

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs execute
