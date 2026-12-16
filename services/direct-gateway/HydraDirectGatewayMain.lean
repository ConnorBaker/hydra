import HydraWebLocal.Command

open Lean Hydra.Web

private def usage := String.intercalate "\n" [
  "usage: hydra-direct-gateway CONFIG [PORT] (default 8089, IPv4 loopback)",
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
  | "--reconcile" :: _ => throw (IO.userError "use hydra-web --reconcile for remote reconciliation")
  | args => Command.listen usage readConfig (fun config serve => Jobsets.withLocalService config serve) args
