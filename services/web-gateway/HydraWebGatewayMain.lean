module

import HydraFoundation.Cli
import HydraFoundationIo.ServiceCli
import HydraSqlPostgres.Service
import HydraSqlSQLite.Client
import HydraWeb.Bootstrap

open Hydra.Web.Bootstrap

private def closePools : IO Unit :=
  try Hydra.Sql.Postgres.closePool
  finally Hydra.Sql.SQLite.closePool

public def main (args : List String) : IO UInt32 := do
  let normalized := match args with
    | [cfg, port] =>
      if cfg.startsWith "--" then args
      else
        match Cli.ParseableType.parse? (τ := Hydra.ServiceCli.NonZeroPort) port with
        | some p => [cfg, toString p.val]
        | none => args
    | _ => args
  try
    match Hydra.Cli.parseWithHelp usageText parseArgs normalized with
    | .ok (.help text) => IO.println text *> pure 0
    | .ok (.parsed cmd) => execute cmd *> pure 0
    | .error err => throw (IO.userError err)
  finally
    closePools
