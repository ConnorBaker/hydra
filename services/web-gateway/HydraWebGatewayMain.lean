module

import HydraFoundation.Cli
import HydraSqlPostgres.Service
import HydraSqlSQLite.Client
import HydraWeb.Bootstrap

open Hydra.Web.Bootstrap

private def closePools : IO Unit :=
  try Hydra.Sql.Postgres.closePool
  finally Hydra.Sql.SQLite.closePool

public def main (args : List String) : IO UInt32 := do
  try
    match Hydra.Cli.parseWithHelp usageText parseArgs args with
    | .ok (.help text) => IO.println text *> pure 0
    | .ok (.parsed cmd) => execute cmd *> pure 0
    | .error err => Hydra.Cli.exitError err
  finally
    closePools
