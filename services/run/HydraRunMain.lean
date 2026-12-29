module

import HydraDirect.RunCli
import HydraFoundation.Cli
import HydraSqlSQLite.Client

open Hydra.Direct.RunCli

public def main (args : List String) : IO UInt32 := do
  try
    match Hydra.Cli.parseWithHelp usage parseArgs args with
    | .ok (.help text) => IO.println text *> pure 0
    | .ok (.parsed action) => action
    | .error err =>
      IO.eprintln err
      reply (failure "usage" "invalid command arguments") 2
  catch cause =>
    reply (failure "input" (toString cause)) 2
  finally
    Hydra.Sql.SQLite.closePool
