module

import HydraDirect.RunCli
import HydraFoundation.Cli
import HydraSqlSQLite.Client

open Hydra.Direct.RunCli

private def parseArgs : List String → Except String RunCommand
  | ["schedule"] => .ok .schedule
  | ["agent", nix, nixStore, store, storeDir] =>
    .ok (.agent nix nixStore store storeDir)
  | ["agent", "record-origin", nix, nixStore, origin, storeDir, sqlite, database, key] =>
    .ok (.recordOrigin nix nixStore origin storeDir sqlite database key)
  | "agent" :: "from-replicas" :: nix :: nixStore :: worker :: storeDir :: sqlite :: database ::
      key :: origin :: replicas =>
    .ok (.fromReplicas nix nixStore worker storeDir sqlite database key origin replicas)
  | "controller" :: evaluator :: nix :: nixStore :: store :: storeDir :: "--" :: evalArgs =>
    .ok (.controller evaluator nix nixStore store storeDir evalArgs)
  | _ => Hydra.Cli.failUsage usage

public def main (args : List String) : IO UInt32 := do
  try
    match Hydra.Cli.parseWithHelp usage parseArgs args with
    | .ok (.help text) => IO.println text *> pure 0
    | .ok (.parsed cmd) => execute cmd
    | .error err =>
      IO.eprintln err
      reply (failure "usage" "invalid command arguments") 2
  catch cause =>
    reply (failure "input" (toString cause)) 2
  finally
    Hydra.Sql.SQLite.closePool
