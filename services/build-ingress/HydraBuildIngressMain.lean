module

import HydraFoundation.Cli
import HydraQueueSQLite.BuildIngress
import HydraQueueRpc.BuildIngress
import HydraSqlSQLite.Client

open Hydra.Controller.BuildIngress

private def listen (file : String) (port : UInt16) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (scope, service) ← SQLite.openService json
  Native.listen scope service port

private def usage := "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT"

private def parseArgs : List String → Except String (String × UInt16)
  | [file, bind] => do
    if bind.startsWith "[" then Hydra.Cli.failUsage usage
    let ("127.0.0.1", port) ← (Hydra.Config.parseHostPort bind).mapError (fun _ => usage)
      | Hydra.Cli.failUsage usage
    return (file, port)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun (file, port) =>
    try listen file port
    finally Hydra.Sql.SQLite.closePool
