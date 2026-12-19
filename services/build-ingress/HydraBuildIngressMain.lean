module

import HydraFoundation.Cli
import HydraQueueSQLite.BuildIngress
import HydraQueueRpc.BuildIngress

open Hydra.Controller.BuildIngress

private def listen (file : String) (port : UInt16) : IO Unit := do
  let json ← Hydra.Cli.parseJsonFile file
  let (scope, service) ← SQLite.openService json
  Native.listen scope service port

private def usage := "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT"

private def parseArgs : List String → Except String (String × UInt16)
  | [file, bind] => do
    let ["127.0.0.1", port] := bind.splitOn ":" | Hydra.Cli.failUsage usage
    let some n := port.toNat? | Hydra.Cli.failUsage usage
    unless 0 < n && n < UInt16.size do Hydra.Cli.failUsage usage
    return (file, n.toUInt16)
  | _ => Hydra.Cli.failUsage usage

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchUnit usage parseArgs fun (file, port) => listen file port
