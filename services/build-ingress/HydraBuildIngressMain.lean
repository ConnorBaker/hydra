module

import HydraFoundationIo.ServiceCli
import HydraQueueSQLite.BuildIngress
import HydraQueueRpc.BuildIngress
import HydraSqlSQLite.Client

open Cli Hydra.ServiceCli Hydra.Controller.BuildIngress

private def runServe (p : Parsed) : IO UInt32 := do
  let some file := (p.positionalArg? "config").map (·.as! System.FilePath)
    | throw (IO.userError "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT")
  let some bind := (p.positionalArg? "bind").bind (fun a => ParseableType.parse? (τ := EndpointAddr) a.value)
    | throw (IO.userError "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT")
  unless bind.host == "127.0.0.1" do
    throw (IO.userError "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT")
  let raw ← IO.FS.readFile file
  let json ← IO.ofExcept (Lean.Json.parse raw)
  let (scope, service) ← SQLite.openService json
  Native.listen scope service bind.port.val
  return 0

private def cmd : Cmd := `[Cli|
  "hydra-build-ingress" VIA runServe;
  "Serve the build ingress gRPC listener over SQLite."

  ARGS:
    config : System.FilePath; "Path to JSON ingress configuration."
    bind : EndpointAddr; "Loopback listen address (127.0.0.1:PORT)."
]

public def main (args : List String) : IO UInt32 :=
  runWithCleanup Hydra.Sql.SQLite.closePool cmd args
