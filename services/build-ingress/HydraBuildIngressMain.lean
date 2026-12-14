import HydraQueue.BuildIngress.SQLite
import HydraQueueRpc.BuildIngress

open Hydra.Controller.BuildIngress

private def listen (file : String) (port : UInt16) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let (scope, service) ← SQLite.openService json
  Native.listen scope service port

private def usage := "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT"

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [file, bind] => do
    let ["127.0.0.1", port] := bind.splitOn ":" | throw (IO.userError usage)
    let some n := port.toNat? | throw (IO.userError usage)
    unless 0 < n && n < UInt16.size do throw (IO.userError usage)
    listen file n.toUInt16
  | _ => throw (IO.userError usage)
