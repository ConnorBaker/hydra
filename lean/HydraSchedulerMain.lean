import Hydra.Scheduler.Grpc

def main (args : List String) : IO UInt32 := do
  let [address] := args | throw (IO.userError "usage: hydra-scheduler HOST:PORT")
  let [host, portText] := address.splitOn ":" | throw (IO.userError "expected HOST:PORT")
  let some port := portText.toNat? | throw (IO.userError "expected a decimal port")
  if host.trimAscii.isEmpty || port == 0 || port >= 65536 then
    throw (IO.userError "expected a host and a port in 1 through 65535")
  let server := Hydra.Scheduler.Grpc.register Grpc.Server.empty
  Grpc.Server.serveH2c server { host, port := port.toUInt16 }
  return 0
