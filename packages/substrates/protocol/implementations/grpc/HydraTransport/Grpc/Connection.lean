module

public import HydraTransport.Grpc

@[expose] public section

namespace Hydra.Transport.Grpc

/-- Open a cleartext HTTP/2 connection to a numeric IPv4 address or
localhost for sequential unary calls and close
it on either return or failure. The callback owns the connection for its
duration. It must not retain the channel or issue overlapping calls. -/
def UnaryChannel.withH2c (host : String) (port : UInt16) (run : UnaryChannel → IO α) : IO α := do
  let some address := ipv4Address? host
    | throw (IO.userError "expected an IPv4 address or localhost")
  if host.contains '\x00' || port == 0 then
    throw (IO.userError "expected a gRPC host and nonzero port")
  let connection ← H2.Client.connectH2c address.toString port
  try
    run ⟨connection, ({ host, port } : Endpoint).authority⟩
  finally
    connection.transport.close.block

end Hydra.Transport.Grpc
