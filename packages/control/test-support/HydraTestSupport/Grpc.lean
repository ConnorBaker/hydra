module

public import HydraTransport.Grpc
public import HydraTestSupport.Net

/-! Ephemeral loopback gRPC test server helpers for standalone Hydra Lean tests. -/

public section

namespace Hydra.TestSupport

open Std.Async Std.Net
open Hydra.Transport

/-- Run `action` against an ephemeral h2c HTTP/2 peer serving `handler` for up to
`connections` sequential accepted connections on IPv4 loopback. -/
def withH2Peer {α : Type} (handler : H2.StreamHandler) (connections : Nat := 1)
    (timeoutMs : Nat := 5000) (backlog : UInt32 := 16)
    (action : Grpc.Endpoint → IO α) : IO α :=
  withLoopbackListener backlog fun listener port => do
    let peer ← IO.asTask (prio := .dedicated) (do
      for _ in [:connections] do
        let socket ← listener.accept
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
        catch
        | .resourceVanished .. => pure ()
        | cause => throw cause
        finally
          socket.close : Async Unit).block
    try
      action ⟨"127.0.0.1", port, timeoutMs⟩
    finally
      listener.close
      let _ ← IO.wait peer

/-- Run `action` against an ephemeral unary gRPC server on IPv4 loopback. -/
def withGrpcServer {α : Type} (server : _root_.Grpc.Server) (connections : Nat := 1)
    (timeoutMs : Nat := 5000) (backlog : UInt32 := 16)
    (action : Grpc.Endpoint → IO α) : IO α :=
  withH2Peer server.handlerFor connections timeoutMs backlog action

end Hydra.TestSupport
