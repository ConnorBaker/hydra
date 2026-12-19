module

public import HydraTransport.Grpc

/-! Bounded native h2c calls to one evaluator authority. -/

@[expose] public section

namespace Hydra.Evaluator.Grpc

/-- A route to the evaluator. Each physical unary call owns its socket. -/
structure Endpoint where
  /-- The configured IPv4 address or DNS name. -/
  host : String
  /-- The h2c port served by this evaluator. -/
  port : UInt16
  /-- The deadline budget in monotonic milliseconds. -/
  timeoutMs : Nat := 10000

/-- Start one wall-clock budget, which can span several physical calls. -/
def Endpoint.deadline (endpoint : Endpoint) : BaseIO Nat := do
  return (← IO.monoMsNow) + endpoint.timeoutMs

/-- Normalize `localhost` to `127.0.0.1` for dialing while preserving the
original host as the HTTP `:authority`. -/
def Endpoint.route (endpoint : Endpoint) : IO Hydra.Transport.Grpc.Endpoint := do
  unless Hydra.Transport.Grpc.validClientHost endpoint.host do
    throw (IO.userError "expected an evaluator IPv4 address or DNS name")
  let host := if endpoint.host == "localhost" then "127.0.0.1" else endpoint.host
  return ⟨host, endpoint.port, endpoint.timeoutMs⟩

/-- Resolve once for each physical call, including each range of a report.
Keep the original host as the HTTP authority and retain the local IPv4 alias.
The same wire budget covers the handshake, receive loop and response. -/
def Endpoint.withResponseBefore [Inhabited α] (endpoint : Endpoint) (deadline : Nat)
    (service method : String) (request : ByteArray) (wireBytes : Nat)
    (consume : H2.Response → Std.Async.Async α)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) : IO α := do
  let route ← endpoint.route
  route.withConnectionBefore deadline (maxReceivedWireBytes := some wireBytes) (resolve := resolve)
      fun connection => do
    consume (← Hydra.Transport.Grpc.boundedUnaryResponse connection wireBytes
      service method endpoint.host request)

/-- Send one unary request on an owned connection before `deadline`,
verifying response framing and preserving `Framed` evidence across the race. -/
def Endpoint.callCheckedBefore (endpoint : Endpoint) (spec : Hydra.Transport.Grpc.UnaryEndpoint)
    (deadline : Nat) (request : ByteArray)
    (resolve : Hydra.Transport.Grpc.AddressResolver := Hydra.Transport.Grpc.systemResolve) :
    IO (Except String _root_.Grpc.CallResult) := do
  let route ← endpoint.route
  spec.callCheckedBefore route deadline request (authority := endpoint.host) (resolve := resolve)

/-- Dial, perform the HTTP/2 handshake, and make one native unary call before
the absolute monotonic deadline. Closing the owned socket interrupts pending
operations and isolates any reply to the retired call from a later attempt.
An expired deadline supplies no observation of the remote effect. -/
def Endpoint.callBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (maxReceivedWireBytes : Option Nat := none) : IO _root_.Grpc.CallResult := do
  let budget := maxReceivedWireBytes.getD Hydra.Transport.Grpc.defaultUnaryWireBytes
  endpoint.withResponseBefore deadline service method request budget fun response => do
    Hydra.Transport.Grpc.unaryResult _root_.Grpc.Message.defaultMaxMsgSize response

/-- Wire bound for a provisioned journal name, in UTF-8 bytes. -/
def maxJournalLabelBytes := 1024

/-- Check the wire representation. Journal provisioning separately establishes identity. -/
def validJournalLabel (label : String) : Bool :=
  !label.trimAscii.isEmpty && label.utf8ByteSize ≤ maxJournalLabelBytes

/-- Obtain the complete HTTP/2 response for an authority-qualified unary
operation. The adapter checks its status and all frames before accepting it. -/
def Endpoint.responseBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (maxReceivedWireBytes : Nat) : IO H2.Response := do
  endpoint.withResponseBefore deadline service method request maxReceivedWireBytes pure

end Hydra.Evaluator.Grpc
