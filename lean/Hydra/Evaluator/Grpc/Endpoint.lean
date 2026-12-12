import Hydra.Transport.Grpc

/-! Bounded native h2c calls to one evaluator authority. -/

namespace Hydra.Evaluator.Grpc

/-- A route to the evaluator. Each physical unary call owns its socket. -/
structure Endpoint where
  /-- The configured IPv4 address or local endpoint name. -/
  host : String
  /-- The h2c port served by this evaluator. -/
  port : UInt16
  /-- The deadline budget in monotonic milliseconds. -/
  timeoutMs : Nat := 10000

/-- Start one wall-clock budget, which can span several physical calls. -/
def Endpoint.deadline (endpoint : Endpoint) : BaseIO Nat := do
  return (← IO.monoMsNow) + endpoint.timeoutMs

/-- Dial, perform the HTTP/2 handshake, and make one native unary call before
the absolute monotonic deadline. Closing the owned socket interrupts pending
operations and isolates any reply to the retired call from a later attempt.
An expired deadline supplies no observation of the remote effect. -/
def Endpoint.callBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (maxReceivedWireBytes : Option Nat := none) : IO _root_.Grpc.CallResult := do
  let some address := Hydra.Transport.Grpc.ipv4Address? endpoint.host
    | throw (IO.userError "expected an IPv4 evaluator address")
  Hydra.Transport.Grpc.withConnectionBefore ⟨address, endpoint.port⟩ deadline
    (fun connection => _root_.Grpc.Client.unaryCallAsync connection service method endpoint.host request)
    maxReceivedWireBytes

/-- Wire bound for a provisioned journal name, in UTF-8 bytes. -/
def maxJournalLabelBytes := 1024

/-- Check the wire representation. Journal provisioning separately establishes identity. -/
def validJournalLabel (label : String) : Bool :=
  !label.trimAscii.isEmpty && label.utf8ByteSize ≤ maxJournalLabelBytes

/-- Obtain the complete HTTP/2 response for an authority-qualified unary
operation. The adapter checks its status and all frames before accepting it. -/
def Endpoint.responseBefore (endpoint : Endpoint) (deadline : Nat) (service method : String)
    (request : ByteArray) (maxReceivedWireBytes : Nat) : IO H2.Response := do
  let some address := Hydra.Transport.Grpc.ipv4Address? endpoint.host
    | throw (IO.userError "expected an IPv4 evaluator address")
  Hydra.Transport.Grpc.withConnectionBefore ⟨address, endpoint.port⟩ deadline
    (maxReceivedWireBytes := some maxReceivedWireBytes) fun connection => do
      let (stream, timeout) ← _root_.Grpc.Client.startUnaryAsync connection service method endpoint.host request
      H2.Client.awaitUnaryAsync connection stream timeout

end Hydra.Evaluator.Grpc
