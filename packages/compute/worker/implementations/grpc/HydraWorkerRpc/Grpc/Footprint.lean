module

public import Vir.Hash
public import HydraWorkerRpc.Grpc.Footprint.Generated
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraAuthority.GrantProposal
public import HydraTransport.Grpc
import HydraTransport.Proto.Strict

/-! Read one named realization's missing uncompressed NAR bytes from its
provisioned worker. The listener exposes no path inventory or staging action.
A trusted route must keep the named store incarnation fixed during comparison. -/

public section

namespace Hydra.Agent.Grpc.Footprint

open hydra_footprint_v1 (FootprintRequest FootprintReply)

abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

def service := "hydra.footprint.v1.WorkerFootprint"
private def method := "Observe"
def maxRequest := 32768
def maxReply := 132
def maxReceived := 32768

def validScope (value : String) : Bool :=
  !value.trimAscii.isEmpty && value.utf8ByteSize ≤ 256 && !value.contains '\x00'

/-- Keep the whole proposed call, including any replacement expectation.
A new physical request gets its own challenge even for an identical call. -/
def encodeRequest (token : ByteArray) (scope : String) (call : Call) : ByteArray :=
  FootprintRequest.encode ⟨token, scope, toString call.request.claimant, call.request.descriptor,
    toString call.key.request, toString call.key.generation, toString call.operation,
    call.request.expected.elim "" toString⟩

/-- Reconstruct with the configured claimant and store pin before comparing
bytes. The local observer still has to resolve the exact launch scope. -/
def decodeRequest (claimant : UInt64) (scope : String) (bytes : ByteArray) : Except String Call := do
  unless bytes.size ≤ maxRequest && validScope scope do throw "invalid footprint request or scope"
  let wire ← FootprintRequest.decode bytes
  unless wire.invocation.size == 32 && wire.descriptor.utf8ByteSize ≤ 16384 do
    throw "invalid footprint invocation or descriptor size"
  let call : Call := ⟨⟨← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.request "footprint identifier",
      ← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.generation "footprint identifier"⟩,
    ← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.operation "footprint identifier",
    ⟨claimant, wire.expected.toNat?, wire.descriptor⟩⟩
  unless encodeRequest wire.invocation scope call == bytes do throw "noncanonical or misrouted footprint request"
  discard <| LaunchDescriptor.NamedCapacity.interpret wire.descriptor
  return call

def encodeReply (request : ByteArray) (missing : Nat) : ByteArray :=
  FootprintReply.encode ⟨Vir.sha256 request, toString missing⟩

private def candidate (bytes : ByteArray) : Option Nat := do
  guard (bytes.size ≤ maxReply)
  let reply ← (FootprintReply.decode bytes).toOption
  guard (reply.missing_nar_bytes.utf8ByteSize ≤ 64)
  reply.missing_nar_bytes.toNat?

/-- A missing field cannot represent a measured zero. -/
def decodeReply (request bytes : ByteArray) : Option Nat :=
  match candidate bytes with
  | none => none
  | some missing => if bytes = encodeReply request missing then some missing else none

private def handlerSpec (claimant : UInt64) (scope : String)
    (observe : String → IO (Option Nat)) :
    Hydra.Transport.Grpc.UnaryHandlerSpec (ByteArray × Call) (ByteArray × Nat) where
  decode bytes :=
    ((decodeRequest claimant scope bytes).mapError fun _ => "invalid footprint request").map (bytes, ·)
  action | (bytes, call) => do
    let .ok (some missing) ← (observe call.request.descriptor).toBaseIO
      | return .error (.unavailable "footprint unavailable")
    unless (toString missing).utf8ByteSize ≤ 64 do
      return .error (.unavailable "footprint exceeds reply limit")
    return .ok (bytes, missing)
  encode | (bytes, missing) => encodeReply bytes missing

def handle (claimant : UInt64) (scope : String)
    (observe : String → IO (Option Nat)) : _root_.Grpc.UnaryHandler :=
  (handlerSpec claimant scope observe).handler

/-- Only opt in on a trusted listener. The observer must check the worker's
provisioned route and read metadata for the requested derivation alone. -/
def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : String → IO (Option Nat)) : _root_.Grpc.Server :=
  (handlerSpec claimant scope observe).register server service method

/-- The single connection action shared by the client and its correspondence proof. -/
def fetchMethod (method : String) (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  Hydra.Transport.Grpc.UnaryEndpoint.callBodyBefore
    ⟨service, method, "worker footprint", maxReply, maxReceived⟩ endpoint untilMs request

def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  fetchMethod method endpoint untilMs request

/-- Apply the earlier of the comparison deadline and the route deadline.
Any transport, status or decoding failure leaves the estimate unknown. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (call : Call) (deadline : Nat) : IO (Option Nat) := do
  let untilMs := min deadline (← endpoint.deadline)
  unless call.request.claimant == claimant && (← IO.monoMsNow) < untilMs do return none
  let some missing ← Hydra.Transport.Grpc.ChallengeEchoSpec.tryCall
    { endpoint := ⟨service, method, "worker footprint", maxReply, maxReceived⟩
      maxRequestBytes := maxRequest
      encodeRequest := fun token => encodeRequest token scope call
      decodeReply := fun request bytes =>
        (decodeReply request bytes).elim (.error "invalid worker footprint reply") .ok }
    endpoint (some untilMs)
    | return none
  return if (← IO.monoMsNow) < untilMs then some missing else none

end Hydra.Agent.Grpc.Footprint
