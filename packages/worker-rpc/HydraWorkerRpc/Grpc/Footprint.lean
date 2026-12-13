import Vir.Hash
import HydraWorkerRpc.Grpc.Footprint.Generated
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraAuthority.GrantProposal
import HydraTransport.Grpc

/-! Read one named realization's missing uncompressed NAR bytes from its
provisioned worker. The listener exposes no path inventory or staging action.
A trusted route must keep the named store incarnation fixed during comparison. -/

namespace Hydra.Agent.Grpc.Footprint

open hydra_footprint_v1 (FootprintRequest FootprintReply)

abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

def service := "hydra.footprint.v1.WorkerFootprint"
private def method := "Observe"
def maxRequest := 32768
private def maxReply := 132
private def maxReceived := 32768

def validScope (value : String) : Bool :=
  !value.trimAscii.isEmpty && value.utf8ByteSize ≤ 256 && !value.contains '\x00'

/-- Keep the whole proposed call, including any replacement expectation.
A new physical request gets its own challenge even for an identical call. -/
def encodeRequest (token : ByteArray) (scope : String) (call : Call) : ByteArray :=
  FootprintRequest.encode ⟨token, scope, toString call.request.claimant, call.request.descriptor,
    toString call.key.request, toString call.key.generation, toString call.operation,
    call.request.expected.elim "" toString⟩

private def identifier (text : String) : Except String UInt64 := do
  let some n := text.toNat? | throw "invalid footprint identifier"
  unless n < UInt64.size do throw "footprint identifier exceeds uint64"
  return n.toUInt64

/-- Reconstruct with the configured claimant and store pin before comparing
bytes. The local observer still has to resolve the exact launch scope. -/
def decodeRequest (claimant : UInt64) (scope : String) (bytes : ByteArray) : Except String Call := do
  unless bytes.size ≤ maxRequest && validScope scope do throw "invalid footprint request or scope"
  let wire ← FootprintRequest.decode bytes
  unless wire.invocation.size == 32 && wire.descriptor.utf8ByteSize ≤ 16384 do
    throw "invalid footprint invocation or descriptor size"
  let call : Call := ⟨⟨← identifier wire.request, ← identifier wire.generation⟩,
    ← identifier wire.operation, ⟨claimant, wire.expected.toNat?, wire.descriptor⟩⟩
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

/-- Acceptance fixes the canonical number and digest of the submitted request.
Digest collision resistance, trusted delivery and freshness remain assumptions. -/
theorem decodeReply_exact {request bytes : ByteArray} {missing : Nat}
    (accepted : decodeReply request bytes = some missing) :
    bytes = encodeReply request missing := by
  unfold decodeReply at accepted
  split at accepted
  · contradiction
  · split at accepted
    · cases accepted
      assumption
    · contradiction

def handle (claimant : UInt64) (scope : String)
    (observe : String → IO (Option Nat)) : _root_.Grpc.UnaryHandler := fun bytes => do
  let .ok call := decodeRequest claimant scope bytes
    | return (ByteArray.empty, .invalidArgument "invalid footprint request")
  let .ok (some missing) ← (observe call.request.descriptor).toBaseIO
    | return (ByteArray.empty, .unavailable "footprint unavailable")
  unless (toString missing).utf8ByteSize ≤ 64 do
    return (ByteArray.empty, .unavailable "footprint exceeds reply limit")
  return (encodeReply bytes missing, .ok)

/-- Only opt in on a trusted listener. The observer must check the worker's
provisioned route and read metadata for the requested derivation alone. -/
def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : String → IO (Option Nat)) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server service method (handle claimant scope observe)

/-- The single connection action shared by the client and its correspondence proof. -/
def fetchMethod (method : String) (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  endpoint.withConnectionBefore untilMs (maxReceivedWireBytes := some maxReceived) fun connection => do
    let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection maxReceived
      service method endpoint.authority request
    Hydra.Transport.Grpc.unaryBody "worker footprint" maxReply response

def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  fetchMethod method endpoint untilMs request

/-- Apply the earlier of the comparison deadline and the route deadline.
Any transport, status or decoding failure leaves the estimate unknown. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (call : Call) (deadline : Nat) : IO (Option Nat) := do
  try
    let untilMs := min deadline (← endpoint.deadline)
    unless call.request.claimant == claimant && (← IO.monoMsNow) < untilMs do return none
    let request := encodeRequest (← IO.getRandomBytes 32) scope call
    let .ok decoded := decodeRequest claimant scope request | return none
    unless decoded = call do return none
    let bytes ← fetch endpoint untilMs request
    let missing := decodeReply request bytes
    if (← IO.monoMsNow) ≥ untilMs then return none
    return missing
  catch _ => return none

end Hydra.Agent.Grpc.Footprint
