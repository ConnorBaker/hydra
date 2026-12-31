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

open LaunchDescriptor.NamedCapacity (Selection select)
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

-- The enclosing request supplies the byte and scope checks. Reconstruct
-- with the configured claimant and store pin before comparing bytes.
private def decodeMember (claimant : UInt64) (scope : String) (bytes : ByteArray) (wire : FootprintRequest) :
    Except String (ByteArray × Completion.Key × Selection) := do
  unless wire.invocation.size == 32 && wire.descriptor.utf8ByteSize ≤ 16384 do
    throw "invalid footprint invocation or descriptor size"
  let call : Call := ⟨⟨← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.request "footprint identifier",
      ← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.generation "footprint identifier"⟩,
    ← Hydra.Transport.Proto.Strict.canonicalUInt64 wire.operation "footprint identifier",
    ⟨claimant, wire.expected.toNat?, wire.descriptor⟩⟩
  unless encodeRequest wire.invocation scope call == bytes do throw "noncanonical or misrouted footprint request"
  return (wire.invocation, call.key, ← select wire.descriptor)

/-- Preserve the invocation and checked selection of one canonical call. -/
def decodeRequest (claimant : UInt64) (scope : String) (bytes : ByteArray) :
    Except String (ByteArray × Completion.Key × Selection) := do
  unless bytes.size ≤ maxRequest && validScope scope do throw "invalid footprint request or scope"
  decodeMember claimant scope bytes (← FootprintRequest.decode bytes)

private def replyBytes (request : ByteArray) (digits : String) : ByteArray :=
  FootprintReply.encode ⟨Vir.sha256 request, digits⟩

def encodeReply (request : ByteArray) (missing : Nat) : ByteArray :=
  replyBytes request (toString missing)

/-- A missing field cannot represent a measured zero. -/
def decodeReply (request bytes : ByteArray) : Option Nat := do
  guard (bytes.size ≤ maxReply)
  let reply ← (FootprintReply.decode bytes).toOption
  guard (reply.missing_nar_bytes.utf8ByteSize ≤ 64)
  let missing ← reply.missing_nar_bytes.toNat?
  guard (bytes = encodeReply request missing)
  return missing

/-- Observe exactly one checked selection or a checked group. The reply
always cites the complete ordered request, not just the selected work. -/
private def handler (decode : ByteArray → Except String (Array Selection)) (invalid label : String)
    (observe : Array Selection → IO (Option Nat)) : _root_.Grpc.UnaryHandler :=
  let unavailable := label ++ " unavailable"
  Transport.Grpc.encodedHandler (fun bytes => (decode bytes).toOption.map (bytes, ·)) invalid
    fun (bytes, jobs) => Transport.Grpc.checkedAction (observe jobs) unavailable fun result => do
      let some missing := result | throw (.unavailable unavailable)
      let digits := toString missing
      unless digits.utf8ByteSize ≤ 64 do
        throw (.unavailable (label ++ " exceeds reply limit"))
      return replyBytes bytes digits

def handle (claimant : UInt64) (scope : String) :
    (Array Selection → IO (Option Nat)) → _root_.Grpc.UnaryHandler :=
  handler (fun bytes => (decodeRequest claimant scope bytes).map (fun (_, _, job) => #[job]))
    "invalid footprint request" "footprint"

def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : Array Selection → IO (Option Nat)) : _root_.Grpc.Server :=
  Transport.Grpc.registerUnary server service method (handle claimant scope observe)

/-- Once preflight succeeds, send one fresh challenge and check the same
deadline again after accepting its exact reply. -/
private def probe (endpoint : Transport.Grpc.Endpoint) (method invalid : String) (untilMs : Nat)
    (encode : ByteArray → ByteArray) : IO (Option Nat) := do
  let some missing ← Transport.Grpc.ChallengeEchoSpec.tryCall
    { endpoint := ⟨service, method, "worker footprint", maxReply, maxReceived⟩
      maxRequestBytes := maxRequest
      encodeRequest := encode
      decodeReply := fun request bytes => (decodeReply request bytes).elim (.error invalid) .ok }
    endpoint (some untilMs)
    | return none
  return if (← IO.monoMsNow) < untilMs then some missing else none

def client (endpoint : Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (call : Call) (deadline : Nat) : IO (Option Nat) := do
  let untilMs := min deadline (← endpoint.deadline)
  unless call.request.claimant == claimant && (← IO.monoMsNow) < untilMs do return none
  probe endpoint method "invalid worker footprint reply" untilMs (encodeRequest · scope call)

end Hydra.Agent.Grpc.Footprint
