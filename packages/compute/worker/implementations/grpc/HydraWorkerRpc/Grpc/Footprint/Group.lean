module

public import HydraWorkerRpc.Grpc.Footprint

/-! One read-only comparison at one worker. Each member carries the same
fresh invocation. The scalar reply covers the entire ordered request. -/

public section

namespace Hydra.Agent.Grpc.Footprint.Group

open hydra_footprint_v1 (FootprintRequest GroupRequest)

private def method := "ObserveGroup"

-- The pinned generator represents a nested message as bytes. As in report
-- pages, use the library's repeated-field codec inside that message.
def encodeRequest (token : ByteArray) (scope : String) (calls : Array Call) : ByteArray :=
  GroupRequest.encode ⟨calls.foldl (init := ByteArray.empty) fun acc call =>
    Proto.Wire.encodeBytes acc 1 (Footprint.encodeRequest token scope call)⟩

/-- Validate each named call against this listener. The final comparison
also rejects mixed invocations, unknown fields and noncanonical envelopes.
Distinct request generations can designate the same derivation. -/
def decodeRequest (claimant : UInt64) (scope : String) (bytes : ByteArray) :
    Except String (Array Call) := do
  unless bytes.size ≤ maxRequest do throw "oversized footprint group"
  let request ← GroupRequest.decode bytes
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request.batch)
  let members := Proto.Wire.fieldBytesMany fields 1
  unless 2 ≤ members.size && members.size ≤ 256 do throw "invalid footprint group size"
  let some first := members[0]? | throw "empty footprint group"
  let token := (← FootprintRequest.decode first).invocation
  let mut seen : Std.HashSet (UInt64 × UInt64) := {}
  let mut calls := #[]
  for member in members do
    let call ← Footprint.decodeRequest claimant scope member
    let key := (call.key.request, call.key.generation)
    if seen.contains key then throw "duplicate footprint group request"
    seen := seen.insert key
    calls := calls.push call
  unless encodeRequest token scope calls == bytes do throw "noncanonical footprint group"
  return calls

private def handlerSpec (claimant : UInt64) (scope : String)
    (observe : Array String → IO (Option Nat)) :
    Hydra.Transport.Grpc.UnaryHandlerSpec (ByteArray × Array Call) (ByteArray × Nat) where
  decode bytes :=
    ((decodeRequest claimant scope bytes).mapError fun _ => "invalid footprint group").map (bytes, ·)
  action | (bytes, calls) => do
    let .ok (some missing) ← (observe (calls.map (·.request.descriptor))).toBaseIO
      | return .error (.unavailable "group footprint unavailable")
    unless (toString missing).utf8ByteSize ≤ 64 do
      return .error (.unavailable "group footprint exceeds reply limit")
    return .ok (bytes, missing)
  encode | (bytes, missing) => encodeReply bytes missing

def handle (claimant : UInt64) (scope : String)
    (observe : Array String → IO (Option Nat)) : _root_.Grpc.UnaryHandler :=
  (handlerSpec claimant scope observe).handler

/-- The trusted observer must resolve the entire group to one provisioned
profile before reading its source and destination metadata. -/
def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : Array String → IO (Option Nat)) : _root_.Grpc.Server :=
  (handlerSpec claimant scope observe).register server service method

def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  fetchMethod method endpoint untilMs request

private def validCall (claimant : UInt64) (call : Call) : Bool :=
  call.request.claimant == claimant &&
    call.request.descriptor.utf8ByteSize ≤ 16384 &&
    (LaunchDescriptor.NamedCapacity.interpret call.request.descriptor).isOk

private def validCalls (claimant : UInt64) (scope : String) (calls : Array Call) : Bool :=
  Footprint.validScope scope && 2 ≤ calls.size && calls.size ≤ 256 &&
    Id.run do
      let mut seen : Std.HashSet (UInt64 × UInt64) := {}
      for call in calls do
        if !validCall claimant call then return false
        let key := (call.key.request, call.key.generation)
        if seen.contains key then return false
        seen := seen.insert key
      return true

/-- Reuse the scalar response budget and the original comparison deadline.
A missing method or a failed observation yields no group estimate. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (calls : Array Call) (deadline : Nat) : IO (Option Nat) := do
  let untilMs := min deadline (← endpoint.deadline)
  unless (← IO.monoMsNow) < untilMs && validCalls claimant scope calls do return none
  let some missing ← Hydra.Transport.Grpc.ChallengeEchoSpec.tryCall
    { endpoint := ⟨service, method, "worker footprint", maxReply, maxReceived⟩
      maxRequestBytes := maxRequest
      encodeRequest := fun token => encodeRequest token scope calls
      decodeReply := fun request bytes =>
        (decodeReply request bytes).elim (.error "invalid group footprint reply") .ok }
    endpoint (some untilMs)
    | return none
  return if (← IO.monoMsNow) < untilMs then some missing else none

end Hydra.Agent.Grpc.Footprint.Group
