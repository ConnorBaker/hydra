import Hydra.Agent.Grpc.Footprint

/-! One read-only comparison at one worker. Each member carries the same
fresh invocation. The scalar reply covers the entire ordered request. -/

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

def handle (claimant : UInt64) (scope : String)
    (observe : Array String → IO (Option Nat)) : _root_.Grpc.UnaryHandler := fun bytes => do
  match decodeRequest claimant scope bytes with
  | .error _ => pure (ByteArray.empty, .invalidArgument "invalid footprint group")
  | .ok calls =>
    match ← (observe (calls.map (·.request.descriptor))).toBaseIO with
    | .ok (some missing) =>
      if (toString missing).utf8ByteSize ≤ 64 then pure (encodeReply bytes missing, .ok)
      else pure (ByteArray.empty, .unavailable "group footprint exceeds reply limit")
    | _ => pure (ByteArray.empty, .unavailable "group footprint unavailable")

/-- The trusted observer must resolve the entire group to one provisioned
profile before reading its source and destination metadata. -/
def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : Array String → IO (Option Nat)) : _root_.Grpc.Server :=
  -- The library's unary dispatch selects the first message. Inspect the
  -- full list here so an extra message cannot silently evade validation.
  server.registerClientStream service method fun messages =>
    match messages with
    | #[bytes] => handle claimant scope observe bytes
    | _ => pure (ByteArray.empty, .invalidArgument "expected one footprint group")

def fetch (endpoint : Hydra.Transport.Grpc.Endpoint) (untilMs : Nat)
    (request : ByteArray) : IO ByteArray :=
  fetchMethod method endpoint untilMs request

/-- Reuse the scalar response budget and the original comparison deadline.
A missing method or a failed observation yields no group estimate. -/
def client (endpoint : Hydra.Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (calls : Array Call) (deadline : Nat) : IO (Option Nat) := do
  try
    let untilMs := min deadline (← endpoint.deadline)
    let now ← IO.monoMsNow
    if 2 ≤ calls.size ∧ calls.size ≤ 256 ∧ now < untilMs ∧
        calls.all (fun c => c.request.claimant == claimant) then
      let request := encodeRequest (← IO.getRandomBytes 32) scope calls
      match decodeRequest claimant scope request with
      | .ok decoded =>
        if decoded = calls then
          let bytes ← fetch endpoint untilMs request
          let missing := decodeReply request bytes
          if (← IO.monoMsNow) < untilMs then pure missing else pure none
        else pure none
      | .error _ => pure none
    else pure none
  catch _ => pure none

end Hydra.Agent.Grpc.Footprint.Group
