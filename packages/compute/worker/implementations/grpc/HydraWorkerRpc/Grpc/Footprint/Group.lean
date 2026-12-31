module

public import HydraWorkerRpc.Grpc.Footprint
import all HydraWorkerRpc.Grpc.Footprint

/-! One read-only comparison at one worker. Each member carries the same
fresh invocation. The scalar reply covers the entire ordered request. -/

public section

namespace Hydra.Agent.Grpc.Footprint.Group

open LaunchDescriptor.NamedCapacity (Selection)
open hydra_footprint_v1 (FootprintRequest GroupRequest)

private def method := "ObserveGroup"

-- The pinned generator represents a nested message as bytes. As in report
-- pages, use the library's repeated-field codec inside that message.
private def envelope {α : Type} (members : Array α) (encode : α → ByteArray) : ByteArray :=
  GroupRequest.encode ⟨members.foldl (init := ByteArray.empty) fun acc member =>
    Proto.Wire.encodeBytes acc 1 (encode member)⟩

def encodeRequest (token : ByteArray) (scope : String) (calls : Array Call) : ByteArray :=
  envelope calls (Footprint.encodeRequest token scope)

/-- Members are individually canonical. Check the shared nonce and outer
framing last: a malformed or duplicate member takes precedence. -/
def decodeRequest (claimant : UInt64) (scope : String) (bytes : ByteArray) :
    Except String (Array Selection) := do
  unless bytes.size ≤ maxRequest do throw "oversized footprint group"
  let request ← GroupRequest.decode bytes
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray request.batch)
  let members := Proto.Wire.fieldBytesMany fields 1
  unless 2 ≤ members.size && members.size ≤ 256 do throw "invalid footprint group size"
  let mut seen : Std.HashSet Completion.Key := .emptyWithCapacity members.size
  let mut jobs := Array.emptyWithCapacity members.size
  let mut token := ByteArray.empty
  let mut same := true
  for member in members do
    -- The group byte bound covers every member. A first wire error takes
    -- precedence over a bad listener scope, unlike a standalone request.
    let wire ← FootprintRequest.decode member
    if jobs.isEmpty && !validScope scope then throw "invalid footprint request or scope"
    let (nonce, key, job) ← decodeMember claimant scope member wire
    let (duplicate, next) := seen.containsThenInsert key
    if duplicate then throw "duplicate footprint group request"
    seen := next
    if jobs.isEmpty then token := nonce else same := same && nonce == token
    jobs := jobs.push job
  unless same && envelope members id == bytes do throw "noncanonical footprint group"
  return jobs

def handle (claimant : UInt64) (scope : String) :
    (Array Selection → IO (Option Nat)) → _root_.Grpc.UnaryHandler :=
  handler (decodeRequest claimant scope) "invalid footprint group" "group footprint"

def register (server : _root_.Grpc.Server) (claimant : UInt64) (scope : String)
    (observe : Array Selection → IO (Option Nat)) : _root_.Grpc.Server :=
  Transport.Grpc.registerUnary server service method (handle claimant scope observe)

private def validCalls (claimant : UInt64) (scope : String) (calls : Array Call) : Bool := Id.run do
  unless validScope scope && 2 ≤ calls.size && calls.size ≤ 256 do return false
  let mut seen : Std.HashSet Completion.Key := .emptyWithCapacity calls.size
  for call in calls do
    unless call.request.claimant == claimant && call.request.descriptor.utf8ByteSize ≤ 16384 &&
        (LaunchDescriptor.NamedCapacity.interpret call.request.descriptor).isOk do return false
    let (duplicate, next) := seen.containsThenInsert call.key
    if duplicate then return false
    seen := next
  return true

def client (endpoint : Transport.Grpc.Endpoint) (claimant : UInt64)
    (scope : String) (calls : Array Call) (deadline : Nat) : IO (Option Nat) := do
  let untilMs := min deadline (← endpoint.deadline)
  unless (← IO.monoMsNow) < untilMs && validCalls claimant scope calls do return none
  probe endpoint method "invalid group footprint reply" untilMs (encodeRequest · scope calls)

end Hydra.Agent.Grpc.Footprint.Group
