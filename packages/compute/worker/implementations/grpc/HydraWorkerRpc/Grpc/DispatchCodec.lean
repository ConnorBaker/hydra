module

public import HydraTransport.Grpc
public import HydraTransport.Proto.Canonical
public import HydraWorker.Control
public import HydraWorkerRpc.Grpc.Wire

/-! Shared canonical protobuf codec for `HeldDispatch` and bounded text fields,
plus the uncompressed unary H2C server wrapper shared across authority listeners. -/

public section

namespace Hydra.Agent.Grpc

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Transport.Proto
open hydra_worker_v1 (HeldDispatch)

/-- Maximum UTF-8 byte size for a launch descriptor or profile key. -/
def maxDescriptorBytes : Nat := 16384

/-- Maximum wire byte size for a serialized `HeldDispatch` or control envelope. -/
def maxDispatchBytes : Nat := 32768

/-- Maximum UTF-8 byte size for managed execution identity or evidence text. -/
def maxIdentityBytes : Nat := 4096

/-- Validate a non-empty trimmed launch descriptor within `maxDescriptorBytes`. -/
def validDescriptor (value : String) : Bool :=
  !value.trimAscii.isEmpty && value.utf8ByteSize ≤ maxDescriptorBytes

/-- Validate a non-empty UTF-8 string field within `maxBytes`. -/
def nonEmptyBounded (maxBytes : Nat) (label value : String) : Except String String := do
  unless !value.isEmpty && value.utf8ByteSize ≤ maxBytes do
    throw s!"invalid {label}"
  return value

/-- Encode an array of items as repeated length-delimited field 1 entries. -/
def encodeRepeatedBytes {α : Type _} (entries : Array α) (encode : α → ByteArray) : ByteArray :=
  Strict.encodeRepeatedBytes ByteArray.empty 1 (entries.map encode)

/-- Decode repeated length-delimited field 1 entries from raw protobuf bytes. -/
def decodeRepeatedBytes (bytes : ByteArray) : Except String (Array ByteArray) := do
  Strict.decodeRepeatedBytes (← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)) 1

/-- Encode a dispatch shared by worker control, authority, and activity protocols. -/
def encodeHandle (handle : DispatchHandle) : ByteArray :=
  HeldDispatch.encode ⟨toString handle.key.request, toString handle.key.generation,
    toString handle.dispatch.operation, toString handle.dispatch.claimant,
    toString handle.dispatch.assignment, handle.dispatch.descriptor⟩

/-- Require the control prefix, allowing optional evidence and scope after it. -/
@[inline] def decodeControl {s : ProtoSchema.ProtoSchema} (iso : ProtoSchema.MessageIso s α)
    (bytes : ByteArray) (required : Nat) (limit := maxDispatchBytes)
    (dense : s.map (·.num) = List.range' 1 s.length := by decide) : Except String α :=
  iso.decodeDense bytes "worker control" (· ≤ required) (some limit) (dense := dense)

/-- Check the exact typed dispatch fields and bounded descriptor. -/
def decodeHandle (bytes : ByteArray) : Except String DispatchHandle := do
  let wire ← decodeControl HeldDispatch.iso bytes 6
  unless validDescriptor wire.profile do
    throw "invalid worker dispatch descriptor size"
  return ⟨⟨← Strict.canonicalUInt64 wire.request "worker identifier",
      ← Strict.canonicalUInt64 wire.generation "worker identifier"⟩,
    ⟨← Strict.canonicalUInt64 wire.operation "worker identifier",
      ← Strict.canonicalUInt64 wire.claimant "worker identifier",
      ← Strict.canonicalNat wire.assignment "worker identifier", wire.profile⟩⟩

/-- Pure domain and wire-size check guaranteeing `decodeHandle (encodeHandle h) = .ok h`. -/
def validHandle (handle : DispatchHandle) : Bool :=
  !handle.dispatch.descriptor.isEmpty && validDescriptor handle.dispatch.descriptor &&
    (encodeHandle handle).size ≤ maxDispatchBytes

/-- Serve a unary gRPC server over H2C, rejecting compressed or non-singleton
request frames before invoking the server dispatcher. -/
def serveUncompressedUnary (host : String) (port : UInt16) (maxRequestBytes : Nat)
    (errorMessage : String) (server : _root_.Grpc.Server) : IO Unit :=
  Hydra.Transport.Grpc.listenH2c { host, port } <|
    Hydra.Transport.Grpc.serveSingleFrame maxRequestBytes errorMessage server.handlerFor

end Hydra.Agent.Grpc
