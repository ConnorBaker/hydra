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
  entries.foldl (init := ByteArray.empty) fun acc entry =>
    Proto.Wire.encodeBytes acc 1 (encode entry)

/-- Decode repeated length-delimited field 1 entries from raw protobuf bytes. -/
def decodeRepeatedBytes (bytes : ByteArray) : Except String (Array ByteArray) := do
  return Proto.Wire.fieldBytesMany (← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)) 1

/-- Encode a dispatch shared by worker control, authority, and activity protocols. -/
def encodeHandle (handle : DispatchHandle) : ByteArray :=
  HeldDispatch.encode ⟨toString handle.key.request, toString handle.key.generation,
    toString handle.dispatch.operation, toString handle.dispatch.claimant,
    toString handle.dispatch.assignment, handle.dispatch.descriptor⟩

/-- Check the exact typed dispatch fields and bounded descriptor. -/
def decodeHandle (bytes : ByteArray) : Except String DispatchHandle := do
  Strict.checkPrefixRequired bytes 6 (Array.replicate 6 .text) (some maxDispatchBytes) "worker control"
  let wire ← HeldDispatch.decode bytes
  unless validDescriptor wire.profile do
    throw "invalid worker dispatch descriptor size"
  return ⟨⟨← Strict.canonicalUInt64 wire.request "worker identifier",
      ← Strict.canonicalUInt64 wire.generation "worker identifier"⟩,
    ⟨← Strict.canonicalUInt64 wire.operation "worker identifier",
      ← Strict.canonicalUInt64 wire.claimant "worker identifier",
      ← Strict.canonicalNat wire.assignment "worker identifier", wire.profile⟩⟩

/-- Canonical codec for `DispatchHandle` over `HeldDispatch`. -/
def handleCodec : CanonicalCodec DispatchHandle where
  encode := encodeHandle
  decode := decodeHandle
  label := "worker dispatch"

/-- Serve a unary gRPC server over H2C, rejecting compressed or non-singleton
request frames before invoking the server dispatcher. -/
def serveUncompressedUnary (host : String) (port : UInt16) (maxRequestBytes : Nat)
    (errorMessage : String) (server : _root_.Grpc.Server) : IO Unit :=
  let handler : H2.StreamHandler := server.handlerFor
  Hydra.Transport.Grpc.listenH2c { host, port } <|
    Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
      if ended then
        let frame := Bytes.Slice.ofByteArray data
        unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
            frame.get! 0 == 0 do
          let status := _root_.Grpc.Status.invalidArgument errorMessage
          return { headers := _root_.Grpc.Metadata.trailersOnly status }
      handler stream headers data ended sent

end Hydra.Agent.Grpc
