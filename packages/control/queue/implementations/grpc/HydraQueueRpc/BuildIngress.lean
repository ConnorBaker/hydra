module

public import Grpc.Health
public import HydraFoundation.Hex
public import HydraQueueRpc.BuildIngress.Correlation
public import HydraQueueRpc.BuildIngress.Wire
public import HydraTransport.Grpc
public import HydraTransport.Proto.Canonical

/-! Loopback h2c endpoint for one trusted scope. Remote access requires
an authenticating proxy that authorizes both operations in this scope. -/

public section

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Hydra.Transport.Proto (CanonicalCodec fieldBytes)
open Hydra.Transport.Proto.Strict (decodeCanonical)
open Proto.Wire

namespace Hydra.Controller.BuildIngress.Native

-- The wire library normalizes varints. Compare the original bytes as well
-- so an overflowing length, tag or key cannot alias an admissible request.
private def fields (bytes : ByteArray) (count : Nat) (wire := WireType.lengthDelimited) :
    Except String (Array Field) :=
  decodeCanonical
    (fun raw => do
      let decoded ← decodeFields (Bytes.Slice.ofByteArray raw)
      let mut seen := #[]
      for f in decoded do
        unless 0 < f.number && f.number ≤ count && f.wireType == wire && !seen.contains f.number do
          throw "unexpected or repeated field"
        seen := seen.push f.number
      return decoded)
    (fun decoded => decoded.foldl (init := ByteArray.empty) fun acc f =>
      if wire == .varint then encodeKey acc f.number wire ++ f.payload
      else encodeBytes acc f.number f.payload)
    bytes "noncanonical field"

private def required (fs : Array Field) (n : Nat) : Except String ByteArray :=
  (fieldBytes? fs n).elim (.error "missing required field") .ok

private def string (bytes : ByteArray) : Except String String := do
  let some s := String.fromUTF8? bytes | throw "invalid UTF-8"
  unless !s.trimAscii.isEmpty && !s.contains '\x00' do throw "invalid text"
  return s

private def text (fs : Array Field) (n : Nat) : Except String String :=
  required fs n >>= string

private def decodeIdentity (bytes : ByteArray) : Except String Identity := do
  let fs ← fields bytes 4
  return ⟨⟨← text fs 1, ← text fs 2, ← text fs 3⟩, ← text fs 4⟩

private def decodeBuild (bytes : ByteArray) : Except String Build := do
  let fs ← fields bytes 8
  let digest ← required fs 2
  unless digest.size == 32 do throw "expected SHA-256"
  return ⟨← text fs 1, Hydra.Hex.encode digest, ← text fs 3, ← text fs 4, ← text fs 5,
    ← (fieldBytes? fs 6).mapM string, ← text fs 7, ← (fieldBytes? fs 8).mapM string⟩

private def decodeKey (bytes : ByteArray) : Except String Key := do
  let fs ← fields bytes 2 .varint
  let read : Nat → Except String UInt64 := fun n => do
    let some f := fs.find? (·.number == n) | return (0 : UInt64)
    return (← decodeVarint (Bytes.Slice.ofByteArray f.payload) 0).1
  return ⟨← read 1, ← read 2⟩

private def buildBytes (b : Build) : IO ByteArray := do
  let some digest := Hydra.Hex.decode b.inputManifestSha256 | throw (IO.userError "invalid digest")
  let bs := encodeBytes (encodeString ByteArray.empty 1 b.source) 2 digest
  let bs := encodeString (encodeString (encodeString bs 3 b.storeDir) 4 b.derivationPath) 5 b.outputName
  let bs := b.expectedPath.elim bs (encodeString bs 6)
  return encodeString bs 7 b.policy

private def decisionTag : Hydra.Completion.Observation → UInt32
  | .unknown => 0
  | .pending => 1
  | .terminal .succeeded => 2
  | .terminal .failed => 3
  | .terminal .cancelled => 4

def observation (echo : ByteArray) : Observation → IO ByteArray
  | .absent => pure (encodeBytes echo 2 ByteArray.empty)
  | .keyMismatch => pure (encodeBytes echo 6 ByteArray.empty)
  | .registered key build decision grant => do
    let bs := encodeBytes (fieldBytes 1 (keyBytes key)) 2 (← buildBytes build)
    let bs := encodeUInt32 bs 3 (decisionTag decision)
    let some g := grant | return encodeBytes echo 5 bs
    let assignment := encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment)
    return encodeBytes echo 5 (encodeBytes bs 4 (encodeBool assignment 3 g.chargeHeld))

def decodeRequest (decode : Array Field → Except String α) (bytes : ByteArray) :
    Except String (Identity × α) := do
  let fs ← fields bytes 2
  return (← decodeIdentity (← required fs 1), ← decode fs)

def handle (scope : Scope) (decode : Array Field → Except String α)
    (operation : Identity → α → IO β) (encode : ByteArray → β → IO ByteArray) :
    Grpc.UnaryHandler := fun bytes => do
  if bytes.size > maxRequestBytes then
    return (ByteArray.empty, .resourceExhausted "build ingress request too large")
  let .ok (id, command) := decodeRequest decode bytes
    | return (ByteArray.empty, .invalidArgument "invalid build ingress request")
  unless id.toScope == scope do
    return (ByteArray.empty, { code := .failedPrecondition, message := "different build ingress scope" })
  match ← (operation id command >>= encode (echo bytes)).toBaseIO with
  | .ok reply => return (reply, .ok)
  | .error _ => return (ByteArray.empty, .unavailable "build ingress operation unconfirmed")

def submission (fs : Array Field) := required fs 2 >>= decodeBuild
def query (fs : Array Field) := (fieldBytes? fs 2).mapM decodeKey
def encodeReceipt (bytes : ByteArray) (result : Result) : IO ByteArray :=
  pure (receipt bytes result)

/-- Unary route entries for `BuildIngress` (`Submit` and `Observe`). -/
def methodEntries (scope : Scope) (service : Service) :
    List (String × String × Grpc.UnaryHandler) :=
  [("hydra.adhoc.v1.BuildIngress", "Submit", handle scope submission service.submit encodeReceipt),
   ("hydra.adhoc.v1.BuildIngress", "Observe", handle scope query service.observe observation)]

def register (scope : Scope) (service : Service) : Grpc.Server :=
  (methodEntries scope service).foldl
    (fun server (svc, method, h) => Hydra.Transport.Grpc.registerUnary server svc method h)
    (Grpc.Health.register Grpc.Server.empty)

/-- The loopback callback requires a bounded, uncompressed unary request. -/
def streamHandler (scope : Scope) (service : Service) : H2.StreamHandler :=
  let server := register scope service
  Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
          frame.get! 0 == 0 do
        let status := Grpc.Status.invalidArgument "expected one uncompressed unary request"
        return { headers := Grpc.Metadata.trailersOnly status }
    (server.handlerFor : H2.StreamHandler) stream headers data ended sent

/-- Serve the configured scope over trusted loopback h2c. -/
def listen (scope : Scope) (service : Service) (port : UInt16) : IO Unit := do
  Hydra.Transport.Grpc.listenH2c { host := "127.0.0.1", port } (Correlation.serve (streamHandler scope service))

end Hydra.Controller.BuildIngress.Native
