import HydraFoundation.Hex
import HydraQueue.BuildIngress.SQLite
import HydraTransport.Grpc
import Grpc.Health
import Proto

/-! Loopback h2c endpoint for one trusted scope. Remote access requires
an authenticating proxy that authorizes both operations in this scope. -/

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Proto.Wire

private def maxRequestBytes := 64 * 1024

-- The wire library normalizes varints. Compare the original bytes as well
-- so an overflowing length, tag or key cannot alias an admissible request.
private def fields (bytes : ByteArray) (count : Nat) (wire := WireType.lengthDelimited) :
    Except String (Array Field) := do
  let decoded ← decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := #[]
  let mut encoded := ByteArray.empty
  for f in decoded do
    unless 0 < f.number && f.number ≤ count && f.wireType == wire && !seen.contains f.number do
      throw "unexpected or repeated field"
    seen := seen.push f.number
    encoded := if wire == .varint then encodeKey encoded f.number wire ++ f.payload
      else encodeBytes encoded f.number f.payload
  unless encoded == bytes do throw "noncanonical field"
  return decoded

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

private def number (bytes : ByteArray) (n : Nat) (value : UInt64) : ByteArray :=
  encodeVarint (encodeKey bytes n .varint) value

private def keyBytes (key : Key) : ByteArray :=
  number (number ByteArray.empty 1 key.request) 2 key.generation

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

private def receipt (echo : ByteArray) : Result → ByteArray
  | .registered key => encodeBytes echo 2 (keyBytes key)
  | .conflict => encodeBytes echo 3 ByteArray.empty
  | .exhausted => encodeBytes echo 4 ByteArray.empty
  | .rejected => encodeBytes echo 5 ByteArray.empty

private def observation (echo : ByteArray) : Observation → IO ByteArray
  | .absent => pure (encodeBytes echo 2 ByteArray.empty)
  | .keyMismatch => pure (encodeBytes echo 6 ByteArray.empty)
  | .registered key build decision grant => do
    let bs := encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 (← buildBytes build)
    let bs := encodeUInt32 bs 3 (decisionTag decision)
    let some g := grant | return encodeBytes echo 5 bs
    let assignment := encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment)
    return encodeBytes echo 5 (encodeBytes bs 4 (encodeBool assignment 3 g.chargeHeld))

private def handle (scope : Scope) (service : Service)
    (decode : Array Field → Except String α)
    (run : Service → Identity → α → ByteArray → IO ByteArray) : Grpc.UnaryHandler := fun bytes => do
  if bytes.size > maxRequestBytes then
    return (ByteArray.empty, .resourceExhausted "build ingress request too large")
  let decoded := do
    let fs ← fields bytes 2
    return (← decodeIdentity (← required fs 1), ← decode fs)
  let .ok (id, command) := decoded
    | return (ByteArray.empty, .invalidArgument "invalid build ingress request")
  unless id.toScope == scope do
    return (ByteArray.empty, { code := .failedPrecondition, message := "different build ingress scope" })
  match ← (run service id command (encodeBytes ByteArray.empty 1 bytes)).toBaseIO with
  | .ok reply => return (reply, .ok)
  | .error _ => return (ByteArray.empty, .unavailable "build ingress operation unconfirmed")

private def listen (file : String) (port : UInt16) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let (scope, service) ← SQLite.openService json
  let name := "hydra.adhoc.v1.BuildIngress"
  let server := Grpc.Health.register Grpc.Server.empty
  let server := Hydra.Transport.Grpc.registerUnary server name "Submit" <|
    handle scope service (fun fs => required fs 2 >>= decodeBuild)
      fun s id build echo => receipt echo <$> s.submit id build
  let server := Hydra.Transport.Grpc.registerUnary server name "Observe" <|
    handle scope service (fun fs => (fieldBytes? fs 2).mapM decodeKey)
      fun s id key echo => s.observe id key >>= observation echo
  Hydra.Transport.Grpc.listenH2c { host := "127.0.0.1", port } <|
    Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
      if ended then
        let frame := Bytes.Slice.ofByteArray data
        unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
            frame.get! 0 == 0 do
          let status := Grpc.Status.invalidArgument "expected one uncompressed unary request"
          return { headers := Grpc.Metadata.trailersOnly status }
      (server.handlerFor : H2.StreamHandler) stream headers data ended sent

private def usage := "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT"

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [file, bind] => do
    let ["127.0.0.1", port] := bind.splitOn ":" | throw (IO.userError usage)
    let some n := port.toNat? | throw (IO.userError usage)
    unless 0 < n && n < UInt16.size do throw (IO.userError usage)
    listen file n.toUInt16
  | _ => throw (IO.userError usage)
