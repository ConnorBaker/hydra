import Batteries.Tactic.OpenPrivate
import HydraFoundation.EST
import HydraFoundation.Hex
import HydraQueue.BuildIngress.SQLite
import HydraSessions.AuthorityCall.Reply
import HydraTransport.Grpc
import HydraTransport.Grpc.Reply
import HydraTransport.Grpc.Varint
import Grpc.Health
import Proto

/-! Loopback h2c endpoint for one trusted scope. Remote access requires
an authenticating proxy that authorizes both operations in this scope. -/

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Proto.Wire

namespace Hydra.Controller.BuildIngress.Native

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

private def decodeRequest (decode : Array Field → Except String α) (bytes : ByteArray) :
    Except String (Identity × α) := do
  let fs ← fields bytes 2
  return (← decodeIdentity (← required fs 1), ← decode fs)

private def echo (input : ByteArray) := encodeBytes ByteArray.empty 1 input

open Hydra.Transport.Grpc

/-- Read the two explicit uint64 fields emitted by keyBytes. The caller
checks the entire payload again, including the length and the exact echo. -/
private def parseReceipt : List UInt8 → Option Result
  | [26, 0] => some .conflict
  | [34, 0] => some .exhausted
  | [42, 0] => some .rejected
  | 18 :: _ :: 8 :: rest => do
    let some (request, 16 :: tail) := Varint.read rest | none
    let some (generation, []) := Varint.read tail | none
    return .registered ⟨request, generation⟩
  | _ => none

/-- Check a native Submit reply against the exact retained input. Two
uint64 fields occupy at most 22 bytes plus the wrapper tag and length. -/
def decodeReceipt (input payload : ByteArray) : Option Result := do
  guard (input.size ≤ maxRequestBytes)
  let prefixBytes := echo input
  guard (payload.size ≤ prefixBytes.size + 24)
  let result ← parseReceipt (payload.extract prefixBytes.size payload.size).data.toList
  guard (payload = receipt prefixBytes result)
  return result

/-- Use after the transport has checked unary cardinality and trailers.
An unsuccessful status never supplies a receipt. -/
def acceptReceipt (input : ByteArray) (reply : Grpc.CallResult) : Option Result :=
  if reply.status.code == .ok then decodeReceipt input reply.message else none

private theorem digit (n : Nat) (h : n < 128) : Varint.digits n.toUInt64 = [n.toUInt8] := by
  have low : n.toUInt64 < 128 := UInt64.lt_iff_toNat_lt.mpr (by
    change n % 2^64 < 128
    omega)
  unfold Varint.digits
  rw [encodeVarint, dite_eq_left low]
  simp

private theorem key_digits (key : Key) :
    (keyBytes key).data.toList =
      8 :: Varint.digits key.request ++ (16 :: Varint.digits key.generation) := by
  simp only [keyBytes, number, encodeKey, Varint.encoded]
  rw [digit _ (by decide : ((1 : Nat) <<< 3) + WireType.varint.toNat < 128),
    digit _ (by decide : ((2 : Nat) <<< 3) + WireType.varint.toNat < 128)]
  simp [WireType.toNat]

private theorem key_size (key : Key) : (keyBytes key).size ≤ 22 := by
  have eq := congrArg List.length (key_digits key)
  simp at eq
  have := Varint.length_digits key.request
  have := Varint.length_digits key.generation
  omega

private theorem suffix (acc : ByteArray) (tag : Nat) (small : tag < 16)
    (bytes : ByteArray) (fits : bytes.size ≤ 22) :
    (encodeBytes acc tag bytes).data.toList =
      acc.data.toList ++ (((tag <<< 3) + 2).toUInt8 :: bytes.size.toUInt8 :: bytes.data.toList) := by
  have low : (tag <<< 3) + 2 < 128 := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [encodeBytes, encodeKey, Bytes.Pool.pushBytes, ByteArray.data_append,
    Array.toList_append, Varint.encoded, show WireType.lengthDelimited.toNat = 2 from rfl,
    digit _ low, digit _ (by omega : bytes.size < 128)]
  simp

private theorem parsed (acc : ByteArray) (result : Result) :
    (receipt acc result).size ≤ acc.size + 24 ∧
      parseReceipt ((receipt acc result).data.toList.drop acc.size) = some result := by
  have cancel (xs : List UInt8) : (acc.data.toList ++ xs).drop acc.size = xs := by simp
  have bounded (tag : Nat) (small : tag < 16) (bytes : ByteArray) (fits : bytes.size ≤ 22) :
      (encodeBytes acc tag bytes).size ≤ acc.size + 24 := by
    have eq := congrArg List.length (suffix acc tag small bytes fits)
    simp at eq
    omega
  cases result with
  | registered key =>
    refine ⟨bounded 2 (by decide) _ (key_size key), ?_⟩
    rw [receipt, suffix _ 2 (by decide) _ (key_size key)]
    rw [cancel, key_digits]
    change parseReceipt (18 :: _ :: 8 :: (Varint.digits key.request ++
      (16 :: Varint.digits key.generation))) = _
    have last := Varint.read_digits key.generation []
    rw [List.append_nil] at last
    simp [parseReceipt, Varint.read_digits, last]
  | conflict | exhausted | rejected =>
    unfold receipt
    refine ⟨bounded _ (by decide) _ (by decide), ?_⟩
    rw [suffix _ _ (by decide) _ (by decide)]
    rw [cancel]
    rfl

/-- All four native outcomes, with no bound on either key field beyond UInt64. -/
theorem decodeReceipt_iff {input payload : ByteArray} {result : Result} :
    decodeReceipt input payload = some result ↔
      input.size ≤ maxRequestBytes ∧ payload = receipt (echo input) result := by
  constructor
  · intro accepted
    simp [decodeReceipt, guard, Option.bind_eq_some_iff] at accepted
    exact ⟨accepted.1, accepted.2.2.2⟩
  · rintro ⟨fits, rfl⟩
    obtain ⟨bound, read⟩ := parsed (echo input) result
    simp [decodeReceipt, fits, bound, read, guard, List.extract, List.take_of_length_le]

private def handle (scope : Scope) (decode : Array Field → Except String α)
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

private def submission (fs : Array Field) := required fs 2 >>= decodeBuild
private def query (fs : Array Field) := (fieldBytes? fs 2).mapM decodeKey
private def encodeReceipt (bytes : ByteArray) (result : Result) : IO ByteArray :=
  pure (receipt bytes result)

private def register (scope : Scope) (service : Service) : Grpc.Server :=
  let name := "hydra.adhoc.v1.BuildIngress"
  let server := Grpc.Health.register Grpc.Server.empty
  let server := Hydra.Transport.Grpc.registerUnary server name "Submit"
    (handle scope submission service.submit encodeReceipt)
  Hydra.Transport.Grpc.registerUnary server name "Observe"
    (handle scope query service.observe observation)

private def listen (file : String) (port : UInt16) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let (scope, service) ← SQLite.openService json
  let server := register scope service
  Hydra.Transport.Grpc.listenH2c { host := "127.0.0.1", port } <|
    Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
      if ended then
        let frame := Bytes.Slice.ofByteArray data
        unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) &&
            frame.get! 0 == 0 do
          let status := Grpc.Status.invalidArgument "expected one uncompressed unary request"
          return { headers := Grpc.Metadata.trailersOnly status }
      (server.handlerFor : H2.StreamHandler) stream headers data ended sent

open Hydra.Transport.Grpc (oneRequest oneRequest_ok)
open private findHandler in Grpc.Server.handlerFor
local notation "World" => ST.Internal.Void IO.RealWorld

/-- One invocation selected by the pinned server lookup, after framing.
Pairing this invocation with a caller remains a transport assumption. -/
def Ran (scope : Scope) (service : Service) (path : String) (messages : Array ByteArray)
    (payload : ByteArray) (status : Grpc.Status) (a b : World) : Prop :=
  ∃ handler, findHandler (register scope service) path = some (.clientStream handler) ∧
    handler messages a = .ok (payload, status) b

variable {scope : Scope} {service : Service} {messages : Array ByteArray}
  {payload : ByteArray} {status : Grpc.Status} {a b : World}
  {decode : Array Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

private theorem successful
    (ran : oneRequest (handle scope decode operation encode) messages a = .ok (payload, status) b)
    (good : status.code = .ok) :
    ∃ input id command result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest decode input = .ok (id, command) ∧
      Invoked scope operation id command result a mid ∧
      encode (echo input) result mid = .ok payload b := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok ran good
  unfold handle at ok
  split at ok
  · cases ok; cases good
  rename_i fits
  cases decoded : decodeRequest decode input with
  | error => rw [decoded] at ok; cases ok; cases good
  | ok pair =>
    obtain ⟨id, command⟩ := pair
    rw [decoded] at ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok; cases good
    rename_i same
    obtain ⟨out, _, raw, rest⟩ := Hydra.EST.bind_ok.mp ok
    let action := operation id command >>= encode (echo input)
    change EST.Out.ok (action.toBaseIO a).val (action.toBaseIO a).state = _ at raw
    cases seen : action a with
    | error => simp [EIO.toBaseIO, seen] at raw; cases raw.1; cases rest; cases good
    | ok =>
      simp [EIO.toBaseIO, seen] at raw
      cases raw.1
      cases raw.2
      cases rest
      obtain ⟨result, mid, invoked, encoded⟩ := Hydra.EST.bind_ok.mp seen
      exact ⟨input, id, command, result, mid, rfl, Nat.le_of_not_gt fits, decoded,
        ⟨eq_of_beq same, invoked⟩, encoded⟩

private theorem submit_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b ↔
      oneRequest (handle scope submission service.submit encodeReceipt) messages a =
        .ok (payload, status) b := by
  have found : findHandler (register scope service) "/hydra.adhoc.v1.BuildIngress/Submit" =
      some (.clientStream (oneRequest (handle scope submission service.submit encodeReceipt))) := rfl
  simp only [Ran, found, Option.some.injEq, Grpc.MethodHandler.clientStream.injEq, exists_eq_left']

private theorem observe_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b ↔
      oneRequest (handle scope query service.observe observation) messages a =
        .ok (payload, status) b := by
  have found : findHandler (register scope service) "/hydra.adhoc.v1.BuildIngress/Observe" =
      some (.clientStream (oneRequest (handle scope query service.observe observation))) := rfl
  simp only [Ran, found, Option.some.injEq, Grpc.MethodHandler.clientStream.injEq, exists_eq_left']

/-- The echo is the original request including optional field presence,
even for a refusal. A receipt does not report execution or delivery. -/
theorem submit_ok
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input id build result, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b ∧ payload = receipt (echo input) result := by
  obtain ⟨input, id, build, result, _, single, fits, parsed, called, encoded⟩ :=
    successful (submit_route.mp ran) good
  cases encoded
  exact ⟨input, id, build, result, single, fits, parsed, called, rfl⟩

/-- The application read and encoding are separate effects. This states
the exact encoder action. Lossless decoding requires a supported local build. -/
theorem observe_ok
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input id expected result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected result a mid ∧
      observation (echo input) result mid = .ok payload b :=
  successful (observe_route.mp ran) good

private theorem unavailable {input : ByteArray} {id : Identity} {command : α} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest decode input = .ok (id, command)) (same : id.toScope = scope)
    (failed : (operation id command >>= encode (echo input)) a = .error e b) :
    oneRequest (handle scope decode operation encode) #[input] a =
      .ok (ByteArray.empty, .unavailable "build ingress operation unconfirmed") b := by
  rw [Hydra.Transport.Grpc.oneRequest_singleton]
  unfold handle
  simp only [ite_eq_right (Nat.not_lt.mpr fits), parsed, same, beq_self_eq_true, ite_true]
  refine Hydra.EST.bind_ok.mpr ⟨.error e, b, ?_, rfl⟩
  change BaseIO.toEIO (ε := IO.Error) (operation id command >>= encode (echo input)).toBaseIO a = _
  unfold BaseIO.toEIO EIO.toBaseIO
  rw [failed]

/-- A failed authoritative read cannot return an absence marker. -/
theorem observe_failed {input : ByteArray} {id : Identity} {expected : Option Key} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest query input = .ok (id, expected)) (same : id.toScope = scope)
    (failed : service.observe id expected a = .error e b) :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input] ByteArray.empty
      (.unavailable "build ingress operation unconfirmed") a b :=
  observe_route.mpr (unavailable fits parsed same (Hydra.EST.bind_error.mpr (.inl failed)))

/-- An exception leaves registration unconfirmed, even after possible effects. -/
theorem submit_failed {input : ByteArray} {id : Identity} {build : Build} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest submission input = .ok (id, build)) (same : id.toScope = scope)
    (failed : service.submit id build a = .error e b) :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input] ByteArray.empty
      (.unavailable "build ingress operation unconfirmed") a b :=
  submit_route.mpr (unavailable fits parsed same (Hydra.EST.bind_error.mpr (.inl failed)))

/-- The retained input and response bytes name one scoped Submit result.
No claim is made here about persistence or who may use the scope. -/
def Returned (scope : Scope) (service : Service) (a b : World)
    (result : Result) (input payload : ByteArray) : Prop :=
  payload = receipt (echo input) result ∧
    ∃ id build, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b

/-- Pair the retained request with the first message of this invocation,
and its returned bytes and status with the checked native response. The
service forces a singleton input and the caller recovers the exact result.
The network must supply the pairing, even when two attempts send equal bytes. -/
theorem submit_received {input : ByteArray} {limit : Nat} {response : H2.Response}
    {reply : Grpc.CallResult} {s t : World}
    (received : unaryResult limit response s = .ok reply t)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (old : Hydra.Protocol.AuthorityCall.Value ByteArray ByteArray) :
    messages = #[input] ∧ ∃ result,
      acceptReceipt input reply = some result ∧
      Returned scope service a b result input reply.message ∧
      ∃ bytes, Decoded limit response bytes s t ∧
        Hydra.Protocol.AuthorityCall.Answered (Returned scope service a b result)
          input old [bytes] reply.message := by
  obtain ⟨bytes, id, build, result, rfl, fits, decoded, invoked, encoded⟩ := submit_ok ran good
  have same : bytes = input := Option.some.inj sent
  subst bytes
  have called : Returned scope service a b result input reply.message :=
    ⟨encoded, id, build, decoded, invoked⟩
  refine ⟨rfl, result, ?_, called, (unaryResult_answered _ _ _ received good).mpr called⟩
  rw [acceptReceipt, ite_eq_left ((status_ok_iff _).mpr good)]
  exact decodeReceipt_iff.mpr ⟨fits, encoded⟩

/-- If the caller accepts, its typed result is the one returned by the
paired invocation. Failure statuses cannot yield an application refusal. -/
theorem accepted_result {input : ByteArray} {reply : Grpc.CallResult} {result : Result}
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages
      reply.message reply.status a b)
    (accepted : acceptReceipt input reply = some result) :
    Returned scope service a b result input reply.message := by
  unfold acceptReceipt at accepted
  split at accepted
  · rename_i good
    obtain ⟨bytes, id, build, actual, rfl, fits, decoded, invoked, encoded⟩ :=
      submit_ok ran (status_ok_iff _ |>.mp good)
    have same : bytes = input := Option.some.inj sent
    subst bytes
    cases (decodeReceipt_iff.mpr ⟨fits, encoded⟩).symm.trans accepted
    exact ⟨encoded, id, build, decoded, invoked⟩
  · cases accepted

end Hydra.Controller.BuildIngress.Native

open Hydra.Controller.BuildIngress.Native

private def usage := "usage: hydra-build-ingress CONFIG 127.0.0.1:PORT"

def main : List String → IO Unit
  | ["--help"] | ["-h"] => IO.println usage
  | [file, bind] => do
    let ["127.0.0.1", port] := bind.splitOn ":" | throw (IO.userError usage)
    let some n := port.toNat? | throw (IO.userError usage)
    unless 0 < n && n < UInt16.size do throw (IO.userError usage)
    listen file n.toUInt16
  | _ => throw (IO.userError usage)
