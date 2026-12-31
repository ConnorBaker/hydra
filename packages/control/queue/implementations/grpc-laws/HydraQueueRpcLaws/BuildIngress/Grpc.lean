module

public import HydraCompletionApi.Completion
public import HydraFoundationProof.WP
import HydraFoundation.Hex
public import HydraQueue.BuildIngress
public import HydraQueueRpc.BuildIngress
public import HydraQueueRpc.BuildIngress.Receive
public import HydraQueueRpc.BuildIngress.Wire
public import HydraSessions.AuthorityCall.Reply
public import HydraTransport.Grpc
public import HydraTransport.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
import HydraTransportLaws.Proto.Strict
import HydraTransportLaws.Proto.ProtoSchema
import HydraTransportLaws.Proto.ProtoSchema.DecodeStrict
import HydraTransportLaws.Proto.ProtoSchema.MessageIso
import HydraTransportLaws.Proto.WireRoundtrip
import Proto
public import HydraQueueLaws.BuildIngress
import all Grpc.Server
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpc.BuildIngress.Wire
import all HydraTransport.Grpc
import all HydraTransport.Grpc.Routes
import all HydraTransportLaws.Grpc.Unary
import all HydraTransport.Proto.Strict
import all HydraTransport.Proto.Canonical
import all Proto.Wire

/-! Registered paths, application invocations and exact native reply projections. -/

open Hydra.Controller.BuildIngress
open Hydra.Completion (Key)
open Proto.Wire
open Hydra.WP Std.WP

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open Hydra.Transport.Grpc.Routes (Unique lookup registerUnaryList unique_registerUnary_list Ran.of_unique)
open Hydra.Transport.Proto
open Hydra.Transport.Proto.WireRoundtrip
open Hydra.Transport.Proto.ProtoSchema

private theorem small_key (pre : ByteArray) (n : Nat) (wire : WireType)
    (small : (n <<< 3) + wire.toNat < 128) :
    encodeKey pre n wire = pre.push ((n <<< 3) + wire.toNat).toUInt64.toUInt8 := by
  have low : ((n <<< 3) + wire.toNat).toUInt64 < 128 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; change _ < 128; omega
  rw [encodeKey, encodeVarint, dite_eq_left low]

private theorem blob_read (pre post : ByteArray) (n : Nat) (b : ByteArray)
    (small : n < 16) (fits : b.size < 2^64) :
    blob (encodeBytes pre n b ++ post) pre.size =
      some (((n <<< 3) + 2).toUInt64.toUInt8, b, (encodeBytes pre n b).size) := by
  let tag := ((n <<< 3) + 2).toUInt64.toUInt8
  have key : encodeKey pre n .lengthDelimited = pre.push tag :=
    small_key pre n .lengthDelimited (by rw [WireType.toNat, Nat.shiftLeft_eq]; omega)
  let hdr := encodeVarint (pre.push tag) b.size.toUInt64
  have h : (Bytes.Slice.ofByteArray (hdr ++ b ++ post)).get? pre.size = some tag := by
    unfold hdr; rw [encodeVarint_eq_append, ByteArray.append_assoc, ByteArray.append_assoc, slice_get?_mid]
  have len := Varint.read_digits b.size.toUInt64 (pre.push tag) (b ++ post) "reply"
  rw [← ByteArray.append_assoc, ByteArray.size_push] at len
  have bound : hdr.size + b.size ≤ (hdr ++ b ++ post).size := by rw [ByteArray.size_append, ByteArray.size_append]; omega
  unfold blob; rw [encodeBytes, key, Bytes.Pool.pushBytes, h]
  simp only [Option.bind, Strict.readPayload, Strict.readLength, ↓reduceIte,
    len, bind, Except.bind, pure, Except.pure, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  rw [ite_eq_left bound, extract_mid, ByteArray.size_append]; rfl

private theorem last_read (pre : ByteArray) (n : Nat) (b : ByteArray) (small : n < 16)
    (fits : b.size < 2^64) :
    lastField (encodeBytes pre n b) pre.size = some (((n <<< 3) + 2).toUInt64.toUInt8, b) := by
  have h := blob_read pre ByteArray.empty n b small fits
  rw [ByteArray.append_empty] at h
  simp only [lastField, h, Option.bind_eq_bind, Option.bind, guard, ↓reduceIte]; rfl

private theorem key_read (key : Key) : key? (keyBytes key) = some key := by
  let s : ProtoSchema := [⟨1, .uint64, true⟩, ⟨2, .uint64, true⟩]
  let vs : HValues s := (key.request, key.generation, ())
  have henc : keyBytes key = encodeSchema s vs := rfl
  have hstrict := decodeStrict64_encodeSchema (denseKinds WireKey.schema) (· == 1) none "key" s vs
    (by decide) (by decide)
    (by simp [s, vs, AllRequiredEmitted, shouldEmit])
    (by decide)
    ⟨trivial, trivial, trivial⟩ (fun _ h => by cases h)
  have proj : WireKey.iso.project (rawFields s vs).toArray = ⟨key.request, key.generation⟩ :=
    congrArg WireKey.iso.ofValues (projectSchema_rawFields s vs (by decide))
  unfold key? MessageIso.decodeDense; rw [henc, hstrict]
  simp only [Functor.map, Except.map, proj]; rfl

private theorem receipt_size (pre : ByteArray) (result : Result) :
    (receipt pre result).size ≤ pre.size + 24 := by
  have sized (n : Nat) (b : ByteArray) (small : n < 16) (fits : b.size ≤ 22) :
      (encodeBytes pre n b).size ≤ pre.size + 24 := by
    have short : b.size.toUInt64 < 128 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; change _ < 128; omega
    rw [encodeBytes_size, small_key _ _ _ (by rw [WireType.toNat, Nat.shiftLeft_eq]; omega),
      encodeVarint, dite_eq_left short, ByteArray.size_push, ByteArray.size_push, ByteArray.size_empty]
    omega
  cases result with
  | registered k =>
    apply sized 2 _ (by decide)
    have number_size (acc : ByteArray) (n : Nat) (v : UInt64) (small : n < 16) :
        (number acc n v).size ≤ acc.size + 11 := by
      apply Nat.le_trans (Varint.length_digits v (encodeKey acc n .varint))
      rw [small_key _ _ _ (by rw [WireType.toNat, Nat.shiftLeft_eq]; omega), ByteArray.size_push]
    unfold keyBytes
    have h := number_size .empty 1 k.request (by decide)
    rw [ByteArray.size_empty] at h
    have := number_size (number .empty 1 k.request) 2 k.generation (by decide)
    omega
  | conflict | exhausted | rejected => exact sized _ _ (by decide) (by decide)

/-- All four native outcomes, with no bound on either key field beyond UInt64. -/
public theorem decodeReceipt_iff {input payload : ByteArray} {result : Result} :
    decodeReceipt input payload = some result ↔ input.size ≤ maxRequestBytes ∧ payload = receipt (echo input) result := by
  constructor
  · intro accepted
    simp [decodeReceipt, guard, Option.bind_eq_some_iff] at accepted
    exact ⟨accepted.1, accepted.2.2.2⟩
  · rintro ⟨fits, rfl⟩
    have sz := receipt_size (echo input) result
    have read : parseReceipt (receipt (echo input) result) (echo input).size = some result := by
      cases result with
      | registered k =>
        rw [receipt, encodeBytes_size] at sz
        rw [parseReceipt, receipt, last_read _ 2 _ (by decide) (by omega)]
        simp [key_read]
      | conflict => rw [parseReceipt, receipt, last_read _ 3 _ (by decide) (by decide)]; rfl
      | exhausted => rw [parseReceipt, receipt, last_read _ 4 _ (by decide) (by decide)]; rfl
      | rejected => rw [parseReceipt, receipt, last_read _ 5 _ (by decide) (by decide)]; rfl
    simp [decodeReceipt, guard, fits, sz, read]

/-- One invocation selected by the pinned server lookup, after framing.
Pairing this invocation with a caller remains a transport assumption. -/
@[expose] public def Ran (scope : Scope) (service : Service) (path : String)
    (messages : Array ByteArray) (payload : ByteArray) (status : Grpc.Status) (a b : World) : Prop :=
  Hydra.Transport.Grpc.Routes.Ran (register scope service) path messages payload status a b

/-- Every route registered by `BuildIngress.register` (health, `Submit`, `Observe`) is distinct. -/
private theorem register_unique (scope : Scope) (service : Service) :
    Unique (register scope service) := by
  change ["/grpc.health.v1.Health/Check",
    "/hydra.adhoc.v1.BuildIngress/Submit", "/hydra.adhoc.v1.BuildIngress/Observe"].Nodup
  decide

variable {scope : Scope} {service : Service} {messages : Array ByteArray}
  {payload : ByteArray} {status : Grpc.Status} {a b : World}
  {decode : Array Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

section
set_option experimental.vcgen true

/-- The admitted operation and its effectful encoder share precisely the intermediate world. -/
public theorem handle_ok_iff {input : ByteArray} (good : status.code = .ok) :
    handle scope decode operation encode input a = .ok (payload, status) b ↔
      input.size ≤ maxRequestBytes ∧ status = .ok ∧
      ∃ id command result mid, decodeRequest decode input = .ok (id, command) ∧
        Invoked scope operation id command result a mid ∧ encode (echo input) result mid = .ok payload b := by
  rw [handle, UnaryHandlerSpec.handler_ok_iff good]
  cases h : decodeRequest decode input with
  | error => simp [handleSpec, h, Except.map]
  | ok pair =>
    obtain ⟨id, cmd⟩ := pair
    by_cases hs : id.toScope = scope <;>
      simp [handleSpec, h, Except.map, Invoked, hs, EIO.bind_ok_iff, EIO.pure_ok_iff, and_comm, -bind_pure_comp]

public theorem submit_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b ↔
      oneRequest (handle scope submission service.submit encodeReceipt) messages a = .ok (payload, status) b :=
  Ran.of_unique (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress") (method := "Submit")
    (by simp [register, registerUnaryList, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])

public theorem observe_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b ↔
      oneRequest (handle scope query service.observe observation) messages a = .ok (payload, status) b :=
  Ran.of_unique (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress") (method := "Observe")
    (by simp [register, registerUnaryList, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])

/-- The echo is the original request including optional field presence,
even for a refusal. A receipt does not report execution or delivery. -/
public theorem submit_ok (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b) (good : status.code = .ok) :
    ∃ input id build result, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest submission input = .ok (id, build) ∧ Invoked scope service.submit id build result a b ∧ payload = receipt (echo input) result := by
  obtain ⟨input, hmsg, ok⟩ := oneRequest_ok (submit_route.mp ran) good
  obtain ⟨fits, _, id, build, result, _, parsed, called, encoded⟩ :=
    (handle_ok_iff good).mp ok
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok encoded
  exact ⟨input, id, build, result, hmsg, fits, parsed, called, rfl⟩

/-- The application read and encoding are separate effects. This states
the exact encoder action. Lossless decoding requires a supported local build. -/
public theorem observe_ok (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b) (good : status.code = .ok) :
    ∃ input id expected result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest query input = .ok (id, expected) ∧ Invoked scope service.observe id expected result a mid ∧ observation (echo input) result mid = .ok payload b := by
  obtain ⟨input, hmsg, ok⟩ := oneRequest_ok (observe_route.mp ran) good
  obtain ⟨fits, _, id, expected, result, mid, parsed, called, encoded⟩ :=
    (handle_ok_iff good).mp ok
  exact ⟨input, id, expected, result, mid, hmsg, fits, parsed, called, encoded⟩

/-- The retained input and response bytes name one scoped Submit result.
No claim is made here about persistence or who may use the scope. -/
public def Returned (scope : Scope) (service : Service) (a b : World)
    (result : Result) (input payload : ByteArray) : Prop :=
  payload = receipt (echo input) result ∧
    ∃ id build, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b

namespace Observe

/-- Only the local build shape survives encoding. Normalize the digest
via the same byte sequence used by the service. -/
public def Local (build : Build) : Prop :=
  build.destination = none ∧ ∃ digest, Hydra.Hex.decode build.inputManifestSha256 = some digest ∧
    Hydra.Hex.encode digest = build.inputManifestSha256

private theorem build_read {build : Build} {bytes : ByteArray} (localBuild : Local build)
    (encoded : buildBytes build a = .ok bytes b) (fits : bytes.size < 2^64) :
    build? bytes = some build := by
  obtain ⟨dest, digest, parsed, canonical⟩ := localBuild
  unfold buildBytes at encoded; rw [parsed] at encoded; dsimp only at encoded
  obtain ⟨rfl, _⟩ := EIO.pure_ok encoded
  -- The server emits field 6 even for a *present* empty path. When absent,
  -- encode the implicit default with emission disabled. Projection ignores this bit.
  let s : ProtoSchema :=
    [⟨1, .text, true⟩, ⟨2, .bytes, true⟩, ⟨3, .text, true⟩, ⟨4, .text, true⟩,
     ⟨5, .text, true⟩, ⟨6, .text, build.expectedPath.isSome⟩, ⟨7, .text, true⟩]
  let vs : HValues s := (build.source, digest, build.storeDir, build.derivationPath,
    build.outputName, build.expectedPath.getD "", build.policy, ())
  let prefixBytes := encodeString (encodeString (encodeString
    (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest)
    3 build.storeDir) 4 build.derivationPath) 5 build.outputName
  have henc : encodeString (build.expectedPath.elim prefixBytes (encodeString prefixBytes 6)) 7 build.policy =
      encodeSchema s vs := by
    dsimp only [s, vs]; cases build.expectedPath <;> rfl
  rw [henc] at fits ⊢
  have hstrict := decodeStrict64_encodeSchema
    (denseKinds WireBuild.schema) (· != 6) none "build" s vs
    (by dsimp only [s]; cases build.expectedPath.isSome <;> decide)
    (by dsimp only [s]; cases build.expectedPath.isSome <;> decide)
    (by simp [s, vs, AllRequiredEmitted, shouldEmit])
    (by dsimp only [s]; cases build.expectedPath.isSome <;> decide)
    (fits64_all s vs fits) (fun _ h => by cases h)
  unfold build?; rw [hstrict]
  have proj : WireBuild.iso.project (rawFields s vs).toArray = WireBuild.iso.ofValues vs :=
    congrArg WireBuild.iso.ofValues
      (projectSchema_rawFields s vs (by dsimp only [s]; cases build.expectedPath.isSome <;> decide))
  simp only [Except.toOption, Bind.bind, Option.bind, proj]
  cases present : build.expectedPath <;>
    simp [WireBuild.iso, s, vs, rawFields, shouldEmit, Strict.FieldKind.isDefault, present,
      Strict.FieldKind.wireType, WireRoundtrip.fieldBytes?_cons_match,
      WireRoundtrip.fieldBytes?_cons_skip, WireRoundtrip.fieldBytes?_nil, canonical] <;>
    (cases build; dsimp only at present dest; cases present; cases dest; rfl)

private def grantBytes (g : Grant) : ByteArray := encodeBool (encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment)) 3 g.chargeHeld

private theorem grant_read (g : Grant) (fits : (grantBytes g).size < 2^64) : grant? (grantBytes g) = some g := by
  let s : ProtoSchema := [⟨1, .uint64, true⟩, ⟨2, .text, true⟩, ⟨3, .bool, true⟩]
  let vs : HValues s := (g.operation, toString g.assignment, g.chargeHeld, ())
  have henc : grantBytes g = encodeSchema s vs := rfl
  rw [henc] at fits ⊢
  have hstrict := decodeStrict64_encodeSchema (denseKinds WireGrant.schema) (fun _ => true) none "grant" s vs
    (by decide) (by decide) (by simp [s, vs, AllRequiredEmitted, shouldEmit])
    (by decide)
    (fits64_all s vs fits) (fun _ h => by cases h)
  have proj : WireGrant.iso.project (rawFields s vs).toArray = WireGrant.iso.ofValues vs :=
    congrArg WireGrant.iso.ofValues (projectSchema_rawFields s vs (by decide))
  unfold grant? MessageIso.decodeDense; rw [hstrict]
  simp only [Functor.map, Except.map, Except.toOption, Bind.bind, Option.bind, proj]
  dsimp only [WireGrant.iso, vs]; rw [WireRoundtrip.canonicalNat_toString]; rfl

private theorem decision_read (d : Hydra.Completion.Observation) : decision? (decisionTag d).toUInt64 = some d := by
  cases d with | terminal outcome => cases outcome <;> rfl | _ => rfl

private def registration (key : Key) (build : ByteArray) (d : Hydra.Completion.Observation) (grant : Option Grant) : ByteArray :=
  let fields := encodeUInt32 (encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 build) 3 (decisionTag d)
  grant.elim fields fun g => encodeBytes fields 4 (grantBytes g)

private theorem registration_read {build : Build} {bytes : ByteArray} (localBuild : Local build) (encoded : buildBytes build a = .ok bytes b)
    (key : Key) (d : Hydra.Completion.Observation) (grant : Option Grant) (fits : (registration key bytes d grant).size < 2^64) :
    registration? (registration key bytes d grant) = some (.registered key build d grant) := by
  let acc1 := encodeBytes ByteArray.empty 1 (keyBytes key)
  let acc2 := encodeBytes acc1 2 bytes
  let fields := encodeUInt32 acc2 3 (decisionTag d)
  let tail := grant.elim ByteArray.empty (fun g => encodeBytes ByteArray.empty 4 (grantBytes g))
  have eq : registration key bytes d grant = fields ++ tail := by
    cases grant <;> simp only [registration, Option.elim_none, Option.elim_some, tail, fields, acc2, acc1,
      ByteArray.append_empty]; exact encodeBytes_eq_append _ _ _
  have sizes : acc1.size + bytes.size ≤ acc2.size := by
    rw [encodeBytes_size acc1 2 bytes]; omega
  have keyBound : (keyBytes key).size ≤ acc1.size := encodeBytes_payload_le _ _
  have grow : acc2.size ≤ fields.size := by
    unfold fields; rw [encodeUInt32_size]; omega
  rw [eq, ByteArray.size_append] at fits
  have short : bytes.size < 2^64 := by omega
  have h1 : blob (fields ++ tail) 0 = some (10, keyBytes key, acc1.size) := by
    unfold fields acc2; rw [encodeUInt32_eq_append, encodeBytes_eq_append, ByteArray.append_assoc, ByteArray.append_assoc]
    exact blob_read .empty _ 1 _ (by decide) (by omega)
  have h2 : blob (fields ++ tail) acc1.size = some (18, bytes, acc2.size) := by
    unfold fields; rw [encodeUInt32_eq_append, ByteArray.append_assoc]
    exact blob_read acc1 _ 2 _ (by decide) short
  have hd : fields = encodeVarint (acc2.push 24) (decisionTag d).toUInt64 := by
    unfold fields encodeUInt32; rw [small_key _ 3 _ (by decide)]; rfl
  have tag : (Bytes.Slice.ofByteArray (fields ++ tail)).get? acc2.size = some 24 := by
    rw [hd, encodeVarint_eq_append, ByteArray.append_assoc, slice_get?_mid]
  have val := Varint.read_digits (decisionTag d).toUInt64 (acc2.push 24) tail
  rw [← hd, ByteArray.size_push] at val
  rw [eq, registration?]
  simp only [h1, h2, Option.bind_eq_bind, Option.bind, tag, guard, ↓reduceIte, val,
    key_read, build_read localBuild encoded short, decision_read, pure, Except.toOption]
  cases grant with
  | none => simp [tail]
  | some g =>
    have h := encodeBytes_eq_append fields 4 (grantBytes g)
    have hg : (grantBytes g).size < 2^64 := by
      simp only [tail, Option.elim_some, encodeBytes_size] at fits; omega
    have more : fields.size ≠ (encodeBytes fields 4 (grantBytes g)).size := by
      rw [encodeBytes_size]; have := varint_grows .empty (grantBytes g).size.toUInt64; omega
    simp only [tail, Option.elim_some, ← h, more, ↓reduceIte, last_read _ 4 _ (by decide) hg,
      show ((4 : Nat) <<< 3 + 2).toUInt64.toUInt8 = 34 from rfl, grant_read g hg]

/-- The native wire omits a delivery destination and sends the manifest
digest as bytes. This is a representation condition, not an approval check. -/
public def Representable : Observation → Prop
  | .registered _ build _ _ => Local build
  | .absent | .keyMismatch => True

private theorem echoed {input bytes : ByteArray} {tag limit : Nat}
    (fits : input.size ≤ maxRequestBytes) (tiny : tag < 16) (short : bytes.size < 2^64)
    (small : (encodeBytes (echo input) tag bytes).size ≤ limit) :
    decodeAnswer limit input (encodeBytes (echo input) tag bytes) =
      outcome (((tag <<< 3) + 2).toUInt64.toUInt8, bytes) := by
  have h : blob (encodeBytes (echo input) tag bytes) 0 = some (10, input, (echo input).size) := by
    rw [encodeBytes_eq_append]
    exact blob_read .empty _ 1 _ (by decide) (by unfold maxRequestBytes at fits; omega)
  simp only [decodeAnswer, fits, small, and_self, guard, ↓reduceIte, pure, Option.bind_eq_bind,
    Option.bind, h, last_read _ _ _ tiny short]

/-- Recover the exact generated outcome, including both uint64 fields,
optional expected path, decision, optional grant, operation, unbounded
decimal assignment and the explicitly present hold flag. -/
public theorem roundtrip {limit : Nat} {input : ByteArray} {result : Observation}
    (localResult : Representable result)
    (fits : input.size ≤ maxRequestBytes) (bounded : payload.size ≤ limit) (native : limit < 2^64)
    (encoded : observation (echo input) result a = .ok payload b) :
    decodeAnswer limit input payload = some result := by
  cases result with
  | absent | keyMismatch =>
    obtain ⟨rfl, _⟩ := EIO.pure_ok encoded
    rw [echoed fits (by decide) (by decide) bounded]; rfl
  | registered key build decision grant =>
    unfold observation at encoded
    obtain ⟨bytes, _, built, sent⟩ := EIO.bind_ok encoded
    have eq : payload = encodeBytes (echo input) 5 (registration key bytes decision grant) := by
      cases grant <;> dsimp only at sent <;> obtain ⟨rfl, _⟩ := EIO.pure_ok sent <;>
        simp [registration, Hydra.Transport.Proto.fieldBytes, keyBytes, number, grantBytes]
    subst payload
    have fitsReg : (registration key bytes decision grant).size < 2^64 := by
      rw [encodeBytes_size] at bounded; omega
    rw [echoed fits (by decide) fitsReg bounded]
    exact registration_read localResult built key decision grant fitsReg

/-- The paired query and exact decoded observation are backed by the
same application read. The scope check alone cannot authorize a client. -/
public def Returned (scope : Scope) (service : Service) (a mid : World) (limit : Nat)
    (result : Observation) (input payload : ByteArray) : Prop :=
  decodeAnswer limit input payload = some result ∧
    ∃ id expected, decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected result a mid

/-- Project one paired successful Observe invocation. The representation
premise concerns this provider's answers. Neither the network pairing nor
the durability of the registration follows from the echo. -/
public theorem received {input : ByteArray} {limit : Nat} {response : H2.Response}
    {reply : Grpc.CallResult} {s t : World}
    (received : unaryResult limit response s = .ok reply t)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (supported : ∀ id expected result mid,
      decodeRequest query input = .ok (id, expected) →
      Invoked scope service.observe id expected result a mid → Representable result)
    (old : Hydra.Protocol.AuthorityCall.Value ByteArray (fun _ => ByteArray)) :
    messages = #[input] ∧ ∃ result mid,
      Returned scope service a mid limit result input reply.message ∧
      ∃ bytes, Decoded limit response bytes s t ∧
        Hydra.Protocol.AuthorityCall.Answered (Returned scope service a mid limit result)
          input old [bytes] reply.message := by
  obtain ⟨bytes, id, expected, result, mid, rfl, fits, decoded, invoked, encoded⟩ :=
    observe_ok ran good
  have same : bytes = input := Option.some.inj sent
  subst bytes
  have called : Returned scope service a mid limit result input reply.message :=
    ⟨roundtrip (supported _ _ _ _ decoded invoked) fits bounded native encoded, id, expected, decoded, invoked⟩
  exact ⟨rfl, result, mid, called, (unaryResult_answered _ _ _ received good).mpr called⟩

end Observe

end

end Hydra.Controller.BuildIngress.Native
