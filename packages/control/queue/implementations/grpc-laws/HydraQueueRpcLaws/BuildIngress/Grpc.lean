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
import HydraTransport.Grpc.Varint
import HydraTransportLaws.Grpc.Gzip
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
import all HydraTransport.Grpc.Varint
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
open Hydra.Transport.Grpc.Routes (Unique lookup registerUnaryList unique_registerUnary_list
  Ran.of_unique Ran.ok_iff_oneRequest)
open Hydra.Transport.Proto

private theorem digit (n : Nat) (h : n < 128) : Varint.digits n.toUInt64 = [n.toUInt8] := by
  have low : n.toUInt64 < 128 := UInt64.lt_iff_toNat_lt.mpr (by change n % 2^64 < 128; omega)
  simp [Varint.digits, encodeVarint, low]

private theorem key_digits (key : Key) : (keyBytes key).data.toList = 8 :: Varint.digits key.request ++ (16 :: Varint.digits key.generation) := by
  simp only [keyBytes, number, encodeKey, Varint.encoded, WireType.toNat, ByteArray.data_empty,
    Array.toList_empty, List.nil_append, List.append_assoc]
  rw [digit (1 <<< 3 + 0) (by decide), digit (2 <<< 3 + 0) (by decide)]; simp

private theorem key_size (key : Key) : (keyBytes key).size ≤ 22 := by
  have eq := congrArg List.length (key_digits key); have := Varint.length_digits key.request; have := Varint.length_digits key.generation; simp at eq; omega

private theorem suffix (acc : ByteArray) (tag : Nat) (small : tag < 16) (bytes : ByteArray) (fits : bytes.size ≤ 22) :
    (encodeBytes acc tag bytes).data.toList = acc.data.toList ++ (((tag <<< 3) + 2).toUInt8 :: bytes.size.toUInt8 :: bytes.data.toList) := by
  have low : (tag <<< 3) + 2 < 128 := by rw [Nat.shiftLeft_eq]; omega
  simp only [encodeBytes, encodeKey, Bytes.Pool.pushBytes, ByteArray.data_append, Array.toList_append,
    Varint.encoded, show WireType.lengthDelimited.toNat = 2 from rfl, digit _ low, digit _ (by omega : bytes.size < 128)]; simp

private theorem parsed (acc : ByteArray) (result : Result) :
    (receipt acc result).size ≤ acc.size + 24 ∧ parseReceipt ((receipt acc result).data.toList.drop acc.size) = some result := by
  have bounded (tag : Nat) (small : tag < 16) (bytes : ByteArray) (fits : bytes.size ≤ 22) : (encodeBytes acc tag bytes).size ≤ acc.size + 24 := by
    have eq := congrArg List.length (suffix acc tag small bytes fits); simp at eq; omega
  cases result with
  | registered key =>
    refine ⟨bounded 2 (by decide) _ (key_size key), ?_⟩
    rw [receipt, suffix _ 2 (by decide) _ (key_size key), List.drop_left' (by simp), key_digits]
    simp [parseReceipt, Varint.read_digits, by simpa using Varint.read_digits key.generation []]
  | conflict | exhausted | rejected =>
    unfold receipt; refine ⟨bounded _ (by decide) _ (by decide), ?_⟩; rw [suffix _ _ (by decide) _ (by decide), List.drop_left' (by simp)]; rfl

/-- All four native outcomes, with no bound on either key field beyond UInt64. -/
public theorem decodeReceipt_iff {input payload : ByteArray} {result : Result} :
    decodeReceipt input payload = some result ↔ input.size ≤ maxRequestBytes ∧ payload = receipt (echo input) result := by
  constructor
  · intro accepted; simp [decodeReceipt, guard, Option.bind_eq_some_iff] at accepted; exact ⟨accepted.1, accepted.2.2.2⟩
  · rintro ⟨fits, rfl⟩; obtain ⟨bound, read⟩ := parsed (echo input) result; simp [decodeReceipt, fits, bound, read, guard, List.extract, List.take_of_length_le]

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

private theorem handle_exec {input : ByteArray} (got : handle scope decode operation encode input a = .ok (payload, status) b) :
    ((status.code != .ok) = true ∧ payload = ByteArray.empty) ∨
    (∃ id command result mid, input.size ≤ maxRequestBytes ∧ decodeRequest decode input = .ok (id, command) ∧
      Invoked scope operation id command result a mid ∧ encode (echo input) result mid = .ok payload b ∧ status = .ok) := by
  unfold handle at got; by_cases hbig : input.size > maxRequestBytes
  · simp only [hbig, ↓reduceIte] at got; obtain ⟨h, _⟩ := EIO.pure_ok got; cases h; exact .inl ⟨rfl, rfl⟩
  · simp only [hbig, ↓reduceIte] at got; cases hdec : decodeRequest decode input with
    | error => rw [hdec] at got; obtain ⟨h, _⟩ := EIO.pure_ok got; cases h; exact .inl ⟨rfl, rfl⟩
    | ok pair =>
      obtain ⟨id, command⟩ := pair; rw [hdec] at got; dsimp only at got; by_cases hsame : (id.toScope == scope) = true
      · simp only [hsame, ↓reduceIte] at got; apply Triple.of_ok got; vcgen <;> cases ‹_ = (payload, status)›
        · exact .inr ⟨id, command, _, _, Nat.le_of_not_gt hbig, rfl, ⟨beq_iff_eq.mp hsame, ‹_›⟩, by simp_all, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
      · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at got; obtain ⟨h, _⟩ := EIO.pure_ok got; cases h; exact .inl ⟨rfl, rfl⟩

/-- An OK invocation of `oneRequest (handle ...)` witnesses a bounded singleton input,
successful request decoding, scoped `Invoked`, and reply encoding via `UnaryHandlerSpec.handler_ok`. -/
private theorem handle_ok (ran : oneRequest (handle scope decode operation encode) messages a = .ok (payload, status) b) (good : status.code = .ok) :
    ∃ input id command result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest decode input = .ok (id, command) ∧ Invoked scope operation id command result a mid ∧ encode (echo input) result mid = .ok payload b := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok ran good
  rcases handle_exec ok with ⟨bad, _⟩ | ⟨id, command, result, mid, fits, dec, inv, enc, _⟩
  · simp [good] at bad; cases bad
  · exact ⟨input, id, command, result, mid, rfl, fits, dec, inv, enc⟩

/-- Any invocation of `oneRequest (handle ...)` either returns `.ok` or an empty body with non-OK status. -/
public theorem handle_status {input : ByteArray} (got : oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, status) b) :
    status = Grpc.Status.ok ∨ ((status.code != .ok) = true ∧ payload = ByteArray.empty) := by
  rw [oneRequest_singleton] at got
  rcases handle_exec got with ⟨bad, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> [exact .inr ⟨bad, rfl⟩; exact .inl rfl]

private theorem handle_body {input : ByteArray} {id : Identity} {command : α} {res : Except IO.Error ByteArray} {out : ByteArray × Grpc.Status}
    (fits : input.size ≤ maxRequestBytes) (parsed : decodeRequest decode input = .ok (id, command)) (same : id.toScope = scope)
    (exec : (operation id command >>= encode (echo input)).toBaseIO a = .mk res b)
    (ret : (match res with | .ok reply => (pure (reply, Grpc.Status.ok) : IO _) | .error _ => pure (ByteArray.empty, .unavailable "build ingress operation unconfirmed")) b = .ok out b) :
    oneRequest (handle scope decode operation encode) #[input] a = .ok out b := by
  rw [oneRequest_singleton]; unfold handle; simp only [Nat.not_lt.mpr fits, ↓reduceIte, parsed, same, beq_self_eq_true]
  rw [EIO.bind_of_ok _ (by rw [EIO.lift_BaseIO_eq, exec])]; exact ret

/-- An admitted, scoped `operation` followed by `encode` reduces `oneRequest (handle ...)` to `.ok`. -/
public theorem handle_answered {input : ByteArray} {id : Identity} {command : α} {result : β} (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest decode input = .ok (id, command)) (called : Invoked scope operation id command result a b) (encoded : encode (echo input) result b = .ok payload b) :
    oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, Grpc.Status.ok) b :=
  handle_body fits parsed called.1 (EIO.toBaseIO_eq_ok.mpr (EIO.bind_ok_iff.mpr ⟨result, b, called.2, encoded⟩)) (EIO.pure_eq _ b)

public theorem submit_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b ↔
      oneRequest (handle scope submission service.submit encodeReceipt) messages a = .ok (payload, status) b :=
  Ran.of_unique (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress") (method := "Submit")
    (by simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])

public theorem observe_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b ↔
      oneRequest (handle scope query service.observe observation) messages a = .ok (payload, status) b :=
  Ran.of_unique (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress") (method := "Observe")
    (by simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])

/-- The echo is the original request including optional field presence,
even for a refusal. A receipt does not report execution or delivery. -/
public theorem submit_ok (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b) (good : status.code = .ok) :
    ∃ input id build result, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest submission input = .ok (id, build) ∧ Invoked scope service.submit id build result a b ∧ payload = receipt (echo input) result := by
  obtain ⟨input, rfl, ok, _⟩ := (Ran.ok_iff_oneRequest (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress")
    (method := "Submit") (handle := handle scope submission service.submit encodeReceipt)
    (by simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])).mp ⟨ran, good⟩
  obtain ⟨_, id, build, result, _, hmsg, fits, parsed, called, encoded⟩ := handle_ok (by rw [oneRequest_singleton]; exact ok) good
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok encoded; cases hmsg; exact ⟨input, id, build, result, rfl, fits, parsed, called, rfl⟩

/-- The application read and encoding are separate effects. This states
the exact encoder action. Lossless decoding requires a supported local build. -/
public theorem observe_ok (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b) (good : status.code = .ok) :
    ∃ input id expected result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest query input = .ok (id, expected) ∧ Invoked scope service.observe id expected result a mid ∧ observation (echo input) result mid = .ok payload b := by
  obtain ⟨input, rfl, ok, _⟩ := (Ran.ok_iff_oneRequest (register_unique scope service) (service := "hydra.adhoc.v1.BuildIngress")
    (method := "Observe") (handle := handle scope query service.observe observation)
    (by simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary, _root_.Grpc.Server.registerClientStream])).mp ⟨ran, good⟩
  exact handle_ok (by rw [oneRequest_singleton]; exact ok) good

/-- The retained input and response bytes name one scoped Submit result.
No claim is made here about persistence or who may use the scope. -/
public def Returned (scope : Scope) (service : Service) (a b : World)
    (result : Result) (input payload : ByteArray) : Prop :=
  payload = receipt (echo input) result ∧
    ∃ id build, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b

namespace Observe

private def blob (tag : Nat) (value : ByteArray) : Bytes :=
  Varint.digits ((tag <<< 3) + 2).toUInt64 ++ (Varint.digits value.size.toUInt64 ++ value.data.toList)

private def scalar (tag value : UInt64) : Bytes :=
  Varint.digits tag ++ Varint.digits value

private theorem bytes_field (acc : ByteArray) (n : Nat) (b : ByteArray) :
    (encodeBytes acc n b).data.toList = acc.data.toList ++ blob n b := by
  simp only [encodeBytes, encodeKey, Bytes.Pool.pushBytes, ByteArray.data_append,
    Array.toList_append, Varint.encoded, WireType.toNat, blob, List.append_assoc]

private theorem uint_field (acc : ByteArray) (n : Nat) (v : UInt64) :
    (number acc n v).data.toList = acc.data.toList ++ scalar (n <<< 3).toUInt64 v := by
  simp only [number, encodeKey, Varint.encoded, WireType.toNat, Nat.add_zero, scalar, List.append_assoc]

private theorem bytes_bound (acc : ByteArray) (n : Nat) (b : ByteArray) :
    acc.size + b.size < (encodeBytes acc n b).size := by
  rw [Size.encodeBytes_size]
  have := Size.varint_grows (encodeKey ByteArray.empty n .lengthDelimited) b.size.toUInt64
  have := Size.varint_grows ByteArray.empty (((n <<< 3) + 2).toUInt64); omega

private theorem string_bound (acc : ByteArray) (n : Nat) (s : String) :
    acc.size + s.toUTF8.size < (encodeString acc n s).size := bytes_bound acc n s.toUTF8

private theorem blob_read {tag : Nat} {b : ByteArray} {rest : Bytes} (fits : b.size < 2^64) :
    takeBlob tag (blob tag b ++ rest) = some (b, rest) := by
  have hmod : b.size % 18446744073709551616 = b.size := Nat.mod_eq_of_lt (by simpa using fits)
  simp [takeBlob, blob, Varint.read_digits, guard, hmod]

private theorem blob_end {tag : Nat} {b : ByteArray} (fits : b.size < 2^64) :
    takeBlob tag (blob tag b) = some (b, []) := by simpa only [List.append_nil] using blob_read (tag := tag) (rest := []) fits

private theorem scalar_read (tag value : UInt64) (rest : Bytes) :
    takeScalar tag (scalar tag value ++ rest) = some (value, rest) := by
  simp [takeScalar, scalar, Varint.read_digits, guard]

private theorem scalar_end (tag value : UInt64) :
    takeScalar tag (scalar tag value) = some (value, []) := by simpa only [List.append_nil] using scalar_read tag value []

private theorem key_read (key : Key) : key? (keyBytes key) = some key := by
  let s : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
    [⟨1, .uint64, true⟩, ⟨2, .uint64, true⟩]
  let vs : Hydra.Transport.Proto.ProtoSchema.HValues s := (key.request, key.generation, ())
  have henc : keyBytes key = Hydra.Transport.Proto.ProtoSchema.encodeSchema s vs := by
    simp only [keyBytes, number, s, vs, Hydra.Transport.Proto.ProtoSchema.encodeSchema,
      Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
      Hydra.Transport.Proto.ProtoSchema.encodeField,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.encodeOne,
      Hydra.Transport.Proto.ProtoSchema.encodeUInt64, Bool.true_or, ↓reduceIte]
  have hstrict := Hydra.Transport.Proto.ProtoSchema.decodeStrict64_encodeSchema
    #[.uint64, .uint64] (· == 1) none "key" s vs
    (by decide) (by decide)
    (by simp [s, vs, Hydra.Transport.Proto.ProtoSchema.AllRequiredEmitted,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit])
    (by intro idx hlt hreq; match idx with
        | 0 => exact ⟨⟨1, .uint64, true⟩, by simp [s], rfl⟩
        | 1 => simp at hreq
        | _ + 2 => simp at hlt)
    ⟨trivial, trivial, trivial⟩ (fun _ h => by cases h)
  have hproj := Hydra.Transport.Proto.ProtoSchema.projectSchema_rawFields s vs (by decide)
  unfold key?
  rw [henc, hstrict]
  simp only [Except.toOption, Bind.bind, Option.bind, WireKey.schema, WireKey.iso]
  change some (⟨(Hydra.Transport.Proto.ProtoSchema.projectSchema
    (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray s).1,
    (Hydra.Transport.Proto.ProtoSchema.projectSchema
    (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray s).2.1⟩ : Key) = some key
  rw [hproj]

private theorem string_field (acc : ByteArray) (n : Nat) (s : String) :
    (encodeString acc n s).data.toList = acc.data.toList ++ blob n s.toUTF8 := bytes_field _ _ _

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
  cases present : build.expectedPath with
  | none =>
    let s : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
      [⟨1, .text, true⟩, ⟨2, .bytes, true⟩, ⟨3, .text, true⟩,
       ⟨4, .text, true⟩, ⟨5, .text, true⟩, ⟨7, .text, true⟩]
    let vs : Hydra.Transport.Proto.ProtoSchema.HValues s :=
      (build.source, digest, build.storeDir, build.derivationPath, build.outputName, build.policy, ())
    have henc : encodeString (encodeString (encodeString (encodeString
        (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest)
        3 build.storeDir) 4 build.derivationPath) 5 build.outputName) 7 build.policy =
        Hydra.Transport.Proto.ProtoSchema.encodeSchema s vs := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.encodeSchema,
        Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
        Hydra.Transport.Proto.ProtoSchema.encodeField,
        Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.encodeOne, Bool.true_or, ↓reduceIte]
    simp only [present, Option.elim_none, henc] at fits ⊢
    have hfits := Hydra.Transport.Proto.ProtoSchema.fits64_all s vs fits
    have hstrict := Hydra.Transport.Proto.ProtoSchema.decodeStrict64_encodeSchema
      #[.text, .bytes, .text, .text, .text, .text, .text] (· != 6) none "build" s vs
      (by decide) (by decide)
      (by simp [s, vs, Hydra.Transport.Proto.ProtoSchema.AllRequiredEmitted,
        Hydra.Transport.Proto.ProtoSchema.shouldEmit])
      (by intro idx hlt hreq; match idx with
          | 0 => exact ⟨⟨1, .text, true⟩, by simp [s], rfl⟩
          | 1 => exact ⟨⟨2, .bytes, true⟩, by simp [s], rfl⟩
          | 2 => exact ⟨⟨3, .text, true⟩, by simp [s], rfl⟩
          | 3 => exact ⟨⟨4, .text, true⟩, by simp [s], rfl⟩
          | 4 => exact ⟨⟨5, .text, true⟩, by simp [s], rfl⟩
          | 5 => simp at hreq
          | 6 => exact ⟨⟨7, .text, true⟩, by simp [s], rfl⟩
          | _ + 7 => simp at hlt)
      hfits (fun _ h => by cases h)
    have h1' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1).bind String.fromUTF8? = some build.source := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte, Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match,
        Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8, Option.bind_some]
    have h2 : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 = some digest := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 2 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 2 rfl rfl
    have h3' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3).bind String.fromUTF8? = some build.storeDir := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 3 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h4' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 4).bind String.fromUTF8? = some build.derivationPath := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 4 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h5' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 5).bind String.fromUTF8? = some build.outputName := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 5 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h6 : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 6 = none := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_nil 6
    have h7' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 7).bind String.fromUTF8? = some build.policy := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 7 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    unfold build?
    rw [hstrict]
    simp only [Except.toOption, Bind.bind, Option.bind, pure]
    dsimp only [WireBuild.iso, WireBuild.schema, Hydra.Transport.Proto.ProtoSchema.projectSchema,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField]
    rw [h1', h2, h3', h4', h5', h6, h7']
    simp only [Option.getD_some, canonical]
    cases build; simp_all
  | some p =>
    let s : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
      [⟨1, .text, true⟩, ⟨2, .bytes, true⟩, ⟨3, .text, true⟩,
       ⟨4, .text, true⟩, ⟨5, .text, true⟩, ⟨6, .text, true⟩, ⟨7, .text, true⟩]
    let vs : Hydra.Transport.Proto.ProtoSchema.HValues s :=
      (build.source, digest, build.storeDir, build.derivationPath, build.outputName, p, build.policy, ())
    have henc : encodeString (encodeString (encodeString (encodeString (encodeString
        (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest)
        3 build.storeDir) 4 build.derivationPath) 5 build.outputName) 6 p) 7 build.policy =
        Hydra.Transport.Proto.ProtoSchema.encodeSchema s vs := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.encodeSchema,
        Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
        Hydra.Transport.Proto.ProtoSchema.encodeField,
        Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.encodeOne, Bool.true_or, ↓reduceIte]
    simp only [present, Option.elim_some, henc] at fits ⊢
    have hfits := Hydra.Transport.Proto.ProtoSchema.fits64_all s vs fits
    have hstrict := Hydra.Transport.Proto.ProtoSchema.decodeStrict64_encodeSchema
      #[.text, .bytes, .text, .text, .text, .text, .text] (· != 6) none "build" s vs
      (by decide) (by decide)
      (by simp [s, vs, Hydra.Transport.Proto.ProtoSchema.AllRequiredEmitted,
        Hydra.Transport.Proto.ProtoSchema.shouldEmit])
      (by intro idx hlt hreq; match idx with
          | 0 => exact ⟨⟨1, .text, true⟩, by simp [s], rfl⟩
          | 1 => exact ⟨⟨2, .bytes, true⟩, by simp [s], rfl⟩
          | 2 => exact ⟨⟨3, .text, true⟩, by simp [s], rfl⟩
          | 3 => exact ⟨⟨4, .text, true⟩, by simp [s], rfl⟩
          | 4 => exact ⟨⟨5, .text, true⟩, by simp [s], rfl⟩
          | 5 => simp at hreq
          | 6 => exact ⟨⟨7, .text, true⟩, by simp [s], rfl⟩
          | _ + 7 => simp at hlt)
      hfits (fun _ h => by cases h)
    have h1' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1).bind String.fromUTF8? = some build.source := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte, Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match,
        Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8, Option.bind_some]
    have h2 : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 = some digest := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 2 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 2 rfl rfl
    have h3' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3).bind String.fromUTF8? = some build.storeDir := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 3 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h4' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 4).bind String.fromUTF8? = some build.derivationPath := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 4 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h5' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 5).bind String.fromUTF8? = some build.outputName := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 5 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h6b : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 6 = some p.toUTF8 := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 6 rfl rfl]
    have h6 : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 6).bind String.fromUTF8? = some p := by
      rw [h6b]; exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    have h7' : (fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 7).bind String.fromUTF8? = some build.policy := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 7 rfl rfl]
      exact Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8 _
    unfold build?
    rw [hstrict]
    simp only [Except.toOption, Bind.bind, Option.bind, pure]
    dsimp only [WireBuild.iso, WireBuild.schema, Hydra.Transport.Proto.ProtoSchema.projectSchema,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField]
    rw [h1', h2, h3', h4', h5', h7']
    simp only [h6b, Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8, Option.getD_some, canonical]
    cases build; simp_all

private def grantBytes (g : Grant) : ByteArray := encodeBool (encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment)) 3 g.chargeHeld

private theorem uint32_bound (acc : ByteArray) (n : Nat) (v : UInt32) : acc.size < (encodeUInt32 acc n v).size := by
  unfold encodeUInt32; have := Size.varint_grows (encodeKey acc n .varint) v.toUInt64
  have := Size.varint_grows acc ((n <<< 3 + WireType.varint.toNat).toUInt64); unfold encodeKey at *; omega

private theorem grant_read (g : Grant) (fits : (grantBytes g).size < 2^64) : grant? (grantBytes g) = some g := by
  let s : Hydra.Transport.Proto.ProtoSchema.ProtoSchema :=
    [⟨1, .uint64, true⟩, ⟨2, .text, true⟩, ⟨3, .bool, true⟩]
  let vs : Hydra.Transport.Proto.ProtoSchema.HValues s := (g.operation, toString g.assignment, g.chargeHeld, ())
  have henc : grantBytes g = Hydra.Transport.Proto.ProtoSchema.encodeSchema s vs := by
    simp only [grantBytes, number, s, vs, Hydra.Transport.Proto.ProtoSchema.encodeSchema,
      Hydra.Transport.Proto.ProtoSchema.encodeSchemaAux,
      Hydra.Transport.Proto.ProtoSchema.encodeField,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.encodeOne,
      Hydra.Transport.Proto.ProtoSchema.encodeUInt64, Bool.true_or, ↓reduceIte]
  rw [henc] at fits ⊢
  have hfits := Hydra.Transport.Proto.ProtoSchema.fits64_all s vs fits
  have hstrict := Hydra.Transport.Proto.ProtoSchema.decodeStrict64_encodeSchema
    #[.uint64, .text, .bool] (fun _ => true) none "grant" s vs
    (by decide) (by decide)
    (by simp [s, vs, Hydra.Transport.Proto.ProtoSchema.AllRequiredEmitted,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit])
    (by intro idx hlt _; match idx with
        | 0 => exact ⟨⟨1, .uint64, true⟩, by simp [s], rfl⟩
        | 1 => exact ⟨⟨2, .text, true⟩, by simp [s], rfl⟩
        | 2 => exact ⟨⟨3, .bool, true⟩, by simp [s], rfl⟩
        | _ + 3 => simp at hlt)
    hfits (fun _ h => by cases h)
  have hproj := Hydra.Transport.Proto.ProtoSchema.projectSchema_rawFields s vs (by decide)
  unfold grant?
  rw [hstrict]
  simp only [Except.toOption, Bind.bind, Option.bind, WireGrant.schema]
  change (do
    let wg := WireGrant.iso.ofValues (Hydra.Transport.Proto.ProtoSchema.projectSchema
      (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray s)
    let .ok n := Hydra.Transport.Proto.Strict.canonicalNat wg.assignment "assignment" | none
    return (⟨wg.operation, n, wg.charge_held⟩ : Grant)) = some g
  rw [hproj]
  dsimp only [WireGrant.iso, vs]
  simp only [Strict.canonicalNat, Nat.toString_eq_repr, Nat.toNat?_repr,
    beq_self_eq_true, ↓reduceIte, pure, Except.pure]

private theorem decision_read (d : Hydra.Completion.Observation) : decision? (decisionTag d).toUInt64 = some d := by
  cases d with | terminal outcome => cases outcome <;> rfl | _ => rfl

private def registration (key : Key) (build : ByteArray) (d : Hydra.Completion.Observation) (grant : Option Grant) : ByteArray :=
  let fields := encodeUInt32 (encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 build) 3 (decisionTag d)
  grant.elim fields fun g => encodeBytes fields 4 (grantBytes g)

private theorem registration_read {build : Build} {bytes : ByteArray} (localBuild : Local build) (encoded : buildBytes build a = .ok bytes b)
    (key : Key) (d : Hydra.Completion.Observation) (grant : Option Grant) (fits : (registration key bytes d grant).size < 2^64) :
    registration? (registration key bytes d grant) = some (.registered key build d grant) := by
  let acc1 := encodeBytes ByteArray.empty 1 (keyBytes key); let acc2 := encodeBytes acc1 2 bytes
  have b1 := bytes_bound ByteArray.empty 1 (keyBytes key); have b2 := bytes_bound acc1 2 bytes; have b3 := uint32_bound acc2 3 (decisionTag d)
  dsimp only [acc1, acc2] at b2 b3
  have fields : (registration key bytes d grant).data.toList =
      blob 1 (keyBytes key) ++ (blob 2 bytes ++ (scalar 24 (decisionTag d).toUInt64 ++ grant.elim [] (fun g => blob 4 (grantBytes g)))) := by
    cases grant <;> simp only [registration, Option.elim_none, Option.elim_some, bytes_field,
      show ∀ acc tag, encodeUInt32 acc 3 tag = number acc 3 tag.toUInt64 from fun _ _ => rfl, uint_field, ByteArray.data_empty, Array.toList_empty, List.nil_append, List.append_assoc, List.append_nil] <;> rfl
  unfold registration?; rw [fields]
  cases grant with
  | none => simp only [registration, Option.elim_none] at fits
            simp [Option.elim_none, blob_read (by omega : (keyBytes key).size < 2^64), blob_read (by omega : bytes.size < 2^64), scalar_end, key_read, build_read localBuild encoded (by omega : bytes.size < 2^64), decision_read]
  | some g =>
    have b4 := bytes_bound (encodeUInt32 acc2 3 (decisionTag d)) 4 (grantBytes g); dsimp only [acc2, acc1] at b4; simp only [registration, Option.elim_some] at fits
    have hg : (grantBytes g).size < 2^64 := by omega
    have nonempty : ¬ blob 4 (grantBytes g) = [] := by unfold blob; rw [digit _ (by decide)]; simp
    simp [Option.elim_some, blob_read (by omega : (keyBytes key).size < 2^64), blob_read (by omega : bytes.size < 2^64), scalar_read, key_read, build_read localBuild encoded (by omega : bytes.size < 2^64), decision_read, nonempty, blob_end hg, grant_read g hg]

/-- The native wire omits a delivery destination and sends the manifest
digest as bytes. This is a representation condition, not an approval check. -/
public def Representable : Observation → Prop
  | .registered _ build _ _ => Local build
  | .absent | .keyMismatch => True

private theorem echoed {input bytes : ByteArray} {tag limit : Nat}
    (fits : input.size ≤ maxRequestBytes)
    (small : (encodeBytes (echo input) tag bytes).size ≤ limit) :
    decodeAnswer limit input (encodeBytes (echo input) tag bytes) = outcome (blob tag bytes) := by
  have short : input.size < 2^64 := by unfold maxRequestBytes at fits; omega
  unfold decodeAnswer
  simp only [fits, small, and_self, guard, ite_true, pure, Option.bind_eq_bind, Option.bind]
  unfold echo; rw [bytes_field, bytes_field]
  simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append, blob_read short, ite_true]

private theorem empty_roundtrip {limit : Nat} {input payload : ByteArray} {result : Observation}
    {tag : Nat} (other : tag = 2 ∨ tag = 6) (fits : input.size ≤ maxRequestBytes) (bounded : payload.size ≤ limit)
    (eq : payload = encodeBytes (echo input) tag ByteArray.empty)
    (ok : (tag = 2 ∧ result = .absent) ∨ (tag = 6 ∧ result = .keyMismatch)) :
    decodeAnswer limit input payload = some result := by
  subst payload; rw [echoed fits bounded]; unfold outcome
  have mk : takeBlob 5 (blob tag ByteArray.empty) = none := by
    simp only [takeBlob, blob, Varint.read_digits, Option.bind_eq_bind, Option.bind, guard]
    rcases other with rfl | rfl <;> rfl
  rw [mk]
  rcases ok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [blob, digit _ (by decide : ((2 : Nat) <<< 3) + 2 < 128),
      digit _ (by decide : ByteArray.empty.size < 128)]; rfl
  · simp only [blob, digit _ (by decide : ((6 : Nat) <<< 3) + 2 < 128),
      digit _ (by decide : ByteArray.empty.size < 128)]; rfl

/-- Recover the exact generated outcome, including both uint64 fields,
optional expected path, decision, optional grant, operation, unbounded
decimal assignment and the explicitly present hold flag. -/
public theorem roundtrip {limit : Nat} {input : ByteArray} {result : Observation}
    (localResult : Representable result)
    (fits : input.size ≤ maxRequestBytes) (bounded : payload.size ≤ limit) (native : limit < 2^64)
    (encoded : observation (echo input) result a = .ok payload b) :
    decodeAnswer limit input payload = some result := by
  cases result with
  | absent => obtain ⟨rfl, _⟩ := EIO.pure_ok encoded; exact empty_roundtrip (.inl rfl) fits bounded rfl (.inl ⟨rfl, rfl⟩)
  | keyMismatch => obtain ⟨rfl, _⟩ := EIO.pure_ok encoded; exact empty_roundtrip (.inr rfl) fits bounded rfl (.inr ⟨rfl, rfl⟩)
  | registered key build decision grant =>
    unfold observation at encoded
    obtain ⟨bytes, _, built, sent⟩ := EIO.bind_ok encoded
    have eq : payload = encodeBytes (echo input) 5 (registration key bytes decision grant) := by
      cases grant <;> dsimp only at sent <;> obtain ⟨rfl, _⟩ := EIO.pure_ok sent <;>
        simp [registration, Hydra.Transport.Proto.fieldBytes, keyBytes, number, grantBytes]
    subst payload; rw [echoed fits bounded]
    have b5 := bytes_bound (echo input) 5 (registration key bytes decision grant)
    have fitsReg : (registration key bytes decision grant).size < 2^64 := by omega
    unfold outcome; rw [blob_end fitsReg]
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
    (old : Hydra.Protocol.AuthorityCall.Value ByteArray ByteArray) :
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
