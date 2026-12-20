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
public import HydraTransportLaws.Grpc.Reply
public import HydraTransportLaws.Grpc.Routes
public import HydraTransportLaws.Grpc.Unary
import HydraTransport.Grpc.Varint
import HydraTransportLaws.Grpc.Varint
import HydraTransportLaws.Proto.Size
import HydraTransportLaws.Proto.Strict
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
open Hydra.Transport.Grpc.Routes (Unique lookup registerUnaryList unique_registerUnary_list)
open Hydra.Transport.Proto

private theorem digit (n : Nat) (h : n < 128) : Varint.digits n.toUInt64 = [n.toUInt8] := by
  have low : n.toUInt64 < 128 := UInt64.lt_iff_toNat_lt.mpr (by change n % 2^64 < 128; omega)
  simp [Varint.digits, encodeVarint, low]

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
  have low : (tag <<< 3) + 2 < 128 := by rw [Nat.shiftLeft_eq]; omega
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
    simp at eq; omega
  cases result with
  | registered key =>
    refine ⟨bounded 2 (by decide) _ (key_size key), ?_⟩
    rw [receipt, suffix _ 2 (by decide) _ (key_size key), cancel, key_digits]
    have last := Varint.read_digits key.generation []
    rw [List.append_nil] at last
    simp [parseReceipt, Varint.read_digits, last]
  | conflict | exhausted | rejected =>
    unfold receipt
    refine ⟨bounded _ (by decide) _ (by decide), ?_⟩
    rw [suffix _ _ (by decide) _ (by decide), cancel]
    rfl

/-- All four native outcomes, with no bound on either key field beyond UInt64. -/
public theorem decodeReceipt_iff {input payload : ByteArray} {result : Result} :
    decodeReceipt input payload = some result ↔
      input.size ≤ maxRequestBytes ∧ payload = receipt (echo input) result := by
  constructor
  · intro accepted
    simp [decodeReceipt, guard, Option.bind_eq_some_iff] at accepted
    exact ⟨accepted.1, accepted.2.2.2⟩
  · rintro ⟨fits, rfl⟩
    obtain ⟨bound, read⟩ := parsed (echo input) result
    simp [decodeReceipt, fits, bound, read, guard, List.extract, List.take_of_length_le]

/-- One invocation selected by the pinned server lookup, after framing.
Pairing this invocation with a caller remains a transport assumption. -/
@[expose] public def Ran (scope : Scope) (service : Service) (path : String)
    (messages : Array ByteArray) (payload : ByteArray) (status : Grpc.Status) (a b : World) : Prop :=
  Hydra.Transport.Grpc.Routes.Ran (register scope service) path messages payload status a b

/-- Every route registered by `BuildIngress.register` (health, `Submit`, `Observe`) is distinct. -/
public theorem register_unique (scope : Scope) (service : Service) :
    Unique (register scope service) := by
  change ["/grpc.health.v1.Health/Check",
    "/hydra.adhoc.v1.BuildIngress/Submit",
    "/hydra.adhoc.v1.BuildIngress/Observe"].Nodup
  decide

/-- Registering `methodEntries` on `Server.empty` produces unique unary routes via `Routes.unique_registerUnary_list`. -/
public theorem register_empty_unique (scope : Scope) (service : Service) :
    Unique (registerUnaryList _root_.Grpc.Server.empty (methodEntries scope service)) := by
  have hnodup : ((methodEntries scope service).map fun e => s!"/{e.1}/{e.2.1}").Nodup := by
    change ["/hydra.adhoc.v1.BuildIngress/Submit", "/hydra.adhoc.v1.BuildIngress/Observe"].Nodup
    decide
  exact (unique_registerUnary_list (methodEntries scope service) hnodup).1

/-- Typed `UnaryHandlerSpec` capturing the decoded, scope-checked execution of `handle`. -/
public def ingressSpec (scope : Scope) (decode : Array Field → Except String α)
    (operation : Identity → α → IO β) (encode : ByteArray → β → IO ByteArray)
    (input : ByteArray) :
    UnaryHandlerSpec (Identity × α) ByteArray where
  decode := decodeRequest decode
  action := fun (id, command) => do
    if id.toScope == scope then
      Except.ok <$> (operation id command >>= encode (echo input))
    else
      return .error { code := .failedPrecondition, message := "different build ingress scope" }
  encode := id

variable {scope : Scope} {service : Service} {messages : Array ByteArray}
  {payload : ByteArray} {status : Grpc.Status} {a b : World}
  {decode : Array Field → Except String α} {operation : Identity → α → IO β}
  {encode : ByteArray → β → IO ByteArray}

/-- An OK invocation of `oneRequest (handle ...)` witnesses a bounded singleton input,
successful request decoding, scoped `Invoked`, and reply encoding via `UnaryHandlerSpec.handler_ok`. -/
public theorem handle_ok
    (ran : oneRequest (handle scope decode operation encode) messages a = .ok (payload, status) b)
    (good : status.code = .ok) :
    ∃ input id command result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest decode input = .ok (id, command) ∧
      Invoked scope operation id command result a mid ∧
      encode (echo input) result mid = .ok payload b := by
  obtain ⟨input, rfl, ok⟩ := oneRequest_ok ran good
  unfold handle at ok
  split at ok
  · rw [EIO.pure_eq] at ok; cases ok; cases good
  rename_i fits
  cases decoded : decodeRequest decode input with
  | error => rw [decoded] at ok; dsimp only at ok; rw [EIO.pure_eq] at ok; cases ok; cases good
  | ok pair =>
    obtain ⟨id, command⟩ := pair
    rw [decoded] at ok; dsimp only at ok
    split at ok
    case isFalse => rw [EIO.pure_eq] at ok; cases ok; cases good
    rename_i same
    have hspec : oneRequest (ingressSpec scope decode operation encode input).handler #[input] a =
        .ok (payload, status) b := by
      rw [oneRequest_singleton]
      simp only [UnaryHandlerSpec.handler, ingressSpec, decoded, same, ↓reduceIte,
        EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ _), EIO.toBaseIO_eq] at ok ⊢
      cases hact : (operation id command >>= encode (echo input)) a with
      | error e m => rw [hact] at ok; simp only at ok; rw [EIO.pure_eq] at ok; cases ok; cases good
      | ok r m =>
        rw [hact] at ok; simp only at ok; rw [EIO.pure_eq] at ok; cases ok
        have hok : (Except.ok (ε := Grpc.Status) <$> (operation id command >>= encode (echo input))) a =
            .ok (.ok payload) b := by
          rw [map_eq_pure_bind, EIO.bind_of_ok _ hact]; exact EIO.pure_eq _ _
        rw [hok]; exact EIO.pure_eq _ _
    obtain ⟨input', ⟨id', command'⟩, reply', hsingle, hdec', hact', rfl, _⟩ :=
      UnaryHandlerSpec.handler_ok hspec good
    obtain rfl : input = input' := (List.cons.inj (Array.mk.inj hsingle)).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (decoded.symm.trans hdec'))
    simp only [ingressSpec, same, ↓reduceIte, map_eq_pure_bind] at hact'
    obtain ⟨r', mid', hact'', hpure⟩ := EIO.bind_ok hact'
    obtain ⟨hok, rfl⟩ := EIO.pure_ok hpure
    cases hok
    obtain ⟨result, mid, invoked, encoded⟩ := EIO.bind_ok hact''
    exact ⟨input, id, command, result, mid, rfl, Nat.le_of_not_gt fits, decoded,
      ⟨eq_of_beq same, invoked⟩, encoded⟩

/-- Any invocation of `oneRequest (handle ...)` either returns `.ok` or an empty body with non-OK status. -/
public theorem handle_status {input : ByteArray}
    (got : oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, status) b) :
    status = Grpc.Status.ok ∨ ((status.code != .ok) = true ∧ payload = ByteArray.empty) := by
  rw [oneRequest_singleton] at got
  unfold handle at got
  split at got
  · rw [EIO.pure_eq] at got; cases got; exact .inr ⟨rfl, rfl⟩
  cases parsed : decodeRequest decode input with
  | error => rw [parsed] at got; dsimp only at got; rw [EIO.pure_eq] at got; cases got; exact .inr ⟨rfl, rfl⟩
  | ok pair =>
    rw [parsed] at got; dsimp only at got
    split at got
    case isFalse => rw [EIO.pure_eq] at got; cases got; exact .inr ⟨rfl, rfl⟩
    obtain ⟨result, _, _, rest⟩ := EIO.bind_ok got
    cases result <;> dsimp only at rest <;> rw [EIO.pure_eq] at rest <;> cases rest
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl rfl

/-- An admitted, scoped `operation` followed by `encode` reduces `oneRequest (handle ...)` to `.ok`. -/
public theorem handle_answered {input : ByteArray} {id : Identity} {command : α} {result : β}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest decode input = .ok (id, command))
    (called : Invoked scope operation id command result a b)
    (encoded : encode (echo input) result b = .ok payload b) :
    oneRequest (handle scope decode operation encode) #[input] a = .ok (payload, Grpc.Status.ok) b := by
  rw [oneRequest_singleton]
  unfold handle
  simp only [ite_eq_right (Nat.not_lt.mpr fits), parsed, called.1, beq_self_eq_true, ite_true]
  refine EIO.bind_ok_iff.mpr ⟨.ok payload, b, ?_, EIO.pure_eq _ b⟩
  have ok : (operation id command >>= encode (echo input)) a = .ok payload b :=
    EIO.bind_ok_iff.mpr ⟨result, b, called.2, encoded⟩
  erw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_ok.mpr ok]

/-- Failure of `operation >>= encode` produces `.unavailable` from `oneRequest (handle ...)`. -/
public theorem handle_unavailable {input : ByteArray} {id : Identity} {command : α} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest decode input = .ok (id, command)) (same : id.toScope = scope)
    (failed : (operation id command >>= encode (echo input)) a = .error e b) :
    oneRequest (handle scope decode operation encode) #[input] a =
      .ok (ByteArray.empty, .unavailable "build ingress operation unconfirmed") b := by
  rw [oneRequest_singleton]
  unfold handle
  simp only [ite_eq_right (Nat.not_lt.mpr fits), parsed, same, beq_self_eq_true, ite_true]
  refine EIO.bind_ok_iff.mpr ⟨.error e, b, ?_, EIO.pure_eq _ b⟩
  erw [EIO.lift_BaseIO_eq, EIO.toBaseIO_eq_error.mpr failed]

public theorem submit_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b ↔
      oneRequest (handle scope submission service.submit encodeReceipt) messages a =
        .ok (payload, status) b :=
  Hydra.Transport.Grpc.Routes.Ran.of_unique (register_unique scope service)
    (service := "hydra.adhoc.v1.BuildIngress") (method := "Submit") (by
      simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary,
        _root_.Grpc.Server.registerClientStream])

public theorem observe_route :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b ↔
      oneRequest (handle scope query service.observe observation) messages a =
        .ok (payload, status) b :=
  Hydra.Transport.Grpc.Routes.Ran.of_unique (register_unique scope service)
    (service := "hydra.adhoc.v1.BuildIngress") (method := "Observe") (by
      simp [register, methodEntries, Hydra.Transport.Grpc.registerUnary,
        _root_.Grpc.Server.registerClientStream])

/-- The echo is the original request including optional field presence,
even for a refusal. A receipt does not report execution or delivery. -/
public theorem submit_ok
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input id build result, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b ∧ payload = receipt (echo input) result := by
  obtain ⟨input, id, build, result, _, single, fits, parsed, called, encoded⟩ :=
    handle_ok (submit_route.mp ran) good
  unfold encodeReceipt at encoded
  rw [EIO.pure_eq] at encoded
  cases encoded
  exact ⟨input, id, build, result, single, fits, parsed, called, rfl⟩

/-- The application read and encoding are separate effects. This states
the exact encoder action. Lossless decoding requires a supported local build. -/
public theorem observe_ok
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages payload status a b)
    (good : status.code = .ok) :
    ∃ input id expected result mid, messages = #[input] ∧ input.size ≤ maxRequestBytes ∧
      decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected result a mid ∧
      observation (echo input) result mid = .ok payload b :=
  handle_ok (observe_route.mp ran) good

/-- A failed authoritative read cannot return an absence marker. -/
public theorem observe_failed {input : ByteArray} {id : Identity} {expected : Option Key} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest query input = .ok (id, expected)) (same : id.toScope = scope)
    (failed : service.observe id expected a = .error e b) :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input] ByteArray.empty
      (.unavailable "build ingress operation unconfirmed") a b :=
  observe_route.mpr (handle_unavailable fits parsed same (EIO.bind_error_iff.mpr (.inl failed)))

/-- An exception leaves registration unconfirmed, even after possible effects. -/
public theorem submit_failed {input : ByteArray} {id : Identity} {build : Build} {e : IO.Error}
    (fits : input.size ≤ maxRequestBytes)
    (parsed : decodeRequest submission input = .ok (id, build)) (same : id.toScope = scope)
    (failed : service.submit id build a = .error e b) :
    Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input] ByteArray.empty
      (.unavailable "build ingress operation unconfirmed") a b :=
  submit_route.mpr (handle_unavailable fits parsed same (EIO.bind_error_iff.mpr (.inl failed)))

/-- The retained input and response bytes name one scoped Submit result.
No claim is made here about persistence or who may use the scope. -/
public def Returned (scope : Scope) (service : Service) (a b : World)
    (result : Result) (input payload : ByteArray) : Prop :=
  payload = receipt (echo input) result ∧
    ∃ id build, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build result a b

/-- Pair the retained request with the first message of this invocation,
and its returned bytes and status with the checked native response. The
service forces a singleton input and the caller recovers the exact result.
The network must supply the pairing, even when two attempts send equal bytes. -/
public theorem submit_received {input : ByteArray} {limit : Nat} {response : H2.Response}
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
public theorem accepted_result {input : ByteArray} {reply : Grpc.CallResult} {result : Result}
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
  have := Size.varint_grows ByteArray.empty (((n <<< 3) + 2).toUInt64)
  omega

private theorem string_bound (acc : ByteArray) (n : Nat) (s : String) :
    acc.size + s.toUTF8.size < (encodeString acc n s).size :=
  bytes_bound acc n s.toUTF8

private theorem blob_read {tag : Nat} {b : ByteArray} {rest : Bytes} (fits : b.size < 2^64) :
    takeBlob tag (blob tag b ++ rest) = some (b, rest) := by
  have same : b.size.toUInt64.toNat = b.size := Nat.mod_eq_of_lt fits
  simp [takeBlob, blob, Varint.read_digits, guard, same]

private theorem blob_end {tag : Nat} {b : ByteArray} (fits : b.size < 2^64) :
    takeBlob tag (blob tag b) = some (b, []) := by
  simpa only [List.append_nil] using blob_read (tag := tag) (rest := []) fits

private theorem scalar_read (tag value : UInt64) (rest : Bytes) :
    takeScalar tag (scalar tag value ++ rest) = some (value, rest) := by
  simp [takeScalar, scalar, Varint.read_digits, guard]

private theorem scalar_end (tag value : UInt64) :
    takeScalar tag (scalar tag value) = some (value, []) := by
  simpa only [List.append_nil] using scalar_read tag value []

private theorem key_read (key : Key) : key? (keyBytes key) = some key := by
  change key? (number (number ByteArray.empty 1 key.request) 2 key.generation) = _
  unfold key?
  rw [uint_field, uint_field]
  change (do
    let (request, tail) ← takeScalar 8 (scalar 8 key.request ++ scalar 16 key.generation)
    let (generation, []) ← takeScalar 16 tail | none
    return (⟨request, generation⟩ : Key)) = _
  simp [scalar_read, scalar_end]

private theorem string_field (acc : ByteArray) (n : Nat) (s : String) :
    (encodeString acc n s).data.toList = acc.data.toList ++ blob n s.toUTF8 :=
  bytes_field _ _ _

private theorem text_read {tag : Nat} {s : String} {rest : Bytes} (fits : s.toUTF8.size < 2^64) :
    takeText tag (blob tag s.toUTF8 ++ rest) = some (s, rest) := by
  unfold takeText
  rw [blob_read fits]
  simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

private theorem text_end {tag : Nat} {s : String} (fits : s.toUTF8.size < 2^64) :
    takeText tag (blob tag s.toUTF8) = some (s, []) := by
  simpa only [List.append_nil] using text_read (tag := tag) (rest := []) fits

private theorem no_path (policy : String) :
    takeText 6 (blob 7 policy.toUTF8) = none := by
  simp only [takeText, takeBlob, blob, Varint.read_digits, Option.bind_eq_bind, Option.bind, guard]
  rfl

/-- Only the local build shape survives encoding. Normalize the digest
via the same byte sequence used by the service. -/
public def Local (build : Build) : Prop :=
  build.destination = none ∧ ∃ digest, Hydra.Hex.decode build.inputManifestSha256 = some digest ∧
    Hydra.Hex.encode digest = build.inputManifestSha256

private theorem build_read {build : Build} {bytes : ByteArray}
    (localBuild : Local build) (encoded : buildBytes build a = .ok bytes b)
    (fits : bytes.size < 2^64) : build? bytes = some build := by
  obtain ⟨dest, digest, parsed, canonical⟩ := localBuild
  unfold buildBytes at encoded
  rw [parsed] at encoded; dsimp only at encoded
  rw [EIO.pure_eq] at encoded; cases encoded
  have b1 := string_bound ByteArray.empty 1 build.source
  have b2 := bytes_bound (encodeString ByteArray.empty 1 build.source) 2 digest
  have b3 := string_bound (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir
  have b4 := string_bound (encodeString (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir) 4 build.derivationPath
  have b5 := string_bound (encodeString (encodeString (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir) 4 build.derivationPath) 5 build.outputName
  cases present : build.expectedPath with
  | none =>
    simp only [present, Option.elim_none] at fits
    have b7 := string_bound (encodeString (encodeString (encodeString (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir) 4 build.derivationPath) 5 build.outputName) 7 build.policy
    simp (disch := omega) only [Option.elim_none, build?, string_field, bytes_field,
      ByteArray.data_empty, Array.toList_empty, List.nil_append, List.append_assoc,
      text_read, blob_read, text_end, no_path, Option.bind_eq_bind, Option.bind, pure, canonical]
    exact congrArg₂ (fun path dst => some { build with expectedPath := path, destination := dst })
      present.symm dest.symm
  | some p =>
    simp only [present, Option.elim_some] at fits
    have b6 := string_bound (encodeString (encodeString (encodeString (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir) 4 build.derivationPath) 5 build.outputName) 6 p
    have b7 := string_bound (encodeString (encodeString (encodeString (encodeString (encodeBytes (encodeString ByteArray.empty 1 build.source) 2 digest) 3 build.storeDir) 4 build.derivationPath) 5 build.outputName) 6 p) 7 build.policy
    simp (disch := omega) only [Option.elim_some, build?, string_field, bytes_field,
      ByteArray.data_empty, Array.toList_empty, List.nil_append, List.append_assoc,
      text_read, blob_read, text_end, Option.bind_eq_bind, Option.bind, pure, canonical]
    exact congrArg₂ (fun path dst => some { build with expectedPath := path, destination := dst })
      present.symm dest.symm

private def grantBytes (g : Grant) : ByteArray :=
  encodeBool (encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment))
    3 g.chargeHeld

private theorem uint32_bound (acc : ByteArray) (n : Nat) (v : UInt32) :
    acc.size < (encodeUInt32 acc n v).size := by
  unfold encodeUInt32
  have := Size.varint_grows (encodeKey acc n .varint) v.toUInt64
  have := Size.varint_grows acc ((n <<< 3 + WireType.varint.toNat).toUInt64)
  unfold encodeKey at *
  omega

private theorem grant_read (g : Grant) (fits : (grantBytes g).size < 2^64) :
    grant? (grantBytes g) = some g := by
  have b2 := string_bound (number ByteArray.empty 1 g.operation) 2 (toString g.assignment)
  have b3 := uint32_bound (encodeString (number ByteArray.empty 1 g.operation) 2 (toString g.assignment))
    3 (if g.chargeHeld then 1 else 0)
  change _ < (encodeBool _ _ _).size at b3
  have short : (toString g.assignment).toUTF8.size < 2^64 := by
    unfold grantBytes at fits; omega
  have fields : (grantBytes g).data.toList =
      scalar 8 g.operation ++ (blob 2 (toString g.assignment).toUTF8 ++
        scalar 24 (if g.chargeHeld then 1 else 0)) := by
    unfold grantBytes encodeBool encodeUInt32
    change (number _ 3 _).data.toList = _
    rw [uint_field, string_field, uint_field]
    simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append, List.append_assoc]
    cases g.chargeHeld <;> rfl
  have short : (toString g.assignment).toUTF8.size < 2^64 := by omega
  unfold grant?
  rw [fields]
  simp only [scalar_read, text_read short, scalar_end, Option.bind_eq_bind, Option.bind]
  simp only [Strict.canonicalNat, Nat.toString_eq_repr, Nat.toNat?_repr, beq_self_eq_true,
    ite_true, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, guard]
  cases g with
  | mk op n held => cases held <;> rfl

private theorem decision_read (d : Hydra.Completion.Observation) :
    decision? (decisionTag d).toUInt64 = some d := by
  cases d with
  | terminal outcome => cases outcome <;> rfl
  | _ => rfl

private def registration (key : Key) (build : ByteArray) (d : Hydra.Completion.Observation)
    (grant : Option Grant) : ByteArray :=
  let fields := encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 build
  let fields := encodeUInt32 fields 3 (decisionTag d)
  grant.elim fields fun g => encodeBytes fields 4 (grantBytes g)

private theorem registration_read {build : Build} {bytes : ByteArray}
    (localBuild : Local build) (encoded : buildBytes build a = .ok bytes b)
    (key : Key) (d : Hydra.Completion.Observation) (grant : Option Grant)
    (fits : (registration key bytes d grant).size < 2^64) :
    registration? (registration key bytes d grant) = some (.registered key build d grant) := by
  have b1 := bytes_bound ByteArray.empty 1 (keyBytes key)
  have b2 := bytes_bound (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 bytes
  have b3 := uint32_bound (encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 bytes) 3 (decisionTag d)
  have fields : (registration key bytes d grant).data.toList =
      blob 1 (keyBytes key) ++ (blob 2 bytes ++
        (scalar 24 (decisionTag d).toUInt64 ++ grant.elim [] (fun g => blob 4 (grantBytes g)))) := by
    cases grant <;>
      simp only [registration, Option.elim_none, Option.elim_some, bytes_field,
        show ∀ acc tag, encodeUInt32 acc 3 tag = number acc 3 tag.toUInt64 from fun _ _ => rfl,
        uint_field, ByteArray.data_empty, Array.toList_empty, List.nil_append, List.append_assoc,
        List.append_nil] <;> rfl
  unfold registration?
  rw [fields]
  cases grant with
  | none =>
    simp only [registration, Option.elim_none] at fits
    have hk : (keyBytes key).size < 2^64 := by omega
    have hb : bytes.size < 2^64 := by omega
    simp [Option.elim_none, blob_read hk, blob_read hb, scalar_end, key_read,
      build_read localBuild encoded hb, decision_read]
  | some g =>
    have b4 := bytes_bound (encodeUInt32 (encodeBytes (encodeBytes ByteArray.empty 1 (keyBytes key)) 2 bytes) 3 (decisionTag d)) 4 (grantBytes g)
    simp only [registration, Option.elim_some] at fits
    have hk : (keyBytes key).size < 2^64 := by omega
    have hb : bytes.size < 2^64 := by omega
    have hg : (grantBytes g).size < 2^64 := by omega
    have nonempty : ¬ blob 4 (grantBytes g) = [] := by
      unfold blob; rw [digit _ (by decide)]; simp
    simp [Option.elim_some, blob_read hk, blob_read hb, scalar_read, key_read,
      build_read localBuild encoded hb, decision_read, nonempty, blob_end hg, grant_read g hg]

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
  unfold echo
  rw [bytes_field, bytes_field]
  simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append, blob_read short, ite_true]

private theorem marker (tag : Nat) (other : tag = 2 ∨ tag = 6) :
    takeBlob 5 (blob tag ByteArray.empty) = none := by
  simp only [takeBlob, blob, Varint.read_digits, Option.bind_eq_bind, Option.bind, guard]
  rcases other with rfl | rfl <;> rfl

/-- Recover the exact generated outcome, including both uint64 fields,
optional expected path, decision, optional grant, operation, unbounded
decimal assignment and the explicitly present hold flag. -/
public theorem roundtrip {limit : Nat} {input : ByteArray} {result : Observation}
    (localResult : Representable result)
    (fits : input.size ≤ maxRequestBytes) (bounded : payload.size ≤ limit) (native : limit < 2^64)
    (encoded : observation (echo input) result a = .ok payload b) :
    decodeAnswer limit input payload = some result := by
  cases result with
  | absent =>
    unfold observation at encoded; dsimp only at encoded
    rw [EIO.pure_eq] at encoded; cases encoded
    rw [echoed fits bounded]; unfold outcome
    rw [marker 2 (.inl rfl)]
    simp only [blob, digit _ (by decide : ((2 : Nat) <<< 3) + 2 < 128),
      digit _ (by decide : ByteArray.empty.size < 128)]
    rfl
  | keyMismatch =>
    unfold observation at encoded; dsimp only at encoded
    rw [EIO.pure_eq] at encoded; cases encoded
    rw [echoed fits bounded]; unfold outcome
    rw [marker 6 (.inr rfl)]
    simp only [blob, digit _ (by decide : ((6 : Nat) <<< 3) + 2 < 128),
      digit _ (by decide : ByteArray.empty.size < 128)]
    rfl
  | registered key build decision grant =>
    unfold observation at encoded
    obtain ⟨bytes, _, built, sent⟩ := EIO.bind_ok encoded
    have eq : payload = encodeBytes (echo input) 5 (registration key bytes decision grant) := by
      cases grant <;> dsimp only at sent <;> rw [EIO.pure_eq] at sent <;> cases sent <;>
        simp [registration, Hydra.Transport.Proto.fieldBytes, keyBytes, number, grantBytes]
    subst payload
    rw [echoed fits bounded]
    have b5 := bytes_bound (echo input) 5 (registration key bytes decision grant)
    have fitsReg : (registration key bytes decision grant).size < 2^64 := by omega
    unfold outcome
    rw [blob_end fitsReg]
    exact registration_read localResult built key decision grant fitsReg

/-- Distinct builds with the same local fields but different destinations
give identical encoder actions. No decoder can recover both. -/
public theorem destination_erased (input : ByteArray) (key : Key) (build : Build)
    (path : String) (decision : Hydra.Completion.Observation) (grant : Option Grant) :
    let localOnly := Observation.registered key { build with destination := none } decision grant
    let remote := Observation.registered key { build with destination := some path } decision grant
    localOnly ≠ remote ∧ observation (echo input) localOnly = observation (echo input) remote := by
  refine ⟨?_, rfl⟩
  intro eq
  cases eq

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
  have localResult := supported _ _ _ _ decoded invoked
  have called : Returned scope service a mid limit result input reply.message :=
    ⟨roundtrip localResult fits bounded native encoded, id, expected, decoded, invoked⟩
  exact ⟨rfl, result, mid, called, (unaryResult_answered _ _ _ received good).mpr called⟩

end Observe

end Hydra.Controller.BuildIngress.Native
