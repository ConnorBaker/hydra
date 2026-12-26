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

private theorem fieldUInt64?_cons_match_enc (num : Nat) (v : UInt64) (rest : List Field) :
    Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
      ⟨⟨num, .varint, encodeVarint ByteArray.empty v⟩ :: rest⟩ num = some v := by
  have hb : (num == num && WireType.varint == WireType.varint) = true := by simp; decide
  have hd : decodeVarint (Bytes.Slice.ofByteArray (encodeVarint ByteArray.empty v)) 0 =
      .ok (v, (encodeVarint ByteArray.empty v).size) := by
    simpa using Hydra.Transport.Proto.WireRoundtrip.decodeVarint_encodeVarint_empty v
  unfold Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
  rw [← Array.forIn_toList, List.forIn_cons]
  simp only [hb, ↓reduceIte, hd, bind, pure, Id.run]

private theorem fieldUInt64?_cons_skip_num (f : Field) (rest : List Field) (num : Nat)
    (hne : f.number ≠ num) :
    Hydra.Transport.Proto.ProtoSchema.fieldUInt64? ⟨f :: rest⟩ num =
      Hydra.Transport.Proto.ProtoSchema.fieldUInt64? ⟨rest⟩ num := by
  have hb : (f.number == num && f.wireType == WireType.varint) = false := by
    simp [beq_false_of_ne hne]
  unfold Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
  rw [← Array.forIn_toList, ← Array.forIn_toList, List.forIn_cons]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, bind, pure, Id.run]

private theorem checkShapeList_ok (expected : Array Hydra.Transport.Proto.Strict.FieldKind)
    (xs : List Field) (seen : Array Nat)
    (hnd : (xs.map Field.number).Nodup)
    (hnot : ∀ f ∈ xs, f.number ∉ seen)
    (hprops : ∀ f ∈ xs, 0 < f.number ∧ ∃ k, expected[f.number - 1]? = some k ∧
      f.wireType = k.wireType ∧ (k = .text → (String.fromUTF8? f.payload).isSome = true)) :
    checkShapeList expected seen xs = some () := by
  induction xs generalizing seen with
  | nil => rfl
  | cons f rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hpos, k, hslot, hwt, hutf⟩ := hprops f (List.mem_cons_self ..)
    have hns : f.number ∉ seen := hnot f (List.mem_cons_self ..)
    have hcontains : seen.contains f.number = false := by
      rw [Bool.eq_false_iff]; intro h
      have hmem : f.number ∈ seen := by
        rw [Array.contains_eq_any_beq, Array.any_eq_true] at h
        obtain ⟨i, hi, heq⟩ := h
        exact (beq_iff_eq.mp heq) ▸ Array.getElem_mem hi
      exact hns hmem
    have hwtb : (f.wireType == k.wireType) = true := by rw [hwt]; cases k.wireType <;> decide
    have htail := ih (seen.push f.number) hnd.2
      (fun g hg hmem => by
        rcases Array.mem_push.mp hmem with h1 | h2
        · exact hnot g (List.mem_cons_of_mem f hg) h1
        · exact hnd.1 (h2 ▸ List.mem_map.mpr ⟨g, hg, rfl⟩))
      (fun g hg => hprops g (List.mem_cons_of_mem f hg))
    unfold checkShapeList
    simp only [hpos, decide_true, hcontains, Bool.not_false, Bool.and_self, guard, ite_true,
      hslot, hwtb, Bind.bind, Option.bind]
    cases hk : k <;> simp_all
    all_goals intro h; exact absurd h (by decide)

private theorem checkShape_ok {expected : Array Hydra.Transport.Proto.Strict.FieldKind}
    {s : Hydra.Transport.Proto.ProtoSchema.ProtoSchema}
    {vs : Hydra.Transport.Proto.ProtoSchema.HValues s}
    (hv : Hydra.Transport.Proto.ProtoSchema.ValidFieldNums s)
    (hspec : Hydra.Transport.Proto.ProtoSchema.StrictSpecOk expected s)
    (hfits : Hydra.Transport.Proto.ProtoSchema.Fits64Schema s vs) :
    checkShape (Hydra.Transport.Proto.ProtoSchema.encodeSchema s vs) expected =
      some (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray := by
  have hdec := Hydra.Transport.Proto.ProtoSchema.decodeFields_encodeSchema s vs hv.1 hfits
  have hspec_mem : ∀ (t : Hydra.Transport.Proto.ProtoSchema.ProtoSchema)
      (vt : Hydra.Transport.Proto.ProtoSchema.HValues t) (fld : Field),
      fld ∈ Hydra.Transport.Proto.ProtoSchema.rawFields t vt →
      ∃ g ∈ t, fld.number = g.num ∧ fld.wireType = g.kind.wireType ∧
        (g.kind = .text → (String.fromUTF8? fld.payload).isSome = true) := by
    intro t vt fld h
    induction t with
    | nil => cases h
    | cons a as iha =>
      rcases vt with ⟨va, vas⟩
      change fld ∈ (if Hydra.Transport.Proto.ProtoSchema.shouldEmit a va then _ :: _ else _) at h
      split at h
      · rcases List.mem_cons.mp h with rfl | ht
        · refine ⟨a, List.mem_cons_self .., rfl, rfl, fun htext => ?_⟩
          rcases a with ⟨num, kind, ed⟩
          dsimp only at htext; subst htext
          simp only [Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
            Hydra.Transport.Proto.WireRoundtrip.fromUTF8?_toUTF8, Option.isSome_some]
        · obtain ⟨g, hg, he⟩ := iha vas ht; exact ⟨g, List.mem_cons_of_mem a hg, he⟩
      · obtain ⟨g, hg, he⟩ := iha vas h; exact ⟨g, List.mem_cons_of_mem a hg, he⟩
  have hnodup : ((Hydra.Transport.Proto.ProtoSchema.rawFields s vs).map Field.number).Nodup := by
    clear hdec hspec hfits
    induction s with
    | nil => exact List.Pairwise.nil
    | cons f fs ih =>
      rcases vs with ⟨v, vs⟩
      have hp := hv.2; rw [List.map_cons, List.pairwise_cons] at hp
      have hfs : Hydra.Transport.Proto.ProtoSchema.ValidFieldNums fs :=
        ⟨fun g hg => hv.1 g (List.mem_cons_of_mem f hg), hp.2⟩
      change ((if Hydra.Transport.Proto.ProtoSchema.shouldEmit f v then _ :: _ else _).map _).Nodup
      split
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hfs⟩
        obtain ⟨fld, hfm, hfeq⟩ := List.mem_map.mp hmem
        obtain ⟨g, hg, hgn, _⟩ := hspec_mem fs vs fld hfm
        exact hp.1 g.num (List.mem_map.mpr ⟨g, hg, rfl⟩) (hfeq.symm.trans hgn)
      · exact ih hfs
  have hprops : ∀ f ∈ Hydra.Transport.Proto.ProtoSchema.rawFields s vs,
      0 < f.number ∧ ∃ k, expected[f.number - 1]? = some k ∧
        f.wireType = k.wireType ∧ (k = .text → (String.fromUTF8? f.payload).isSome = true) := by
    intro f hf
    obtain ⟨g, hg, hnum, hwt, hutf⟩ := hspec_mem s vs f hf
    refine ⟨hnum ▸ (hv.1 g hg).1, g.kind.toStrict, hnum ▸ hspec g hg, ?_, ?_⟩
    · rw [hwt]; cases g.kind <;> rfl
    · intro htext
      cases hgk : g.kind with
      | text => exact hutf hgk
      | uint32 | uint64 | bool | bytes | nonEmptyMessage =>
        simp [Hydra.Transport.Proto.ProtoSchema.ScalarKind.toStrict, hgk] at htext
  have hloop := checkShapeList_ok expected (Hydra.Transport.Proto.ProtoSchema.rawFields s vs) #[]
    hnodup (by simp) hprops
  unfold checkShape
  rw [hdec]
  simp only [Bind.bind, Option.bind, Except.toOption, hloop, pure]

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
  have hchk := checkShape_ok (expected := #[.uint64, .uint64]) (s := s) (vs := vs)
    (by decide) (by decide) ⟨trivial, trivial, trivial⟩
  have hdec := Hydra.Transport.Proto.ProtoSchema.decodeFields_encodeSchema s vs (by decide)
    ⟨trivial, trivial, trivial⟩
  unfold key? WireKey.decode Hydra.Transport.Proto.ProtoSchema.MessageIso.decode
  rw [henc, hchk, hdec]
  dsimp only [Bind.bind, Option.bind, Except.toOption, bind, Except.bind, pure, Except.pure]
  have h1 : Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
      (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1 = some key.request := by
    simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload, Bool.true_or, ↓reduceIte]
    exact fieldUInt64?_cons_match_enc 1 key.request _
  have h2 : Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
      (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 = some key.generation := by
    simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload, Bool.true_or, ↓reduceIte]
    rw [fieldUInt64?_cons_skip_num _ _ 2 (by simp)]
    exact fieldUInt64?_cons_match_enc 2 key.generation _
  simp only [WireKey.schema, WireKey.iso, Hydra.Transport.Proto.ProtoSchema.projectSchema,
    Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField, h1, h2, Option.getD_some, discard]
  cases key; rfl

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
    have hchk := checkShape_ok (expected := #[.text, .bytes, .text, .text, .text, .text, .text])
      (s := s) (vs := vs) (by decide) (by decide) hfits
    have hdec := Hydra.Transport.Proto.ProtoSchema.decodeFields_encodeSchema s vs (by decide) hfits
    unfold build? WireBuild.decode Hydra.Transport.Proto.ProtoSchema.MessageIso.decode
    rw [hchk, hdec]
    dsimp only [Bind.bind, Option.bind, Except.toOption, bind, Except.bind, pure, Except.pure]
    have h1 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1 = some build.source := by
      simpa only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte] using Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 1 build.source rfl rfl rfl
    have h2 : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 = some digest := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 2 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 2 rfl rfl
    have h3 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3 = some build.storeDir := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 3 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 3 build.storeDir rfl rfl rfl
    have h4 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 4 = some build.derivationPath := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 4 build.derivationPath rfl rfl rfl
    have h5 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 5 = some build.outputName := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 5 build.outputName rfl rfl rfl
    have h6 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 6 = none := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_nil 6
    have h7 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 7 = some build.policy := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 7 build.policy rfl rfl rfl
    simp only [WireBuild.schema, WireBuild.iso, Hydra.Transport.Proto.ProtoSchema.projectSchema,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField, h1, h2, h3, h4, h5, h6, h7,
      Option.getD_some, canonical]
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
    have hchk := checkShape_ok (expected := #[.text, .bytes, .text, .text, .text, .text, .text])
      (s := s) (vs := vs) (by decide) (by decide) hfits
    have hdec := Hydra.Transport.Proto.ProtoSchema.decodeFields_encodeSchema s vs (by decide) hfits
    unfold build? WireBuild.decode Hydra.Transport.Proto.ProtoSchema.MessageIso.decode
    rw [hchk, hdec]
    dsimp only [Bind.bind, Option.bind, Except.toOption, bind, Except.bind, pure, Except.pure]
    have h1 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1 = some build.source := by
      simpa only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte] using Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 1 build.source rfl rfl rfl
    have h2 : fieldBytes? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 = some digest := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_skip _ _ 2 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldBytes?_cons_match _ _ 2 rfl rfl
    have h3 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3 = some build.storeDir := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 3 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 3 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 3 build.storeDir rfl rfl rfl
    have h4 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 4 = some build.derivationPath := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 4 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 4 build.derivationPath rfl rfl rfl
    have h5 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 5 = some build.outputName := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 5 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 5 build.outputName rfl rfl rfl
    have h6 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 6 = some p := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 6 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 6 p rfl rfl rfl
    have h7 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 7 = some build.policy := by
      simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields, Hydra.Transport.Proto.ProtoSchema.shouldEmit,
        Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType, Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload,
        Bool.true_or, ↓reduceIte]
      rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp)),
          Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 7 (.inl (by simp))]
      exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 7 build.policy rfl rfl rfl
    simp only [WireBuild.schema, WireBuild.iso, Hydra.Transport.Proto.ProtoSchema.projectSchema,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField, h1, h2, h3, h4, h5, h6, h7,
      Option.getD_some, canonical]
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
  have hchk := checkShape_ok (expected := #[.uint64, .text, .uint32]) (s := s) (vs := vs)
    (by decide) (by decide) hfits
  have hdec := Hydra.Transport.Proto.ProtoSchema.decodeFields_encodeSchema s vs (by decide) hfits
  unfold grant? WireGrant.decode Hydra.Transport.Proto.ProtoSchema.MessageIso.decode
  rw [hchk, hdec]
  dsimp only [Bind.bind, Option.bind, Except.toOption, bind, Except.bind, pure, Except.pure]
  have h1 : Hydra.Transport.Proto.ProtoSchema.fieldUInt64?
      (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 1 = some g.operation := by
    simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload, Bool.true_or, ↓reduceIte]
    exact fieldUInt64?_cons_match_enc 1 g.operation _
  have h2 : fieldString? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 2 =
      some (toString g.assignment) := by
    simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload, Bool.true_or, ↓reduceIte]
    rw [Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_skip _ _ 2 (.inl (by simp))]
    exact Hydra.Transport.Proto.WireRoundtrip.fieldString?_cons_match_utf8 _ _ 2 _ rfl rfl rfl
  have h3 : fieldUInt32? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3 =
      some (if g.chargeHeld then 1 else 0) := by
    simp only [s, vs, Hydra.Transport.Proto.ProtoSchema.rawFields,
      Hydra.Transport.Proto.ProtoSchema.shouldEmit,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.wireType,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.fieldPayload, Bool.true_or, ↓reduceIte]
    rw [Hydra.Transport.Proto.WireRoundtrip.fieldUInt32?_cons_skip _ _ 3 (.inl (by simp)),
      Hydra.Transport.Proto.WireRoundtrip.fieldUInt32?_cons_skip _ _ 3 (.inl (by simp))]
    exact Hydra.Transport.Proto.WireRoundtrip.fieldUInt32?_cons_match_encoded _ _ 3 _ rfl rfl rfl
  have hheld : (fieldUInt32? (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray 3).all (· ≤ 1) = true := by
    rw [h3]; cases g.chargeHeld <;> decide
  have hproj : Hydra.Transport.Proto.ProtoSchema.projectSchema
      (Hydra.Transport.Proto.ProtoSchema.rawFields s vs).toArray WireGrant.schema =
      (g.operation, toString g.assignment, g.chargeHeld, ()) := by
    simp only [WireGrant.schema, Hydra.Transport.Proto.ProtoSchema.projectSchema,
      Hydra.Transport.Proto.ProtoSchema.ScalarKind.lookupField, h1, h2, h3,
      Option.map_some, Option.getD_some]
    cases g.chargeHeld <;> rfl
  simp only [hheld, guard, ite_true, hproj, WireGrant.iso, Strict.canonicalNat,
    Nat.toString_eq_repr, Nat.toNat?_repr, beq_self_eq_true, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]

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
