module

public import Grpc.Client
public import HydraCompletionApi.Completion
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueLaws.BuildIngress
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraQueueRpc.BuildIngress
public import HydraQueueRpc.BuildIngress.Correlation
public import HydraQueueRpc.BuildIngress.Receive
public import HydraQueueRpcLaws.BuildIngress
public import HydraQueueRpcLaws.BuildIngress.Default
public import HydraQueueRpcLaws.BuildIngress.Grpc
public import HydraQueueRpcLaws.BuildIngress.Served
public import HydraSystemLaws.Queue.BuildIngress.Binding
public import HydraTransport.Grpc.Gzip
public import HydraTransport.Grpc.Replay
public import HydraTransportLaws.Grpc.Gzip
public import HydraTransportLaws.Grpc.Unary
import all HydraQueue.DurableQueue.RequestRange
import all HydraQueueRpc.BuildIngress.Correlation
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpcLaws.BuildIngress.Default
import all HydraQueueRpcLaws.BuildIngress.Grpc
import all HydraQueueRpcLaws.BuildIngress.Served
import all HydraSystemLaws.Queue.BuildIngress.Binding
import all HydraTransport.Grpc.Gzip
import all HydraTransport.Grpc.Replay

/-! Native BuildIngress client correlation, socket replay attribution, and
acknowledgment laws connecting backend-neutral `Storage` bindings and grant pages. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Completion (Key)
open Hydra.Protocol.AuthorityCall
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Transport.Grpc
open Hydra.WP Std.WP
open RealizationInventory (Model Registered)
open ReportMaterialization.Runtime (history history_keeps)
open Session

section Correlation

variable {token source : ByteArray} {scope : Scope} {service : Service}
  {client : Client} {input data : ByteArray} {limit : Nat} {method : Method} {s a c : World}

namespace Correlation

private theorem present : reserved (field token) = true := by simp [field, reserved]

private theorem strip_push {headers : Array Hpack.HeaderField} (clear : headers.toList.filter reserved = []) :
    strip (headers.push (field token)) = headers := by
  unfold strip; rw [Array.filter_push, present]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact Array.toList_inj.mp (by rw [Array.toList_filter, List.filter_eq_self]; simpa using List.filter_eq_nil_iff.mp clear)

/-- Accepting an intact tagged response forces equality of the two call
identities and recovers the original response, including refusals. -/
public theorem intact {sent : H2.StreamResponse} {received : H2.Response}
    (ok : accept token (Gzip.asResponse (echo source sent)) = some received) :
    source = token ∧ received = Gzip.asResponse sent := by
  unfold accept at ok; split at ok; ·
    rename_i good; have checkTag := good.1; change check (sent.headers.push (field source)) = _ at checkTag
    simp only [check, Array.toList_push, List.filter_append, List.filter_cons, present, ↓reduceIte, List.filter_nil] at checkTag
    cases rest : sent.headers.toList.filter reserved with
    | nil => rw [rest] at checkTag; simp [field] at checkTag; obtain ⟨_, rfl⟩ := checkTag
             simp only [Gzip.asResponse, echo, strip_push rest, Option.some.injEq] at ok; exact ⟨rfl, ok.symm⟩
    | cons _ xs => rw [rest] at checkTag; cases xs <;> simp at checkTag
  · cases ok

private theorem clean_name (s : String) (v : ByteArray)
    (ne_name : (Grpc.Metadata.ascii s == name) = false := by decide +kernel)
    (utf8 : (Grpc.Metadata.ascii s).IsValidUTF8 := by decide +kernel)
    (eq_bytes : Grpc.Metadata.ascii s = s.toByteArray := by decide +kernel)
    (ne_lower : s.toList.map Char.toLower ≠ "x-hydra-ingress-call".toList := by decide +kernel) :
    reserved ⟨Grpc.Metadata.ascii s, v⟩ = false := by
  have valid : String.fromUTF8? (Grpc.Metadata.ascii s) = some s := by
    rw [String.fromUTF8?]; split; exact congrArg some (String.toByteArray_inj.mp eq_bytes); contradiction
  simp only [reserved, ne_name, valid, Option.any_some, Bool.false_or, Bool.eq_false_iff, ne_eq, beq_iff_eq,
    String.toLower, ← String.toList_inj, String.toList_map]; exact ne_lower

private theorem clean (authority method : String) : (defaultHeaders authority method).toList.filter reserved = [] := by
  simp [defaultHeaders, Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp, Grpc.Metadata.path,
    Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.teTrailers, Grpc.Metadata.userAgent, Grpc.Metadata.grpcAcceptEncoding]
  exact ⟨clean_name ":method" _, clean_name ":scheme" _, clean_name ":authority" _, clean_name ":path" _,
    clean_name "content-type" _, clean_name "te" _, clean_name "user-agent" _, clean_name "grpc-accept-encoding" _⟩

/-- A completed native request reaches the original bounded callback with
all default headers and exact data, then marks the callback's own response. -/
private theorem dispatch (authority method : String) (stream : UInt32) (validToken : valid token)
    {sent : H2.StreamResponse}
    (served : serve (streamHandler scope service) stream
      ((defaultHeaders authority method).push (field token)) data true false s = .ok sent c) :
    ∃ response, streamHandler scope service stream (defaultHeaders authority method)
      data true false s = .ok response c ∧ sent = echo token response := by
  have header : check ((defaultHeaders authority method).push (field token)) = some (some token) := by
    simp only [check, Array.toList_push, List.filter_append, List.filter_cons, present, ↓reduceIte, List.filter_nil, clean]
    simp [field, validToken]
  simp only [serve, header, strip_push (clean authority method), Bool.true_or, ↓reduceIte] at served
  apply Triple.of_ok served; set_option experimental.vcgen true in vcgen; subst_vars; exact ⟨_, by assumption, rfl⟩

end Correlation

/-- A whole response reaches the caller from a tagged request on this
loopback route. Its challenge may belong to another invocation. This
premise supplies intact delivery and the listener, not tag equality. -/
public def Received.Tagged (got : Received client method input limit)
    (source : ByteArray) (scope : Scope) (service : Service) (data : ByteArray) (s c : World) : Prop :=
  Correlation.valid source ∧ ∃ sent,
    Correlation.serve (streamHandler scope service) got.handle.stream
      ((defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field source))
      data true false s = .ok sent c ∧ got.wire = Gzip.asResponse sent

/-- Even a byte-identical retry on the same numeric handle cannot supply
this received response if the two attempts have distinct challenges. -/
private theorem Received.owner (got : Received client method input limit)
    (delivered : got.Tagged source scope service data s c) :
    source = got.challenge ∧ got.FromCallback scope service data s c := by
  obtain ⟨valid, sent, served, intact⟩ := delivered
  obtain ⟨response, callback, rfl⟩ := Correlation.dispatch _ _ _ valid served
  obtain ⟨same, actual⟩ := Correlation.intact (intact ▸ got.correlated)
  exact ⟨same, response, callback, actual⟩

/-- A tagged Submit reply completes the owned exchange for the decoded
submission and the actual scoped operation, including application rejections. -/
public theorem Received.tagged_submit (got : Received client .submit input limit)
    (framed : Framed data input s a) (delivered : got.Tagged source scope service data s c)
    (faithful : GzipFaithful limit c) {result : Result} (ok : got.outcome = .ok result) :
    ∃ request : Submission, ∃ mid,
      decodeRequest submission input = .ok (request.id, request.build) ∧
      Answered (Owned (SubmittedAt scope service a mid))
        (got.challenge, request) (.request (got.challenge, request))
        [(source, request, result)] (source, request, result) := by
  obtain ⟨same, actual⟩ := got.owner delivered
  obtain ⟨id, build, mid, parsed, called⟩ := got.invoked_submit framed actual faithful ok
  exact ⟨⟨id, build⟩, mid, parsed, (owned_iff _ (.request ⟨id, build⟩)).mpr ⟨same, submit_answered called _⟩⟩

private theorem observe_representable {S : Storage} {config : S.Config} {u v : World} {result : Observation} {id : Identity} {expected : Option Key}
    (configured : S.openService config u = .ok (scope, service) v) (called : Invoked scope service.observe id expected result a b) :
    Observe.Representable result := by
  cases result <;> [trivial; trivial; (obtain ⟨a, b, c, _, d⟩ := registered_local S configured called; exact ⟨a, b, c, d⟩)]

/-- The configured storage reader supplies the representation and request
checks for a tagged Observe, including absence and key mismatch. -/
public theorem Received.tagged_observe (got : Received client .observe input limit)
    {S : Storage} {config : S.Config} {u v : World}
    (configured : S.openService config u = .ok (scope, service) v)
    (framed : Framed data input s a) (delivered : got.Tagged source scope service data s c)
    (faithful : GzipFaithful limit c) (native : limit < 2^64)
    {result : Observation} (ok : got.outcome = .ok result) :
    ∃ request : Query, ∃ mid,
      decodeRequest query input = .ok (request.id, request.expected) ∧
      Answered (Owned (ObservedAt scope service a mid))
        (got.challenge, request) (.request (got.challenge, request))
        [(source, request, result)] (source, request, result) := by
  obtain ⟨same, actual⟩ := got.owner delivered
  obtain ⟨id, expected, mid, parsed, called⟩ := got.invoked_observe framed actual faithful native (fun _ => observe_representable configured) ok
  exact ⟨⟨id, expected⟩, mid, parsed, (owned_iff _ (.request ⟨id, expected⟩)).mpr ⟨same, observe_answered S configured called _⟩⟩

/-- Require a valid request challenge read from the server recording,
exact native headers and request frame, and both directions of h2c replay.
Supply the independently identified accept occurrence for this call. -/
public def Received.replay (got : Received client method input limit)
    (peer : Nat) (record : Replay.Capture) : Option ByteArray := do
  let some source ← Correlation.check record.request.headers | none
  guard (Correlation.valid source)
  let expected : Replay.Request := ⟨got.handle.stream,
    (defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field source),
    _root_.Grpc.Message.encodeId input, true, false⟩
  guard (record.request = expected)
  guard (Replay.check peer record got.wire)
  return source

/-- The recorder observed the installed handler for each recorded
callback before transport faults. Allow intervening socket and recorder
IO between those calls. The final callback runs from `s` to `t`. -/
public def Captured (record : Replay.Capture) (scope : Scope) (service : Service) (s t : World) : Prop :=
  (∀ call ∈ record.prefixes.toList, ∃ a b,
    Correlation.serve (streamHandler scope service) call.1.stream call.1.headers
      call.1.data call.1.ended call.1.sent a = .ok call.2 b) ∧
  Correlation.serve (streamHandler scope service) record.request.stream record.request.headers
    record.request.data record.request.ended record.request.sent s = .ok record.reply t

/-- Every preceding invocation belongs to this owned stream and challenge.
It saw a proper prefix of the original frame and returned a silent reply. -/
public def Received.PrefixCalls (got : Received client method input limit) (record : Replay.Capture)
    (scope : Scope) (service : Service) : Prop :=
  ∀ call ∈ record.prefixes.toList, call.1.data.size < (_root_.Grpc.Message.encodeId input).size ∧
    ∃ a b, Correlation.serve (streamHandler scope service) got.handle.stream
      ((defaultHeaders s!"127.0.0.1:{client.port}" method.name).push (Correlation.field got.challenge))
      ((_root_.Grpc.Message.encodeId input).extract 0 call.1.data.size) false false a =
        .ok { finished := false } b

/-- Replay supplies the intact tagged response needed for the native
correlation theorem. The request challenge must match even on refusal.
Neither freshness of the challenge nor completeness of logging follows. -/
public theorem Received.replayed (got : Received client method input limit)
    {peer : Nat} {record : Replay.Capture} {source : ByteArray} {t : World}
    (logged : Captured record scope service s t)
    (ok : got.replay peer record = some source) :
    record.peer = peer ∧
    Replay.server record.reads record.reply = some (record.prefixes.map Prod.fst, record.request, record.writes) ∧
    record.Waiting ∧
    got.PrefixCalls record scope service ∧
    Replay.client record.writes = some got.wire ∧
    record.request.stream = got.handle.stream ∧
    record.request.data = _root_.Grpc.Message.encodeId input ∧
    Correlation.check record.request.headers = some (some source) ∧
    got.Tagged source scope service (_root_.Grpc.Message.encodeId input) s t ∧
    source = got.challenge ∧ got.FromCallback scope service (_root_.Grpc.Message.encodeId input) s t := by
  unfold Received.replay at ok; obtain ⟨tag, h, ok⟩ := Option.bind_eq_some_iff.mp ok
  cases tag with
  | none => simp at ok
  | some token =>
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨valid, request, replayed, rfl⟩ := ok
    obtain ⟨same, sent, waiting, received, wire⟩ := Replay.checked replayed
    obtain ⟨prior, logged⟩ := logged; rw [request] at logged
    have tagged : got.Tagged _ scope service (_root_.Grpc.Message.encodeId input) s t := ⟨valid, record.reply, logged, wire⟩
    obtain ⟨owner, callback⟩ := got.owner tagged
    refine ⟨same, sent, waiting, fun call member => ?_, received, by rw [request], by rw [request], h, tagged, owner, callback⟩
    obtain ⟨a, b, invoked⟩ := prior call member
    obtain ⟨stream, headers, ended, sent, length, bytes, idle⟩ := waiting call member
    rw [stream, headers, ended, sent, idle, bytes, request, owner] at invoked; rw [request] at length; exact ⟨length, a, b, invoked⟩

end Correlation

section Acknowledgment

variable {scope : Scope} {service : Service} {config : Lean.Json}
  {a b u v : World} {input : ByteArray} {messages : Array ByteArray}
  {reply : Grpc.CallResult} {key : Key}

private theorem decoded_unary {limit : Nat} {response : H2.Response} {p q : World} {reply : Grpc.CallResult}
    (received : unaryResult limit response p = .ok reply q) (good : reply.status.code = .ok) :
    Decoded limit response reply.message p q :=
  ((unaryResult_session received).resolve_right fun h => h.1 good).2

private theorem observed_trace {S : Storage} {config : S.Config} {result : Observation} {limit : Nat} {msg : ByteArray} {status : Grpc.Status}
    (configured : S.openService config u = .ok (scope, service) v)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages msg status a b)
    (good : status.code = .ok)
    (bounded : msg.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit input msg = some result) :
    ∃ id expected mid, decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected result a mid := by
  obtain ⟨_, id, expected, _, mid, single, fits, decoded, called, encoded⟩ := observe_ok ran good
  cases Option.some.inj (sent.symm.trans (congrArg (·[0]?) single))
  cases Option.some.inj ((Observe.roundtrip (observe_representable configured called) fits bounded native encoded).symm.trans accepted)
  exact ⟨id, expected, mid, decoded, called⟩

private theorem recorded_eq {m : Model} {id : Identity} {b₁ b₂ : ByteArray} {k₁ k₂ : Key}
    (h₁ : recorded m (directIntent id b₁) k₁) (h₂ : recorded m (directIntent id b₂) k₂) : b₁ = b₂ ∧ k₁ = k₂ := by
  unfold recorded at h₁ h₂; simpa [directIntent] using h₁.symm.trans h₂

private theorem recovers_iff {saved : Submission} {expected : Option Key} {build : Build} {decision g}
    (agrees : ∀ k, expected = some k → k = key) :
    Recovers saved ⟨saved.id, expected⟩ (⟨saved.id, expected⟩, .registered key build decision g) key ↔ build = saved.build :=
  ⟨fun ⟨_, _, _, _, e⟩ => (Observation.registered.inj e).2.1, fun h => h ▸ ⟨⟨rfl, agrees⟩, rfl, decision, g, rfl⟩⟩

open DurableQueue (firstRealization lastRealization)

/-- Physical invocation owned by one connection incarnation and stream.
A retry may use the same input and a newly opened service. -/
public structure Invocation where
  /-- Configured registration authority, history and worker scope. -/
  scope : Scope
  /-- The implementation installed by this listener. -/
  service : Service
  /-- Unary method selected by the caller. -/
  method : Method
  /-- Exact retained protobuf bytes. -/
  input : ByteArray
  /-- Request bytes including the unary envelope. -/
  frame : ByteArray
  /-- IO state at entry to the stream callback. -/
  start : World
  /-- IO state at dispatch of the decoded message. -/
  before : World
  /-- IO state at callback return. -/
  after : World
  /-- Exactly one bounded uncompressed request was decoded. -/
  framed : Framed frame input start before

@[expose] public def Invocation.pending (i : Invocation) (h : Handle) : Pending := ⟨h, i.method, i.input⟩

/-- The loopback adapter supplies an intact completed H2 stream. Dispatch
and reception use the same immutable index of connection incarnations and
streams, including across retries. No payload or application result is
postulated. -/
public structure Delivered (routes : Handle → Option Invocation) (i : Invocation)
    (h source : Handle) (response : H2.Response) : Prop where
  /-- The caller retains the route used at dispatch. -/
  sent : routes h = some i
  /-- The observed stream supplied this completed callback response. -/
  callback : ∃ j, routes source = some j ∧
    streamHandler j.scope j.service source.stream (requestHeaders j.method.name)
      j.frame true false j.start =
      .ok ⟨response.headers, response.data, response.trailers, true⟩ j.after
  /-- The identity profile returned the canonical success headers. -/
  headers : response.headers = Grpc.Metadata.http200
  /-- The response ends with the canonical OK status. -/
  trailers : response.trailers = Grpc.Metadata.statusHeaders Grpc.Status.ok

variable {routes : Handle → Option Invocation} {i : Invocation} {h source : Handle}
  {limit : Nat} {response : H2.Response} {p q : World}

/-- The received frame selects this particular callback, including its
method, service and IO boundaries. An echo alone cannot supply this fact. -/
private theorem Delivered.paired {result : i.method.Reply}
    (delivery : Delivered routes i h source response)
    (received : (i.pending h).receive source limit response p = .ok (some result) q) :
    source = h ∧ ∃ reply : Grpc.CallResult, Decoded limit response reply.message p q ∧
      Ran i.scope i.service ("/hydra.adhoc.v1.BuildIngress/" ++ i.method.name)
        #[i.input] reply.message Grpc.Status.ok i.before i.after ∧
      i.method.decode limit i.input reply.message = some result := by
  unfold Pending.receive at received; obtain ⟨reply, mid, unary, finish⟩ := EIO.bind_ok received
  have ⟨accepted, rfl⟩ : (i.pending h).accept source limit response reply = some result ∧ mid = q := by
    apply Triple.of_ok finish; set_option experimental.vcgen true in vcgen <;> assumption
  unfold Invocation.pending Pending.accept at accepted; split at accepted <;> try cases accepted
  rename_i checks; obtain ⟨same, body, good⟩ := checks; change source = h at same; subst source
  obtain ⟨j, owned, called⟩ := delivery.callback; cases Option.some.inj (delivery.sent.symm.trans owned)
  rw [body, delivery.headers, delivery.trailers] at called
  refine ⟨rfl, reply, decoded_unary unary ((Hydra.Transport.Grpc.status_ok_iff _).mp good), ?_, accepted⟩
  cases method : i.method <;> rw [method] at called <;>
    [exact (submit_served_iff h.stream i.framed).mp called; exact (observe_served_iff h.stream i.framed).mp called]

/-- Every accepted Submit, including a refusal, projects to the exact
scoped application call. -/
public theorem Delivered.submit {outcome : Result}
    (delivery : Delivered routes i h source response)
    (method : i.method = .submit)
    (received : (Pending.mk h .submit i.input).receive source limit response p =
      .ok (some outcome) q) :
    source = h ∧ ∃ request : Submission,
      decodeRequest submission i.input = .ok (request.id, request.build) ∧
      Answered (SubmittedAt i.scope i.service i.before i.after)
        request (.request request) [(request, outcome)] (request, outcome) := by
  cases i; cases method; obtain ⟨same, _, _, ran, decoded⟩ := delivery.paired received
  obtain ⟨_, id, build, _, single, fits, parsed, called, encoded⟩ := submit_ok ran rfl
  cases Option.some.inj (congrArg (·[0]?) single); cases Option.some.inj ((decodeReceipt_iff.mpr ⟨fits, encoded⟩).symm.trans decoded)
  exact ⟨same, ⟨id, build⟩, parsed, submit_answered called _⟩

/-- Observe has its own physical invocation, including when the original
Submit had no reply. This covers absence and key mismatch as well. -/
public theorem Delivered.observe {outcome : Observation} {S : Storage} {config : S.Config}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : S.openService config u = .ok (i.scope, i.service) v)
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some outcome) q)
    (native : limit < 2^64) :
    source = h ∧ ∃ request : Query, ∃ mid,
      decodeRequest query i.input = .ok (request.id, request.expected) ∧
      Answered (ObservedAt i.scope i.service i.before mid)
        request (.request request) [(request, outcome)] (request, outcome) := by
  cases i; cases method; obtain ⟨same, reply, _, ran, decoded⟩ := delivery.paired received
  have bounded : reply.message.size ≤ limit := by
    change Observe.decodeAnswer limit _ reply.message = some outcome at decoded; unfold Observe.decodeAnswer at decoded; by_contra bad; simp [bad] at decoded
  obtain ⟨id, expected, mid, parsed, called⟩ := observed_trace configured rfl ran rfl bounded native decoded
  exact ⟨same, ⟨id, expected⟩, mid, parsed, observe_answered S configured called _⟩

variable {S : Storage} {config : S.Config} {cut : World → Snapshot} {allows : Key → Identity → S.Config → Prop}

/-- Bind a delivered receipt to the checked prefix at callback return.
Permission concerns this writer when its ensure succeeds. An indexed
winner needs the original policy, which can predate this listener. -/
public theorem Delivered.registered {saved : Submission}
    (delivery : Delivered routes i h source response)
    (method : i.method = .submit)
    (configured : S.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest submission i.input = .ok (saved.id, saved.build))
    (received : (Pending.mk h .submit i.input).receive source limit response p =
      .ok (some (.registered key)) q)
    (sql : Transactions S config i.scope i.service saved.id cut)
    (permitted : MayRegister S allows config i.scope i.service saved.id i.before i.after)
    (prior : Protected S allows (cut i.after)) :
    source = h ∧ (cut i.before).Extends (cut i.after) ∧
      ∃ bytes, RegistrationSource S allows config i.scope i.service saved.id saved.build key bytes
        i.before i.after ∧ Approved S allows saved.id bytes key ∧
        recorded (cut i.after).model (directIntent saved.id bytes) key := by
  obtain ⟨same, ⟨_, _⟩, decoded, answered⟩ := delivery.submit method received; cases request.symm.trans decoded
  obtain ⟨bytes, trace⟩ := submit_origin S configured (answered_iff.mp answered).2.2; obtain ⟨later, registered⟩ := trace.retained sql
  exact ⟨same, later, bytes, trace.source permitted,
    prior _ _ _ ((ReportMaterialization.Inventory.check_exact (cut i.after).checked _ _).mp registered), registered⟩

/-- Recovery from any committed prefix, including a commit before a cut.
The replacement's first index read must extend that prefix. Delivery is
independent of whether the earlier listener managed to send a receipt. -/
public theorem Delivered.recovered {saved : Submission} {expected : Option Key} {early : Snapshot}
    {bytes : ByteArray} {found : Key} {build : Build} {decision g}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : S.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest query i.input = .ok (saved.id, expected))
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some (.registered found build decision g)) q)
    (native : limit < 2^64)
    (committed : recorded early.model (directIntent saved.id bytes) key)
    (linked : early.Extends (cut i.before))
    (sql : Transactions S config i.scope i.service saved.id cut)
    (policies : ∀ t, Protected S allows (cut t)) :
    let ask : Query := ⟨saved.id, expected⟩
    let answer := (ask, Observation.registered found build decision g)
    source = h ∧ found = key ∧ Approved S allows saved.id bytes key ∧
      (Recovers saved ask answer key ↔ build = saved.build) ∧
      (∃ t, (cut t).model.Valid ∧ ∀ upper,
        (cut t).model.ensure upper (directIntent saved.id bytes) = (.registered key, (cut t).model)) ∧
      ∃ mid, Invoked i.scope i.service.observe saved.id expected answer.2 i.before mid ∧
        ObservedBy S config i.scope i.service saved.id build found bytes i.before := by
  intro ask answer; obtain ⟨same, ⟨_, _⟩, mid, decoded, answered⟩ := delivery.observe method configured received native
  cases request.symm.trans decoded; have called := (answered_iff.mp answered).2.2
  obtain ⟨matchesKey, _, trace⟩ := observe_origin S configured called; obtain ⟨t, extendsRead, seen⟩ := trace.retained sql
  have continued := linked.trans extendsRead; obtain ⟨valid, approval, replayed⟩ := Snapshot.confirmed (policies t) committed continued
  obtain ⟨rfl, rfl⟩ := recorded_eq (continued.keeps committed) seen
  exact ⟨same, rfl, approval, recovers_iff matchesKey, ⟨t, valid, replayed⟩, mid, called, trace⟩

private theorem registered_trace {id : Identity} {expected : Option Key} {bytes : ByteArray} {early : Snapshot}
    {found : Key} {build : Build} {g : Grant} {cut : World → Snapshot}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (configured : S.openService config u = .ok (scope, service) v)
    (invoked : Invoked scope service.observe id expected (.registered found build (.terminal .succeeded) (some g)) a b)
    (committed : recorded early.model (directIntent id bytes) key) (linked : early.Extends (cut a))
    (sql : Transactions S config scope service id cut)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger) (rows : PageRows S config scope service id found point b) :
    found = key ∧ point.held key g.operation = g.chargeHeld ∧ ObservedBy S config scope service id build key bytes a ∧
      ∃ entry offer, Compared S config scope service id build key bytes entry g offer a b ∧
        offer.operation = g.operation ∧ SuccessfulOffer point.ledger key g offer := by
  obtain ⟨_, entry, offer, looked, checked, op, assignment, terminal⟩ := grant_read S configured invoked
  obtain ⟨_, later, seen⟩ := looked.retained sql
  obtain ⟨rfl, rfl⟩ := recorded_eq ((linked.trans later).keeps committed) seen; obtain ⟨_, _, page, _, _⟩ := checked.claimant op
  exact ⟨rfl, (DecisionPage.exact page rows).2.1 g rfl, looked, entry, offer, checked, op,
    checked.successful op assignment terminal (rows.reflects _ _ _) (GrantCut.reachable history projection)⟩

/-- A registered reply, even without a winner, reads the decision and
all offer comparisons at one cut of a worker history. The charge flag
comes from that same page. -/
private theorem Delivered.decision {id : Identity} {expected : Option Key} {build : Build} {decision g}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : S.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest query i.input = .ok (id, expected))
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some (.registered key build decision g)) q)
    (native : limit < 2^64)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked i.scope i.service.observe id expected
      (.registered key build decision g) i.before mid →
      PageRows S config i.scope i.service id key point mid) :
    source = h ∧ Relation.ReflTransGen Hydra.Completion.GrantRecovery.State.Step .empty point.ledger ∧
    (point.ledger.authority key).observe = decision ∧
    (∀ grant, g = some grant → point.held key grant.operation = grant.chargeHeld) ∧
    ∃ mid bytes entry offers reads,
      DecisionPage S config i.scope i.service id build key bytes entry g offers reads i.before mid ∧
      reads = offers.toList.map fun offer =>
        ((), offer.operation, point.ledger.lookupGrantReceipt key offer.operation
          ⟨offer.claimant, none, offer.descriptor⟩) := by
  obtain ⟨same, ⟨_, _⟩, mid, decoded, answered⟩ := delivery.observe method configured received native
  cases request.symm.trans decoded; have called := (answered_iff.mp answered).2.2
  obtain ⟨bytes, entry, offers, reads, page, status, _⟩ := decision_read S configured called
  obtain ⟨authority, charged, allReads⟩ := page.exact (rows mid called)
  exact ⟨same, GrantCut.reachable history projection,
    (congrArg Hydra.Completion.Authorized.Entry.observe authority).trans status, charged, mid, bytes, entry, offers, reads, page, allReads⟩

/-- Two intact native callbacks, possibly on different listeners and with
different approvals. The registration history connects the two transactions.
The decision page is read at one cut of a reachable worker history. Neither
the returned build nor the returned key is assumed to match the receipt. -/
public theorem Received.success_after_submit {saved : Submission} {expected : Option Key}
    {found : Key} {reported : Build} {g : Grant} {next : S.Config} {other : Service}
    {first second : Client} {bound : Nat} {ask data page token nonce : ByteArray}
    {s c d e x y z : World} {later : World → Snapshot}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (sent : Received first .submit input bound) (read : Received second .observe ask limit)
    (opened : S.openService config u = .ok (scope, service) v)
    (request : decodeRequest submission input = .ok (saved.id, saved.build))
    (framed : Framed data input s a) (delivered : sent.Tagged token scope service data s c)
    (compressed : GzipFaithful bound c) (receipt : sent.outcome = .ok (.registered key))
    (reopened : S.openService next x = .ok (scope, other) y)
    (asked : decodeRequest query ask = .ok (saved.id, expected))
    (framedRead : Framed page ask d e) (deliveredRead : read.Tagged nonce scope other page d z)
    (compressedRead : GzipFaithful limit z) (native : limit < 2^64)
    (answer : read.outcome =
      .ok (.registered found reported (.terminal .succeeded) (some g)))
    (writes : Transactions S config scope service saved.id cut)
    (replacement : ∀ mid, Invoked scope service.submit saved.id saved.build (.registered key) a mid →
      MayRegister S allows config scope service saved.id a mid ∧
      Protected S allows (cut mid) ∧ (cut mid).Extends (later e))
    (reads : Transactions S next scope other saved.id later)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked scope other.observe saved.id expected
      (.registered found reported (.terminal .succeeded) (some g)) e mid →
      PageRows S next scope other saved.id found point mid) :
    token = sent.challenge ∧ nonce = read.challenge ∧
      found = key ∧ reported = saved.build ∧ point.held key g.operation = g.chargeHeld ∧
      ∃ before after bytes entry offer,
        RegistrationSource S allows config scope service saved.id saved.build key bytes a before ∧
        Approved S allows saved.id bytes key ∧
        recorded (cut before).model (directIntent saved.id bytes) key ∧
        Compared S next scope other saved.id saved.build key bytes entry g offer e after ∧
        offer.operation = g.operation ∧ SuccessfulOffer point.ledger key g offer := by
  obtain ⟨⟨_, _⟩, before, decoded, submitted⟩ := sent.tagged_submit framed delivered compressed receipt
  cases request.symm.trans decoded; have issued := (answered_iff.mp submitted).2.2.2
  obtain ⟨bytes, original⟩ := submit_origin S opened issued; obtain ⟨_, committed⟩ := original.retained writes
  obtain ⟨permit, protectedRows, linked⟩ := replacement before issued
  obtain ⟨⟨_, _⟩, after, parsed, observed⟩ := read.tagged_observe reopened framedRead deliveredRead compressedRead native answer
  cases asked.symm.trans parsed; have invoked := (answered_iff.mp observed).2.2.2
  obtain ⟨rfl, charge, looked, entry, offer, checked, op, succ⟩ :=
    registered_trace reopened invoked committed linked reads history projection (rows after invoked)
  cases original.same_build looked
  exact ⟨(sent.owner delivered).1, (read.owner deliveredRead).1, rfl, rfl, charge, before, after, _, entry, offer,
    original.source permit, protectedRows _ _ _ ((ReportMaterialization.Inventory.check_exact (cut before).checked _ _).mp committed),
    committed, checked, op, succ⟩

end Acknowledgment

end Hydra.Controller.BuildIngress.Native

/-! System-level build-ingress transport refinement laws composing socket frame
replay correlation, native tagged Submit/Observe exchanges, gzip round trips,
and cross-listener success recovery over protected SQLite/grant histories. -/

namespace Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement

open Hydra.Completion (Key)
open Hydra.Controller.BuildIngress
open Hydra.Controller.BuildIngress.Native
open Hydra.Controller.BuildIngress.Session (Owned Submission Query SubmittedAt ObservedAt)
open Hydra.Protocol.AuthorityCall
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Transport.Grpc
open Hydra.WP

/-- Socket frame replay paired with a captured handler invocation binds the
accepted `Submit` reply to the caller's exact challenge, stream, request
bytes, and scoped `BuildIngress.submit` exchange. -/
public theorem replayed_submit_refines_callback
    {client : Client} {input data token : ByteArray} {limit peer : Nat}
    {scope : Scope} {service : Service} {record : Replay.Capture}
    {s a c : World} {result : Result}
    (got : Received client .submit input limit)
    (logged : Captured record scope service s c)
    (replayed : got.replay peer record = some token)
    (framed : Framed data input s a)
    (sameData : data = _root_.Grpc.Message.encodeId input)
    (faithful : GzipFaithful limit c)
    (ok : got.outcome = .ok result) :
    record.peer = peer ∧
      record.request.stream = got.handle.stream ∧
      token = got.challenge ∧
      ∃ request : Submission, ∃ mid,
        decodeRequest submission input = .ok (request.id, request.build) ∧
        Answered (Owned (SubmittedAt scope service a mid))
          (got.challenge, request) (.request (got.challenge, request))
          [(token, request, result)] (token, request, result) := by
  obtain ⟨samePeer, _, _, _, _, sameStream, _, _, tagged, sameToken, _⟩ := got.replayed logged replayed
  rw [← sameData] at tagged
  exact ⟨samePeer, sameStream, sameToken, got.tagged_submit framed tagged faithful ok⟩

/-- Socket frame replay paired with a captured handler invocation binds the
accepted `Observe` reply to the caller's exact challenge, stream, and scoped
storage `BuildIngress.observe` exchange. -/
public theorem replayed_observe_refines_callback
    {S : Session.Storage}
    {client : Client} {input data token : ByteArray} {limit peer : Nat}
    {scope : Scope} {service : Service} {config : S.Config} {record : Replay.Capture}
    {u v s a c : World} {result : Observation}
    (got : Received client .observe input limit)
    (configured : S.openService config u = .ok (scope, service) v)
    (logged : Captured record scope service s c)
    (replayed : got.replay peer record = some token)
    (framed : Framed data input s a)
    (sameData : data = _root_.Grpc.Message.encodeId input)
    (faithful : GzipFaithful limit c)
    (native : limit < 2^64)
    (ok : got.outcome = .ok result) :
    record.peer = peer ∧
      record.request.stream = got.handle.stream ∧
      token = got.challenge ∧
      ∃ request : Query, ∃ mid,
        decodeRequest query input = .ok (request.id, request.expected) ∧
        Answered (Owned (ObservedAt scope service a mid))
          (got.challenge, request) (.request (got.challenge, request))
          [(token, request, result)] (token, request, result) := by
  obtain ⟨samePeer, _, _, _, _, sameStream, _, _, tagged, sameToken, _⟩ := got.replayed logged replayed
  rw [← sameData] at tagged
  exact ⟨samePeer, sameStream, sameToken, got.tagged_observe configured framed tagged faithful native ok⟩

/-- Pairing a replayed tagged `Submit` receipt with a subsequent tagged
`Observe` success across a replacement listener and protected storage/grant
histories recovers the exact build, key, approval, and winning offer. -/
public theorem cross_listener_success_after_submit
    {S : Session.Storage}
    {scope : Scope} {service other : Service} {config next : S.Config}
    {key found : Key} {saved : Submission} {expected : Option Key}
    {reported : Build} {g : Grant} {first second : Client}
    {input ask data page token nonce : ByteArray} {bound limit : Nat}
    {u v a s c d e x y z : World}
    {cut later : World → Session.Snapshot}
    {allows : Key → Identity → S.Config → Prop}
    {point : Session.GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (sent : Received first .submit input bound) (read : Received second .observe ask limit)
    (opened : S.openService config u = .ok (scope, service) v)
    (request : decodeRequest submission input = .ok (saved.id, saved.build))
    (framed : Framed data input s a) (delivered : sent.Tagged token scope service data s c)
    (compressed : GzipFaithful bound c) (receipt : sent.outcome = .ok (.registered key))
    (reopened : S.openService next x = .ok (scope, other) y)
    (asked : decodeRequest query ask = .ok (saved.id, expected))
    (framedRead : Framed page ask d e) (deliveredRead : read.Tagged nonce scope other page d z)
    (compressedRead : GzipFaithful limit z) (native : limit < 2^64)
    (answer : read.outcome =
      .ok (.registered found reported (.terminal .succeeded) (some g)))
    (writes : Session.Transactions S config scope service saved.id cut)
    (replacement : ∀ mid, Invoked scope service.submit saved.id saved.build (.registered key) a mid →
      Session.MayRegister S allows config scope service saved.id a mid ∧
      Session.Protected S allows (cut mid) ∧ (cut mid).Extends (later e))
    (reads : Session.Transactions S next scope other saved.id later)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked scope other.observe saved.id expected
      (.registered found reported (.terminal .succeeded) (some g)) e mid →
      Session.PageRows S next scope other saved.id found point mid) :
    token = sent.challenge ∧ nonce = read.challenge ∧
      found = key ∧ reported = saved.build ∧ point.held key g.operation = g.chargeHeld ∧
      ∃ before after bytes entry offer,
        Session.RegistrationSource S allows config scope service saved.id saved.build key bytes a before ∧
        Session.Approved S allows saved.id bytes key ∧
        recorded (cut before).model (Session.directIntent saved.id bytes) key ∧
        Session.Compared S next scope other saved.id saved.build key bytes entry g offer e after ∧
        offer.operation = g.operation ∧ Session.SuccessfulOffer point.ledger key g offer :=
  Received.success_after_submit sent read opened request framed delivered compressed receipt
    reopened asked framedRead deliveredRead compressedRead native answer writes replacement
    reads history projection rows

end Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement
