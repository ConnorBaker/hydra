module

import HydraFoundationProof.WP
public import HydraQueueRpcLaws.BuildIngress.Default
public import HydraSystemLaws.Queue.BuildIngress.SQLite
public import HydraQueueRpc.BuildIngress.Correlation
public import HydraQueueRpc.BuildIngress.Receive
public import HydraTransport.Grpc.Gzip
public import HydraTransportLaws.Grpc.Gzip
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Correlation
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpcLaws.BuildIngress.Default
import all HydraSystemLaws.Queue.BuildIngress.SQLite
import all HydraTransport.Grpc.Gzip
import all HydraTransportLaws.Grpc.Gzip
import all Grpc.Metadata

/-! Link the installed listener's call metadata to the native receive.
The channel must carry the whole response without alteration. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Transport.Grpc
open Hydra.Protocol.AuthorityCall
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld
variable {token source : ByteArray} {scope : Scope} {service : Service}
  {client : Client} {input data : ByteArray} {limit : Nat} {method : Method} {s a c : World}

namespace Correlation


private theorem present : reserved (field token) = true := by
  simp [field, reserved]

private theorem strip_same {headers : Array Hpack.HeaderField}
    (clear : headers.toList.filter reserved = []) : strip headers = headers := by
  apply Array.toList_inj.mp
  rw [strip, Array.toList_filter, List.filter_eq_self]
  simpa only [Bool.not_eq_true', Bool.not_eq_true] using List.filter_eq_nil_iff.mp clear

private theorem strip_push {headers : Array Hpack.HeaderField}
    (clear : headers.toList.filter reserved = []) :
    strip (headers.push (field token)) = headers := by
  unfold strip
  rw [Array.filter_push, present]
  exact strip_same clear

/-- Accepting an intact tagged response forces equality of the two call
identities and recovers the original response, including refusals. -/
public theorem intact {sent : H2.StreamResponse} {received : H2.Response}
    (ok : accept token (Gzip.asResponse (echo source sent)) = some received) :
    source = token ∧ received = Gzip.asResponse sent := by
  unfold accept at ok
  split at ok
  · rename_i good
    have checkTag := good.1
    change check (sent.headers.push (field source)) = _ at checkTag
    simp only [check, Array.toList_push, List.filter_append, List.filter_cons, present,
      ↓reduceIte, List.filter_nil] at checkTag
    cases rest : sent.headers.toList.filter reserved with
    | nil =>
      rw [rest] at checkTag
      simp [field] at checkTag
      obtain ⟨_, rfl⟩ := checkTag
      simp only [Gzip.asResponse, echo, strip_push rest, Option.some.injEq] at ok
      exact ⟨rfl, ok.symm⟩
    | cons x xs =>
      rw [rest] at checkTag
      cases xs <;> simp at checkTag
  · cases ok

private theorem clean_name (s : String) (v : ByteArray)
    (ne_name : (Grpc.Metadata.ascii s == name) = false := by decide +kernel)
    (utf8 : (Grpc.Metadata.ascii s).IsValidUTF8 := by decide +kernel)
    (eq_bytes : Grpc.Metadata.ascii s = s.toByteArray := by decide +kernel)
    (ne_lower : s.toList.map Char.toLower ≠ "x-hydra-ingress-call".toList := by decide +kernel) :
    reserved ⟨Grpc.Metadata.ascii s, v⟩ = false := by
  unfold reserved
  have valid : String.fromUTF8? (Grpc.Metadata.ascii s) = some s := by
    rw [String.fromUTF8?]
    split
    · congr 1
      rw [← String.toByteArray_inj]
      exact eq_bytes
    · contradiction
  simp only [ne_name, valid, Option.any_some, Bool.false_or]
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, String.toLower, ← String.toList_inj, String.toList_map]
  exact ne_lower

private theorem clean (authority method : String) :
    (defaultHeaders authority method).toList.filter reserved = [] := by
  simp [defaultHeaders, Grpc.Metadata.methodPost, Grpc.Metadata.schemeHttp, Grpc.Metadata.path,
    Grpc.Metadata.contentTypeGrpc, Grpc.Metadata.teTrailers, Grpc.Metadata.userAgent,
    Grpc.Metadata.grpcAcceptEncoding]
  exact ⟨clean_name ":method" _, clean_name ":scheme" _, clean_name ":authority" _,
    clean_name ":path" _, clean_name "content-type" _, clean_name "te" _,
    clean_name "user-agent" _, clean_name "grpc-accept-encoding" _⟩

/-- A completed native request reaches the original bounded callback with
all default headers and exact data, then marks the callback's own response. -/
public theorem dispatch (authority method : String) (stream : UInt32) (validToken : valid token)
    {sent : H2.StreamResponse}
    (served : serve (streamHandler scope service) stream
      ((defaultHeaders authority method).push (field token)) data true false s = .ok sent c) :
    ∃ response, streamHandler scope service stream (defaultHeaders authority method)
      data true false s = .ok response c ∧ sent = echo token response := by
  have header : check ((defaultHeaders authority method).push (field token)) = some (some token) := by
    simp only [check, Array.toList_push, List.filter_append, List.filter_cons, present,
      ↓reduceIte, List.filter_nil, clean]
    simp [field, validToken]
  simp only [serve, header, strip_push (clean authority method), Bool.true_or, ↓reduceIte] at served
  apply Triple.of_ok served
  set_option experimental.vcgen true in vcgen
  subst_vars
  refine ⟨_, ?_, rfl⟩
  assumption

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
public theorem Received.owner (got : Received client method input limit)
    (delivered : got.Tagged source scope service data s c) :
    source = got.challenge ∧ got.FromCallback scope service data s c := by
  obtain ⟨valid, sent, served, intact⟩ := delivered
  obtain ⟨response, callback, rfl⟩ := Correlation.dispatch _ _ _ valid served
  have checked := got.correlated
  rw [intact] at checked
  obtain ⟨same, actual⟩ := Correlation.intact checked
  exact ⟨same, response, callback, actual⟩

/-- The installed method issued this refusal for the same challenge. No
conclusion about whether a write preceded this status follows. -/
public theorem Received.tagged_refusal (got : Received client method input limit)
    (framed : Framed data input s a) (delivered : got.Tagged source scope service data s c)
    {status : Grpc.Status} (failed : got.outcome = .error status) :
    source = got.challenge ∧
    ∃ emitted, Ran scope service ("/hydra.adhoc.v1.BuildIngress/" ++ method.name)
      #[input] ByteArray.empty emitted a c ∧ status.code = emitted.code ∧
      got.response.data = ByteArray.empty ∧ got.response.trailers = Grpc.Metadata.statusHeaders emitted :=
  ⟨(got.owner delivered).1, got.callback_refusal framed (got.owner delivered).2 failed⟩

open Session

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
  let q : Submission := ⟨id, build⟩
  exact ⟨q, mid, parsed, (owned_iff _ (.request q)).mpr ⟨same, submit_answered called _⟩⟩

/-- The configured SQLite reader supplies the representation and request
checks for a tagged Observe, including absence and key mismatch. -/
public theorem Received.tagged_observe (got : Received client .observe input limit)
    {config : Lean.Json} {u v : World}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (framed : Framed data input s a) (delivered : got.Tagged source scope service data s c)
    (faithful : GzipFaithful limit c) (native : limit < 2^64)
    {result : Observation} (ok : got.outcome = .ok result) :
    ∃ request : Query, ∃ mid,
      decodeRequest query input = .ok (request.id, request.expected) ∧
      Answered (Owned (ObservedAt scope service a mid))
        (got.challenge, request) (.request (got.challenge, request))
        [(source, request, result)] (source, request, result) := by
  obtain ⟨same, actual⟩ := got.owner delivered
  have supported : ∀ {id expected observed mid},
      decodeRequest query input = .ok (id, expected) →
      Invoked scope service.observe id expected observed a mid → Observe.Representable observed := by
    intro id expected observed mid _ invoked
    cases observed with
    | absent | keyMismatch => trivial
    | registered =>
      obtain ⟨localBuild, digest, dec, _, enc⟩ := registered_local configured invoked
      exact ⟨localBuild, digest, dec, enc⟩
  obtain ⟨id, expected, mid, parsed, called⟩ :=
    got.invoked_observe framed actual faithful native supported ok
  let q : Query := ⟨id, expected⟩
  exact ⟨q, mid, parsed, (owned_iff _ (.request q)).mpr ⟨same, observe_answered configured called _⟩⟩

end Hydra.Controller.BuildIngress.Native
