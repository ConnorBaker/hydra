module

public import HydraSystemLaws.Queue.BuildIngress.Acknowledgment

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
SQLite `BuildIngress.observe` exchange. -/
public theorem replayed_observe_refines_callback
    {client : Client} {input data token : ByteArray} {limit peer : Nat}
    {scope : Scope} {service : Service} {config : Lean.Json} {record : Replay.Capture}
    {u v s a c : World} {result : Observation}
    (got : Received client .observe input limit)
    (configured : SQLite.openService config u = .ok (scope, service) v)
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

/-- Under the default `identity,gzip` offer, a surviving gzip round trip binds
the handler's encoded `Submit` response directly to `unaryResult` and the typed
receipt decoded by the caller. -/
public theorem gzip_submit_roundtrip_refines
    {scope : Scope} {service : Service} {id : Identity} {build : Build} {result : Result}
    {data input body : ByteArray} {limit : Nat} {s a b c u v : World}
    (authority : String) (stream : UInt32) (frame : Framed data input s a)
    (parsed : decodeRequest submission input = .ok (id, build))
    (called : Invoked scope service.submit id build result a b)
    (encoded : _root_.Grpc.Compression.compressIO .gzip (receipt (echo input) result) b = .ok body c)
    (fits : body.size < 2^32)
    (read : _root_.Grpc.Compression.decompressIO .gzip body limit u =
      .ok (.ok (receipt (echo input) result)) v) :
    streamHandler scope service stream (defaultHeaders authority "Submit") data true false s =
        .ok (Gzip.response body) c ∧
      ∃ reply, unaryResult limit (Gzip.asResponse (Gzip.response body)) u = .ok reply v ∧
        acceptReceipt input reply = some result :=
  submit_default authority stream frame parsed called encoded fits read

/-- Pairing a replayed tagged `Submit` receipt with a subsequent tagged
`Observe` success across a replacement listener and protected SQLite/grant
histories recovers the exact build, key, approval, and winning offer. -/
public theorem cross_listener_success_after_submit
    {scope : Scope} {service other : Service} {config next : Lean.Json}
    {key found : Key} {saved : Submission} {expected : Option Key}
    {reported : Build} {g : Grant} {first second : Client}
    {input ask data page token nonce : ByteArray} {bound limit : Nat}
    {u v a s c d e x y z : World}
    {cut later : World → Session.Snapshot}
    {allows : Key → Identity → Lean.Json → Prop}
    {point : Session.GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (sent : Received first .submit input bound) (read : Received second .observe ask limit)
    (opened : SQLite.openService config u = .ok (scope, service) v)
    (request : decodeRequest submission input = .ok (saved.id, saved.build))
    (framed : Framed data input s a) (delivered : sent.Tagged token scope service data s c)
    (compressed : GzipFaithful bound c) (receipt : sent.outcome = .ok (.registered key))
    (reopened : SQLite.openService next x = .ok (scope, other) y)
    (asked : decodeRequest query ask = .ok (saved.id, expected))
    (framedRead : Framed page ask d e) (deliveredRead : read.Tagged nonce scope other page d z)
    (compressedRead : GzipFaithful limit z) (native : limit < 2^64)
    (answer : read.outcome =
      .ok (.registered found reported (.terminal .succeeded) (some g)))
    (writes : Session.Transactions config scope service saved.id cut)
    (replacement : ∀ mid, Invoked scope service.submit saved.id saved.build (.registered key) a mid →
      Session.MayRegister allows config scope service saved.id a mid ∧
      Session.Protected allows (cut mid) ∧ (cut mid).Extends (later e))
    (reads : Session.Transactions next scope other saved.id later)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked scope other.observe saved.id expected
      (.registered found reported (.terminal .succeeded) (some g)) e mid →
      Session.PageRows next scope other saved.id found point mid) :
    token = sent.challenge ∧ nonce = read.challenge ∧
      found = key ∧ reported = saved.build ∧ point.held key g.operation = g.chargeHeld ∧
      ∃ before after bytes entry offer,
        Session.RegistrationSource allows config scope service saved.id saved.build key bytes a before ∧
        Session.Approved allows saved.id bytes key ∧
        recorded (cut before).model (Session.directIntent saved.id bytes) key ∧
        Session.Compared next scope other saved.id saved.build key bytes entry g offer e after ∧
        offer.operation = g.operation ∧ Session.SuccessfulOffer point.ledger key g offer :=
  Received.success_after_submit sent read opened request framed delivered compressed receipt
    reopened asked framedRead deliveredRead compressedRead native answer writes replacement
    reads history projection rows

end Hydra.SystemLaws.Queue.BuildIngress.TransportRefinement
