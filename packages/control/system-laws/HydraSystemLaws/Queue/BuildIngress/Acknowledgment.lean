module

public import Grpc.Client
public import HydraCompletionApi.Completion
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueueRpcLaws.BuildIngress
public import HydraQueueLaws.Registry.RealizationInventory
public import HydraTransportLaws.Grpc.Reply
public import HydraQueueSQLite.BuildIngress
public import HydraSystemLaws.Queue.BuildIngress.Binding
public import HydraSystemLaws.Queue.BuildIngress.Correlation
public import HydraSystemLaws.Queue.BuildIngress.Grant
public import HydraQueueRpcLaws.BuildIngress.Grpc
public import HydraSystemLaws.Queue.BuildIngress.SQLite
public import HydraQueueRpcLaws.BuildIngress.Served
public import HydraQueueRpc.BuildIngress
public import HydraQueueRpc.BuildIngress.Receive
public import HydraQueueLaws.BuildIngress
import all Grpc.Metadata
import all HydraQueue.DurableQueue.RequestRange
import all HydraQueueRpc.BuildIngress
import all HydraQueueRpc.BuildIngress.Receive
import all HydraQueueRpcLaws.BuildIngress.Grpc
import all HydraQueueRpcLaws.BuildIngress.Served
import all HydraQueueLaws.Registry.RealizationInventory
import all HydraSystemLaws.Queue.BuildIngress.Binding
import all HydraSystemLaws.Queue.BuildIngress.Grant
import all HydraSystemLaws.Queue.BuildIngress.SQLite

/-! The exact item to confirm after a paired SQLite receipt. Matching the
observed inventory to the serving authority is a deployment premise. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Completion (Key)
open Session
open Hydra.WP Std.WP

variable {scope : Scope} {service : Service} {config : Lean.Json}
  {a b u v : World} {input : ByteArray} {messages : Array ByteArray}
  {reply : Grpc.CallResult} {key : Key}

private theorem observe_representable {result : Observation} {id : Identity} {expected : Option Key}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (called : Invoked scope service.observe id expected result a b) :
    Observe.Representable result := by
  cases result with
  | absent | keyMismatch => trivial
  | registered =>
    obtain ⟨localBuild, digest, dec, _, enc⟩ := registered_local configured called
    exact ⟨localBuild, digest, dec, enc⟩

/-- A registered Submit receipt is backed by the actual configured operation.
The frozen bytes, including any winning placements, select the inventory check. -/
public theorem submit_binding
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages
      reply.message reply.status a b)
    (accepted : acceptReceipt input reply = some (.registered key)) :
    ∃ id build bytes, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build (.registered key) a b ∧
      SubmittedBy config scope service id build key bytes a b ∧ Confirmation id bytes key := by
  obtain ⟨_, id, build, decoded, called⟩ := accepted_result sent ran accepted
  obtain ⟨bytes, positive⟩ := submit_origin configured called
  exact ⟨id, build, bytes, decoded, called, positive, confirmation id bytes key⟩

/-- A successful registered Observe came from the indexed binding for this
query and agrees with any expected key. The inventory check concerns the
registration alone. A later decision or grant may differ. -/
public theorem observe_binding {limit : Nat} {build : Build} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit input reply.message =
      some (.registered key build decision grant)) :
    ∃ id expected bytes mid, decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected (.registered key build decision grant) a mid ∧
      (∀ k, expected = some k → k = key) ∧
      ObservedBy config scope service id build key bytes a ∧ Confirmation id bytes key := by
  obtain ⟨request, id, expected, result, mid, rfl, fits, decoded, called, encoded⟩ :=
    observe_ok ran good
  cases Option.some.inj sent
  cases (Observe.roundtrip (observe_representable configured called) fits bounded native encoded).symm.trans accepted
  obtain ⟨agrees, bytes, positive⟩ := observe_origin configured called
  exact ⟨id, expected, bytes, mid, decoded, called, agrees, positive, confirmation id bytes key⟩

open RealizationInventory (Model Registered)
open ReportMaterialization.Runtime (history history_keeps)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.AuthorityCall (Answered)
open Hydra.Transport.Grpc (unaryResult Decoded unaryResult_session)

private theorem recorded_eq {m : Model} {id : Identity} {b₁ b₂ : ByteArray} {k₁ k₂ : Key}
    (h₁ : recorded m (directIntent id b₁) k₁) (h₂ : recorded m (directIntent id b₂) k₂) :
    b₁ = b₂ ∧ k₁ = k₂ := by
  unfold recorded at h₁ h₂
  simpa [directIntent] using h₁.symm.trans h₂

private theorem recovers_iff {saved : Submission} {expected : Option Key} {build : Build} {decision g}
    (agrees : ∀ k, expected = some k → k = key) :
    Recovers saved ⟨saved.id, expected⟩ (⟨saved.id, expected⟩, .registered key build decision g) key ↔
      build = saved.build :=
  ⟨fun ⟨_, _, _, _, e⟩ => (Observation.registered.inj e).2.1,
   fun h => h ▸ ⟨⟨rfl, agrees⟩, rfl, decision, g, rfl⟩⟩

/-- A non-registration response paired to the exact Submit invocation
identifies a refusal trace on that configured service. HTTP success alone
does not identify the invocation or the database history. -/
public theorem submit_refusal {result : Result}
    {response : H2.Response} {limit : Nat} {p q : World}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (received : unaryResult limit response p = .ok reply q)
    (paired : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input]
      reply.message reply.status a b)
    (accepted : acceptReceipt input reply = some result)
    (negative : ∀ k, result ≠ .registered k) :
    Decoded limit response reply.message p q ∧
      reply.message = receipt (echo input) result ∧
      ∃ id build, decodeRequest submission input = .ok (id, build) ∧
        Invoked scope service.submit id build result a b ∧
        RefusedBy config scope service id build result a b := by
  obtain ⟨payload, id, build, decoded, called⟩ := accepted_result rfl paired accepted
  unfold acceptReceipt at accepted
  split at accepted
  · rename_i good
    have frame := (unaryResult_session received).resolve_right fun h => h.1 ((Hydra.Transport.Grpc.status_ok_iff _).mp good)
    exact ⟨frame.2, payload, id, build, decoded, called,
      (refusal_iff configured negative).mp called.2⟩
  · cases accepted

/-- A Submit response may be lost after the handler returns. Pair a later
registered Observe with its own invocation, possibly on another listener.
The provider must place both operations in one reference history. The
earlier cut can already contain the row when Submit was a replay. -/
public theorem observe_after_submit
    {saved : Submission} {expected : Option Key} {ask : ByteArray}
    {other : Service} {next : Lean.Json} {c d x y p q : World}
    {response : H2.Response} {limit : Nat} {found : Key} {build : Build} {decision grant}
    {cut : Model} {calls : List (Nat × RealizationHandoff.SelectedIntent)}
    (opened : SQLite.openService config u = .ok (scope, service) v)
    (parsed : decodeRequest submission input = .ok (saved.id, saved.build))
    (sent : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" #[input]
      (receipt (echo input) (.registered key)) Grpc.Status.ok a b)
    (reopened : SQLite.openService next x = .ok (scope, other) y)
    (asked : decodeRequest query ask = .ok (saved.id, expected))
    (received : unaryResult limit response p = .ok reply q)
    (paired : Ran scope other "/hydra.adhoc.v1.BuildIngress/Observe" #[ask]
      reply.message reply.status c d)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit ask reply.message =
      some (.registered found build decision grant))
    (submittedAt : ∀ bytes, SubmittedBy config scope service saved.id saved.build key bytes a b →
      recorded cut (directIntent saved.id bytes) key)
    (observedAt : ∀ bytes, ObservedBy next scope other saved.id build found bytes c →
      recorded (history cut calls) (directIntent saved.id bytes) found) :
    let request : Query := ⟨saved.id, expected⟩
    let answer := (request, Observation.registered found build decision grant)
    Invoked scope service.submit saved.id saved.build (.registered key) a b ∧
      Decoded limit response reply.message p q ∧ found = key ∧
      (∃ bytes, SubmittedBy config scope service saved.id saved.build key bytes a b ∧
        ObservedBy next scope other saved.id build found bytes c) ∧
      (∃ mid, Answered (ObservedAt scope other c mid) request (.request request) [answer] answer) ∧
      (Recovers saved request answer key ↔ build = saved.build) := by
  intro request answer
  obtain ⟨wire, id, work, result, single, fits, read, called, encoded⟩ :=
    submit_ok sent rfl
  have eq : input = wire := Option.some.inj (congrArg (·[0]?) single)
  subst wire
  cases parsed.symm.trans read
  have checked := decodeReceipt_iff.mpr ⟨fits, encoded⟩
  have original := (decodeReceipt_iff (input := input) (result := .registered key)).mpr ⟨fits, rfl⟩
  cases Option.some.inj (original.symm.trans checked)
  obtain ⟨first, issued⟩ := submit_origin opened called
  obtain ⟨_, _, second, mid, decoded, invoked, agrees, looked, _⟩ :=
    observe_binding (input := ask) reopened rfl paired good bounded native accepted
  cases asked.symm.trans decoded
  have kept := history_keeps cut calls _ _ (submittedAt first issued)
  obtain ⟨rfl, rfl⟩ := recorded_eq kept (observedAt second looked)
  have frame := (unaryResult_session received).resolve_right fun h => h.1 good
  exact ⟨called, frame.2, rfl, ⟨first, issued, looked⟩,
    ⟨mid, observe_answered (q := request) reopened invoked _⟩, recovers_iff agrees⟩

/-- Compare one received grant to a previously registered intent, including
a winning Submit whose receipt was lost. Registration history connects the
two cuts. The decision page supplies the placement and receipt at one index. -/
public theorem observe_grant
    {id : Identity} {expected : Option Key} {bytes : ByteArray}
    {response : H2.Response} {limit : Nat} {p q : World}
    {found : Key} {build : Build} {decision} {g : Grant}
    {cut : Model} {calls : List (Nat × RealizationHandoff.SelectedIntent)}
    (opened : SQLite.openService config u = .ok (scope, service) v)
    (asked : decodeRequest query input = .ok (id, expected))
    (received : unaryResult limit response p = .ok reply q)
    (paired : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input]
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit input reply.message =
      some (.registered found build decision (some g)))
    (earlier : recorded cut (directIntent id bytes) key)
    (observedAt : ∀ frozen, ObservedBy config scope service id build found frozen a →
      recorded (history cut calls) (directIntent id frozen) found) :
    Decoded limit response reply.message p q ∧ id.toScope = scope ∧ found = key ∧
      decision ≠ .unknown ∧
      (∀ k, expected = some k → k = key) ∧
      ∃ mid entry offer,
        Invoked scope service.observe id expected (.registered key build decision (some g)) a mid ∧
        Compared config scope service id build key bytes entry g offer a mid ∧
        offer.operation = g.operation ∧ entry.assignment = some g.assignment ∧
        entry.observe = decision := by
  obtain ⟨_, _, _, mid, decoded, invoked, agrees, _, _⟩ :=
    observe_binding (input := input) opened rfl paired good bounded native accepted
  cases asked.symm.trans decoded
  obtain ⟨frozen, entry, offer, read, checked, op, assignment, result⟩ := grant_read opened invoked
  have kept := history_keeps cut calls _ _ earlier
  obtain ⟨rfl, rfl⟩ := recorded_eq kept (observedAt frozen read)
  have frame := (unaryResult_session received).resolve_right fun h => h.1 good
  refine ⟨frame.2, invoked.1, rfl, ?_, agrees, mid, entry, offer, invoked, checked, op, assignment, result⟩
  rw [← result]
  cases entry with
  | unknown => cases assignment
  | pending | terminal => intro impossible; cases impossible

/-- A paired, accepted terminal success selects the originally issued
dispatch when the binding and grant reads reflect their respective histories. -/
public theorem observe_success
    {id : Identity} {expected : Option Key} {bytes : ByteArray}
    {response : H2.Response} {limit : Nat} {p q : World}
    {found : Key} {build : Build} {g : Grant}
    {cut : Model} {calls : List (Nat × RealizationHandoff.SelectedIntent)}
    (opened : SQLite.openService config u = .ok (scope, service) v)
    (asked : decodeRequest query input = .ok (id, expected))
    (received : unaryResult limit response p = .ok reply q)
    (paired : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" #[input]
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit input reply.message =
      some (.registered found build (.terminal .succeeded) (some g)))
    (earlier : recorded cut (directIntent id bytes) key)
    (observedAt : ∀ frozen, ObservedBy config scope service id build found frozen a →
      recorded (history cut calls) (directIntent id frozen) found)
    {ledger : Hydra.Completion.GrantRecovery.State UInt64 UInt64 String}
    (reachable : Relation.ReflTransGen Hydra.Completion.GrantRecovery.State.Step .empty ledger)
    (faithful : ∀ mid, Invoked scope service.observe id expected
      (.registered key build (.terminal .succeeded) (some g)) a mid →
      Reflects config scope service id build key bytes ledger a mid) :
    Decoded limit response reply.message p q ∧ id.toScope = scope ∧ found = key ∧
      (∀ k, expected = some k → k = key) ∧
      ∃ mid entry offer,
        Invoked scope service.observe id expected
          (.registered key build (.terminal .succeeded) (some g)) a mid ∧
        Compared config scope service id build key bytes entry g offer a mid ∧
        offer.operation = g.operation ∧ SuccessfulOffer ledger key g offer := by
  obtain ⟨frame, scopeEq, same, _, agrees, mid, entry, offer, invoked, checked, op, assignment, terminal⟩ :=
    observe_grant opened asked received paired good bounded native accepted earlier observedAt
  exact ⟨frame, scopeEq, same, agrees, mid, entry, offer, invoked, checked, op,
    checked.successful op assignment terminal (faithful mid invoked) reachable⟩

open DurableQueue (firstRealization lastRealization)

/-- Two independent allocators can register the same scoped token at the
same key with different evidence. No single history explains both rows. -/
public theorem split_registration (id : Identity) (left right : ByteArray) (different : left ≠ right) :
    let start : Model := .empty firstRealization.toNat
    let limit := lastRealization.toNat + 1
    let k : Key := ⟨firstRealization, 0⟩
    let row := fun bytes => (directIntent id bytes, k)
    Registered start [(limit, directIntent id left)] (row left) ∧
      Registered start [(limit, directIntent id right)] (row right) ∧
      ¬ ∃ state calls, Registered state calls (row left) ∧ Registered state calls (row right) := by
  intro start limit k row
  have fresh (bytes : ByteArray) :
      Registered start [(limit, directIntent id bytes)] (row bytes) := by
    have room : start.next < limit ∧ start.next < UInt64.size := by
      change firstRealization.toNat < lastRealization.toNat + 1 ∧ firstRealization.toNat < UInt64.size
      exact ⟨by decide +kernel, firstRealization.toNat_lt⟩
    exact ⟨[], limit, _, [], rfl, start.ensure_fresh limit (directIntent id bytes) rfl room⟩
  exact ⟨fresh left, fresh right, fun ⟨_, _, one, two⟩ => different (same_binding one two).1⟩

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

/-- Reusing an HTTP/2 stream number after reconnect cannot splice in the
previous attempt's response, even for a byte-identical retry. -/
public theorem wrong_handle (call : Pending) (different : source ≠ call.handle) :
    call.accept source limit response reply = none := by
  simp [Pending.accept, different]

/-- The received frame selects this particular callback, including its
method, service and IO boundaries. An echo alone cannot supply this fact. -/
public theorem Delivered.paired {result : i.method.Reply}
    (delivery : Delivered routes i h source response)
    (received : (i.pending h).receive source limit response p = .ok (some result) q) :
    source = h ∧ ∃ reply : Grpc.CallResult, Decoded limit response reply.message p q ∧
      Ran i.scope i.service ("/hydra.adhoc.v1.BuildIngress/" ++ i.method.name)
        #[i.input] reply.message Grpc.Status.ok i.before i.after ∧
      i.method.decode limit i.input reply.message = some result := by
  unfold Pending.receive at received
  obtain ⟨reply, mid, unary, finish⟩ := EIO.bind_ok received
  have ⟨accepted, rfl⟩ : (i.pending h).accept source limit response reply = some result ∧ mid = q := by
    apply Triple.of_ok finish
    set_option experimental.vcgen true in vcgen <;> assumption
  unfold Invocation.pending Pending.accept at accepted
  split at accepted
  case isFalse => cases accepted
  rename_i checks
  obtain ⟨same, body, good⟩ := checks
  change source = h at same
  subst source
  have frame := (unaryResult_session unary).resolve_right fun bad =>
    bad.1 ((Hydra.Transport.Grpc.status_ok_iff _).mp good)
  obtain ⟨j, owned, called⟩ := delivery.callback
  cases Option.some.inj (delivery.sent.symm.trans owned)
  rw [body, delivery.headers, delivery.trailers] at called
  refine ⟨rfl, reply, frame.2, ?_, accepted⟩
  cases method : i.method <;> rw [method] at called
  · exact (submit_served_iff h.stream i.framed).mp called
  · exact (observe_served_iff h.stream i.framed).mp called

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
  cases i
  cases method
  obtain ⟨same, _, _, ran, decoded⟩ := delivery.paired received
  obtain ⟨_, id, build, actual, single, fits, parsed, called, encoded⟩ := submit_ok ran rfl
  cases Option.some.inj (congrArg (·[0]?) single)
  have checked := decodeReceipt_iff.mpr ⟨fits, encoded⟩
  cases Option.some.inj (checked.symm.trans decoded)
  exact ⟨same, ⟨id, build⟩, parsed, submit_answered called _⟩

/-- Observe has its own physical invocation, including when the original
Submit had no reply. This covers absence and key mismatch as well. -/
public theorem Delivered.observe {outcome : Observation}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : SQLite.openService config u = .ok (i.scope, i.service) v)
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some outcome) q)
    (native : limit < 2^64) :
    source = h ∧ ∃ request : Query, ∃ mid,
      decodeRequest query i.input = .ok (request.id, request.expected) ∧
      Answered (ObservedAt i.scope i.service i.before mid)
        request (.request request) [(request, outcome)] (request, outcome) := by
  cases i
  cases method
  obtain ⟨same, reply, _, ran, decoded⟩ := delivery.paired received
  obtain ⟨_, id, expected, actual, mid, single, fits, parsed, called, encoded⟩ := observe_ok ran rfl
  cases Option.some.inj (congrArg (·[0]?) single)
  have bounded : reply.message.size ≤ limit := by
    change Observe.decodeAnswer limit _ reply.message = some outcome at decoded
    unfold Observe.decodeAnswer at decoded
    by_contra bad
    simp [bad] at decoded
  cases Option.some.inj ((Observe.roundtrip (observe_representable configured called) fits bounded native encoded).symm.trans decoded)
  exact ⟨same, ⟨id, expected⟩, mid, parsed, observe_answered configured called _⟩

open Hydra.Protocol.AuthorityCall (answered_iff)

variable {cut : World → Snapshot} {allows : Key → Identity → Lean.Json → Prop}

/-- Bind a delivered receipt to the checked prefix at callback return.
Permission concerns this writer when its ensure succeeds. An indexed
winner needs the original policy, which can predate this listener. -/
public theorem Delivered.registered {saved : Submission}
    (delivery : Delivered routes i h source response)
    (method : i.method = .submit)
    (configured : SQLite.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest submission i.input = .ok (saved.id, saved.build))
    (received : (Pending.mk h .submit i.input).receive source limit response p =
      .ok (some (.registered key)) q)
    (sql : Transactions config i.scope i.service saved.id cut)
    (permitted : MayRegister allows config i.scope i.service saved.id i.before i.after)
    (prior : Protected allows (cut i.after)) :
    source = h ∧ (cut i.before).Extends (cut i.after) ∧
      ∃ bytes, RegistrationSource allows config i.scope i.service saved.id saved.build key bytes
        i.before i.after ∧ Approved allows saved.id bytes key ∧
        recorded (cut i.after).model (directIntent saved.id bytes) key := by
  obtain ⟨same, ⟨id, work⟩, decoded, answered⟩ := delivery.submit method received
  cases request.symm.trans decoded
  obtain ⟨bytes, trace⟩ := submit_origin configured (answered_iff.mp answered).2.2
  obtain ⟨later, registered⟩ := trace.retained sql
  exact ⟨same, later, bytes, trace.source permitted,
    prior _ _ _ ((ReportMaterialization.Inventory.check_exact (cut i.after).checked _ _).mp registered),
    registered⟩

/-- Recovery from any committed prefix, including a commit before a cut.
The replacement's first index read must extend that prefix. Delivery is
independent of whether the earlier listener managed to send a receipt. -/
public theorem Delivered.recovered {saved : Submission} {expected : Option Key} {early : Snapshot}
    {bytes : ByteArray} {found : Key} {build : Build} {decision g}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : SQLite.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest query i.input = .ok (saved.id, expected))
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some (.registered found build decision g)) q)
    (native : limit < 2^64)
    (committed : recorded early.model (directIntent saved.id bytes) key)
    (linked : early.Extends (cut i.before))
    (sql : Transactions config i.scope i.service saved.id cut)
    (policies : ∀ t, Protected allows (cut t)) :
    let ask : Query := ⟨saved.id, expected⟩
    let answer := (ask, Observation.registered found build decision g)
    source = h ∧ found = key ∧ Approved allows saved.id bytes key ∧
      (Recovers saved ask answer key ↔ build = saved.build) ∧
      (∃ t, (cut t).model.Valid ∧ ∀ upper,
        (cut t).model.ensure upper (directIntent saved.id bytes) = (.registered key, (cut t).model)) ∧
      ∃ mid, Invoked i.scope i.service.observe saved.id expected answer.2 i.before mid ∧
        ObservedBy config i.scope i.service saved.id build found bytes i.before := by
  intro ask answer
  obtain ⟨same, ⟨id, want⟩, mid, decoded, answered⟩ :=
    delivery.observe method configured received native
  cases request.symm.trans decoded
  have called := (answered_iff.mp answered).2.2
  obtain ⟨matchesKey, frozen, trace⟩ := observe_origin configured called
  obtain ⟨t, extendsRead, seen⟩ := trace.retained sql
  have continued := linked.trans extendsRead
  have kept := continued.keeps committed
  obtain ⟨valid, approval, replayed⟩ := Snapshot.confirmed (policies t) committed continued
  obtain ⟨rfl, rfl⟩ := recorded_eq kept seen
  exact ⟨same, rfl, approval, recovers_iff matchesKey, ⟨t, valid, replayed⟩, mid, called, trace⟩

private theorem page_success {config scope service id build key bytes entry g offer a mid}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (checked : Compared config scope service id build key bytes entry g offer a mid)
    (op : offer.operation = g.operation) (assignment : entry.assignment = some g.assignment)
    (terminal : entry.observe = .terminal .succeeded)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (pageRows : PageRows config scope service id key point mid) :
    point.held key g.operation = g.chargeHeld ∧ SuccessfulOffer point.ledger key g offer := by
  obtain ⟨_, _, page, _, _⟩ := checked.claimant op
  exact ⟨(DecisionPage.exact page pageRows).2.1 g rfl,
    checked.successful op assignment terminal (pageRows.reflects _ _ _) (GrantCut.reachable history projection)⟩

/-- A registered reply, even without a winner, reads the decision and
all offer comparisons at one cut of a worker history. The charge flag
comes from that same page. -/
public theorem Delivered.decision {id : Identity} {expected : Option Key} {build : Build} {decision g}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : SQLite.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest query i.input = .ok (id, expected))
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some (.registered key build decision g)) q)
    (native : limit < 2^64)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked i.scope i.service.observe id expected
      (.registered key build decision g) i.before mid →
      PageRows config i.scope i.service id key point mid) :
    source = h ∧ Relation.ReflTransGen Hydra.Completion.GrantRecovery.State.Step .empty point.ledger ∧
    (point.ledger.authority key).observe = decision ∧
    (∀ grant, g = some grant → point.held key grant.operation = grant.chargeHeld) ∧
    ∃ mid bytes entry offers reads,
      DecisionPage config i.scope i.service id build key bytes entry g offers reads i.before mid ∧
      reads = offers.toList.map fun offer =>
        ((), offer.operation, point.ledger.lookupGrantReceipt key offer.operation
          ⟨offer.claimant, none, offer.descriptor⟩) := by
  obtain ⟨same, ⟨who, want⟩, mid, decoded, answered⟩ :=
    delivery.observe method configured received native
  cases request.symm.trans decoded
  have called := (answered_iff.mp answered).2.2
  obtain ⟨bytes, entry, offers, reads, page, status, _⟩ := decision_read configured called
  obtain ⟨authority, charged, allReads⟩ := page.exact (rows mid called)
  exact ⟨same, GrantCut.reachable history projection,
    (congrArg Hydra.Completion.Authorized.Entry.observe authority).trans status,
    charged, mid, bytes, entry, offers, reads, page, allReads⟩

/-- Recover one successful dispatch after a cut, even on a replacement
listener. The earlier evidence is the exact direct row at commit, not a
delivered Submit receipt. A successful dispatch does not imply retention. -/
public theorem Delivered.success {saved : Submission} {expected : Option Key} {early : Snapshot}
    {bytes : ByteArray} {found : Key} {g : Grant}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
    (delivery : Delivered routes i h source response)
    (method : i.method = .observe)
    (configured : SQLite.openService config u = .ok (i.scope, i.service) v)
    (request : decodeRequest query i.input = .ok (saved.id, expected))
    (received : (Pending.mk h .observe i.input).receive source limit response p =
      .ok (some (.registered found saved.build (.terminal .succeeded) (some g))) q)
    (native : limit < 2^64)
    (committed : recorded early.model (directIntent saved.id bytes) key)
    (linked : early.Extends (cut i.before))
    (sql : Transactions config i.scope i.service saved.id cut)
    (policies : ∀ t, Protected allows (cut t))
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked i.scope i.service.observe saved.id expected
      (.registered found saved.build (.terminal .succeeded) (some g)) i.before mid →
      PageRows config i.scope i.service saved.id found point mid) :
    source = h ∧ found = key ∧ Approved allows saved.id bytes key ∧
      point.held key g.operation = g.chargeHeld ∧
      ∃ mid entry offer, Compared config i.scope i.service saved.id saved.build key bytes
        entry g offer i.before mid ∧ offer.operation = g.operation ∧
        SuccessfulOffer point.ledger key g offer := by
  obtain ⟨same, rfl, approval, _, _, mid, invoked, _⟩ :=
    delivery.recovered method configured request received native committed linked sql policies
  obtain ⟨frozen, entry, offer, looked, checked, op, assignment, terminal⟩ := grant_read configured invoked
  obtain ⟨_, later, seen⟩ := looked.retained sql
  have kept := (linked.trans later).keeps committed
  obtain ⟨rfl, _⟩ := recorded_eq kept seen
  obtain ⟨charge, succ⟩ := page_success checked op assignment terminal history projection (rows mid invoked)
  exact ⟨same, rfl, approval, charge, mid, entry, offer, checked, op, succ⟩

/-- Two intact native callbacks, possibly on different listeners and with
different approvals. The registration history connects the two transactions.
The decision page is read at one cut of a reachable worker history. Neither
the returned build nor the returned key is assumed to match the receipt. -/
public theorem Received.success_after_submit {saved : Submission} {expected : Option Key}
    {found : Key} {reported : Build} {g : Grant} {next : Lean.Json} {other : Service}
    {first second : Client} {bound : Nat} {ask data page token nonce : ByteArray}
    {s c d e x y z : World} {later : World → Snapshot}
    {point : GrantCut} {worker : Hydra.Agent.ExecutionAuthority.CompletionHistory.Ledger}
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
    (writes : Transactions config scope service saved.id cut)
    (replacement : ∀ mid, Invoked scope service.submit saved.id saved.build (.registered key) a mid →
      MayRegister allows config scope service saved.id a mid ∧
      Protected allows (cut mid) ∧ (cut mid).Extends (later e))
    (reads : Transactions next scope other saved.id later)
    (history : Relation.ReflTransGen Hydra.Agent.ExecutionAuthority.CompletionHistory.Step .empty worker)
    (projection : worker.authority = point.ledger)
    (rows : ∀ mid, Invoked scope other.observe saved.id expected
      (.registered found reported (.terminal .succeeded) (some g)) e mid →
      PageRows next scope other saved.id found point mid) :
    token = sent.challenge ∧ nonce = read.challenge ∧
      found = key ∧ reported = saved.build ∧ point.held key g.operation = g.chargeHeld ∧
      ∃ before after bytes entry offer,
        RegistrationSource allows config scope service saved.id saved.build key bytes a before ∧
        Approved allows saved.id bytes key ∧
        recorded (cut before).model (directIntent saved.id bytes) key ∧
        Compared next scope other saved.id saved.build key bytes entry g offer e after ∧
        offer.operation = g.operation ∧ SuccessfulOffer point.ledger key g offer := by
  obtain ⟨⟨id, work⟩, before, decoded, submitted⟩ :=
    sent.tagged_submit framed delivered compressed receipt
  cases request.symm.trans decoded
  have issued := (answered_iff.mp submitted).2.2.2
  obtain ⟨bytes, original⟩ := submit_origin opened issued
  obtain ⟨_, committed⟩ := original.retained writes
  obtain ⟨permit, protectedRows, linked⟩ := replacement before issued
  obtain ⟨⟨who, want⟩, after, parsed, observed⟩ :=
    read.tagged_observe reopened framedRead deliveredRead compressedRead native answer
  cases asked.symm.trans parsed
  have invoked := (answered_iff.mp observed).2.2.2
  obtain ⟨frozen, entry, offer, looked, checked, op, assignment, terminal⟩ := grant_read reopened invoked
  obtain ⟨_, extended, seen⟩ := looked.retained reads
  have kept := (linked.trans extended).keeps committed
  obtain ⟨rfl, rfl⟩ := recorded_eq kept seen
  cases original.same_build looked
  obtain ⟨charge, succ⟩ := page_success checked op assignment terminal history projection (rows after invoked)
  exact ⟨(sent.owner delivered).1, (read.owner deliveredRead).1, rfl, rfl, charge,
    before, after, _, entry, offer, original.source permit,
    protectedRows _ _ _ ((ReportMaterialization.Inventory.check_exact (cut before).checked _ _).mp committed),
    committed, checked, op, succ⟩

end Hydra.Controller.BuildIngress.Native
