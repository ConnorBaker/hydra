import Batteries.Tactic.OpenPrivate
import Grpc.Client
import HydraCompletionApi.Completion
import HydraQueue.BuildIngress
import HydraQueue.DurableQueue.RequestRange
import HydraQueueLaws.BuildIngress
import HydraRegistryLaws.RealizationInventory
import HydraTransport.Grpc.Reply
import HydraQueueSQLite.BuildIngress
import HydraQueueLaws.BuildIngress.Binding
import HydraQueueLaws.BuildIngress.Grant
import HydraQueueLaws.BuildIngress.Grpc
import HydraQueueLaws.BuildIngress.SQLite
import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Receive

/-! The exact item to confirm after a paired SQLite receipt. Matching the
observed inventory to the serving authority is a deployment premise. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Completion (Key)
open Session
open private decodeRequest submission query from HydraQueueRpc.BuildIngress

local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {config : Lean.Json}
  {a b u v : World} {input : ByteArray} {messages : Array ByteArray}
  {reply : Grpc.CallResult} {key : Key}

/-- A registered Submit receipt is backed by the actual configured operation.
The frozen bytes, including any winning placements, select the inventory check. -/
theorem submit_binding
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
theorem observe_binding {limit : Nat} {build : Build} {decision grant}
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
  have same : request = input := Option.some.inj sent
  subst request
  have supported : Observe.Representable result := by
    cases result with
    | absent | keyMismatch => trivial
    | registered =>
      obtain ⟨noneHere, digest, dec, _, enc⟩ := registered_local configured called
      exact ⟨noneHere, digest, dec, enc⟩
  cases (Observe.roundtrip supported fits bounded native encoded).symm.trans accepted
  obtain ⟨agrees, bytes, positive⟩ := observe_origin configured called
  exact ⟨id, expected, bytes, mid, decoded, called, agrees, positive, confirmation id bytes key⟩

open RealizationInventory (Model Registered)
open ReportMaterialization.Runtime (history history_keeps)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.AuthorityCall (Answered)
open Hydra.Transport.Grpc (unaryResult Decoded unaryResult_session)

/-- A non-registration response paired to the exact Submit invocation
identifies a refusal trace on that configured service. HTTP success alone
does not identify the invocation or the database history. -/
theorem submit_refusal {result : Result}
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
theorem observe_after_submit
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
  have seen := observedAt second looked
  unfold recorded at kept seen
  have same : first = second ∧ key = found := by
    simpa [directIntent] using kept.symm.trans seen
  obtain ⟨rfl, rfl⟩ := same
  have frame := (unaryResult_session received).resolve_right fun h => h.1 good
  refine ⟨called, frame.2, rfl, ⟨first, issued, looked⟩,
    ⟨mid, observe_answered (q := request) reopened invoked _⟩, ?_⟩
  constructor
  · rintro ⟨_, _, _, _, h⟩
    exact (Observation.registered.inj h).2.1
  · rintro rfl
    exact ⟨⟨rfl, agrees⟩, rfl, decision, grant, rfl⟩

/-- Compare one received grant to a previously registered intent, including
a winning Submit whose receipt was lost. Registration history connects the
two cuts. The decision page supplies the placement and receipt at one index. -/
theorem observe_grant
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
  have seen := observedAt frozen read
  unfold recorded at kept seen
  have same : bytes = frozen ∧ key = found := by
    simpa [directIntent] using kept.symm.trans seen
  obtain ⟨rfl, rfl⟩ := same
  have frame := (unaryResult_session received).resolve_right fun h => h.1 good
  refine ⟨frame.2, invoked.1, rfl, ?_, agrees, mid, entry, offer, invoked, checked, op, assignment, result⟩
  rw [← result]
  cases entry with
  | unknown => cases assignment
  | pending | terminal => intro impossible; cases impossible

/-- A paired, accepted terminal success selects the originally issued
dispatch when the binding and grant reads reflect their respective histories. -/
theorem observe_success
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
theorem split_registration (id : Identity) (left right : ByteArray) (different : left ≠ right) :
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

end Hydra.Controller.BuildIngress.Native
