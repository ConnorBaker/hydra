module

public import HydraNotifications.Notifications.Runtime
public import HydraSessions.RequestReply
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraSessions.RequestReply
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Delivery into an independently owned recipient inbox. A receipt
identifies the deposited occurrence. The authority for acceptance is a
matching read at the recipient. Its later use of the message is separate.

The caller selects the recipient's store, distinct from the sender's, and
scopes identifiers across all senders sharing that inbox. Replacement
must preserve this history. The receipt alone cannot establish any of
these premises. -/

namespace Hydra.Controller.Notifications.Inbox

open Hydra.Protocol

variable {Id Destination Payload Evidence : Type}
local notation "Row" => Occurrence Id Destination Payload
local notation "DestinationStore" => Store Id Destination Payload Evidence
local notation "Token" => ST.Internal.Void IO.RealWorld

variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]

/-- Deposit a message, or recover the evidence of an earlier deposit.
Check the exact occurrence against a fresh read even on replay. -/
public def receiver (inbox : DestinationStore) : Receiver Id Destination Payload Row where
  deliver row := do
    match ← inbox.record row with
    | .recorded | .replayed => return some row
    | .conflict | .unknown => return none
  verify row receipt := do
    if row ≠ receipt then return false
    let some entry ← inbox.lookup row.id | return false
    return decide (entry.binding = row.binding)

variable {sender : Store Id Destination Payload (Occurrence Id Destination Payload)}
    {inbox : Store Id Destination Payload Evidence} {row receipt : Occurrence Id Destination Payload}
    {s t : Token} {reply : WriteResult}

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] in
/-- A receipt matches the original request and the recipient's retained
binding, independently of any later processing at that recipient. -/
public def Accepts (observed : Option (Entry Destination Payload Evidence)) (row receipt : Row) : Prop :=
  row = receipt ∧ ∃ downstream, observed = some ⟨row.binding, downstream⟩

/-- Every positive verification looked up the submitted binding in the
recipient inbox. A receipt for another occurrence cannot pass. -/
public theorem verified_iff :
    (receiver inbox).verify row receipt s = .ok true t ↔
      ∃ observed, inbox.lookup row.id s = .ok observed t ∧ Accepts observed row receipt := by
  simp only [receiver]
  split
  · rename_i wrong
    exact ⟨(fun h => by cases h), fun ⟨_, _, eq, _⟩ => (wrong eq).elim⟩
  rename_i same
  have same' := of_not_not same
  constructor
  · intro run
    obtain ⟨entry, u, read, rest⟩ := EST.bind_ok.mp run
    cases entry with
    | none => cases rest
    | some entry =>
      obtain ⟨binding, downstream⟩ := entry
      change EST.Out.ok (decide (binding = row.binding)) u = EST.Out.ok true t at rest
      injection rest with bind time
      subst u
      have eq := of_decide_eq_true bind
      exact ⟨_, read, same', downstream, by rw [eq]⟩
  · rintro ⟨_, read, _, downstream, rfl⟩
    exact EST.bind_ok.mpr ⟨_, t, read, by simp; rfl⟩

/-- An acknowledgement result requires the exact sender binding, recipient
admission or replay, a confirming read there, and submission of this row
as evidence to the sender. The sender's reply can be a refusal. -/
public theorem attempt_iff :
    attempt sender (receiver inbox) row s = .ok (.acknowledgement reply) t ↔
      ∃ a b c status downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
        inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
        sender.acknowledge row row c = .ok reply t := by
  rw [Runtime.acknowledgement_iff]
  constructor
  · rintro ⟨a, b, c, evidence, found, sent, checked, ack⟩
    obtain ⟨_, read, rfl, downstream, rfl⟩ := verified_iff.mp checked
    obtain ⟨status, u, issued, rest⟩ := EST.bind_ok.mp sent
    cases status <;> cases rest
    · exact ⟨a, b, c, _, downstream, found, issued, .inl rfl, read, ack⟩
    · exact ⟨a, b, c, _, downstream, found, issued, .inr rfl, read, ack⟩
  · rintro ⟨a, b, c, status, downstream, found, issued, success, read, ack⟩
    refine ⟨a, b, c, row, found, ?_, verified_iff.mpr ⟨_, read, rfl, downstream, rfl⟩, ack⟩
    exact EST.bind_ok.mpr ⟨status, b, issued, by rcases success with rfl | rfl <;> rfl⟩

/-- Losing a recipient write reply propagates the error, without this invocation reaching
the sender acknowledgement. This observation alone cannot decide admission. -/
public theorem interrupted {a : Token} {error : IO.Error}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (lost : inbox.record row a = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  unfold attempt
  refine EST.bind_error.mpr (.inr ⟨_, a, pending, ?_⟩)
  simp only [ne_eq, not_true_eq_false, ite_false]
  exact EST.bind_error.mpr (.inl (EST.bind_error.mpr (.inl lost)))

/-- Even after an answered deposit, the confirming read can fail. The row
returns that exact error at the read boundary without calling the sender
acknowledgement. This includes a deposit that replied with replay. -/
public theorem confirmation_error {a b : Token} {error : IO.Error} {status : WriteResult}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (deposit : inbox.record row a = .ok status b)
    (accepted : status = .recorded ∨ status = .replayed)
    (lost : inbox.lookup row.id b = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  have delivered : (receiver inbox).deliver row a = .ok (some row) b :=
    EST.bind_ok.mpr ⟨status, b, deposit, by rcases accepted with rfl | rfl <;> rfl⟩
  have failed : (receiver inbox).verify row row b = .error error t := by
    simp only [receiver, ne_eq, not_true_eq_false, ite_false]
    exact EST.bind_error.mpr (.inl lost)
  unfold attempt
  refine EST.bind_error.mpr (.inr ⟨_, a, pending, ?_⟩)
  simp only [ne_eq, not_true_eq_false, ite_false]
  exact EST.bind_error.mpr (.inr ⟨_, b, delivered, EST.bind_error.mpr (.inl failed)⟩)

/-- After a matching sender lookup, a deposit answered according to the
recipient model can decline evidence exactly for a conflicting binding.
The attempt then ends at that write, before verification. -/
public theorem no_receipt_iff {before : State Id Destination Payload Evidence} {a b : Token}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row).1 b) :
    attempt sender (receiver inbox) row s = .ok .noReceipt t ↔
      t = b ∧ ∃ entry, before row.id = some entry ∧ entry.binding ≠ row.binding := by
  unfold attempt
  erw [EST.bind_ok]
  constructor
  · rintro ⟨_, _, found, sent⟩
    cases pending.symm.trans found
    simp only [ne_eq, not_true_eq_false, ite_false] at sent
    obtain ⟨_ | evidence, u, admitted, rest⟩ := EST.bind_ok.mp sent
    · cases rest
      obtain ⟨_, _, written, answer⟩ := EST.bind_ok.mp admitted
      cases record.symm.trans written
      cases hit : before row.id with
      | none => simp [State.record, hit] at answer; cases answer
      | some entry =>
        by_cases eq : entry.binding = row.binding
        · simp [State.record, hit, eq] at answer
          cases answer
        · simp [State.record, hit, eq] at answer
          cases answer
          exact ⟨rfl, entry, rfl, eq⟩
    · obtain ⟨_ | _, _, _, last⟩ := EST.bind_ok.mp rest
      · cases last
      obtain ⟨_, _, _, impossible⟩ := EST.bind_ok.mp last
      cases impossible
  · rintro ⟨rfl, entry, hit, wrong⟩
    refine ⟨_, a, pending, ?_⟩
    simp only [ne_eq, not_true_eq_false, ite_false]
    refine EST.bind_ok.mpr ⟨none, _, ?_, rfl⟩
    rw [before.record_known row entry hit, ite_eq_right wrong] at record
    exact EST.bind_ok.mpr ⟨.conflict, _, record, rfl⟩

variable [DecidableEq Evidence]

/-- Once admitted, an occurrence remains present through every modeled
update, including processing at the recipient or conflicting submissions. -/
public theorem present {initial later : State Id Destination Payload Evidence}
    (known : ∃ receipt, initial row.id = some ⟨row.binding, receipt⟩)
    (steps : Relation.ReflTransGen Runtime.Update initial later) :
    ∃ receipt, later row.id = some ⟨row.binding, receipt⟩ := by
  induction steps with
  | refl => exact known
  | tail _ step ih =>
    obtain ⟨prior, hit⟩ := ih
    cases step with
    | record other =>
      refine ⟨prior, ?_⟩
      by_cases same : other.id = row.id
      · simp [State.record, same, hit]
      · unfold State.record
        split <;> simp [Function.update, Ne.symm same, hit]
    | acknowledge other value =>
      by_cases same : other.id = row.id
      · simp [State.acknowledge, same, hit]
        split
        · cases prior <;> simp [hit, Function.update]
        · exact ⟨_, hit⟩
      · refine ⟨prior, ?_⟩
        unfold State.acknowledge
        repeat split <;> try simp [Function.update, Ne.symm same, hit]

/-- Suppose a lost recipient reply followed an actual admission. After
replacement a retry can submit the same evidence without another deposit.
Both handlers may change. The caller supplies the two histories in order,
including a sender write to a still pending or identically acknowledged
entry. No equality of handler identities or transport sessions is needed. -/
public theorem recover
    {previous : Store Id Destination Payload (Occurrence Id Destination Payload)}
    {original : Store Id Destination Payload Evidence}
    {initial before checked : State Id Destination Payload Evidence}
    {writing later : State Id Destination Payload (Occurrence Id Destination Payload)}
    {start looked failed a b c : Token} {cause : IO.Error}
    (first : previous.lookup row.id start = .ok (some ⟨row.binding, none⟩) looked)
    (lost : original.record row looked = .error cause failed)
    (fresh : initial row.id = none)
    (history : Relation.ReflTransGen Runtime.Update (initial.record row).2 before)
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row).1 b)
    (interleaved : Relation.ReflTransGen Runtime.Update (before.record row).2 checked)
    (lookup : inbox.lookup row.id b = .ok (checked row.id) c)
    (eligible : writing row.id = some ⟨row.binding, none⟩ ∨
      writing row.id = some ⟨row.binding, some row⟩)
    (responded : sender.acknowledge row row c = .ok (writing.acknowledge row row).1 t)
    (preserved : Relation.ReflTransGen Runtime.Update (writing.acknowledge row row).2 later) :
    attempt previous (receiver original) row start = .error cause failed ∧
    before.record row = (.replayed, before) ∧
    inbox.record row a = .ok .replayed b ∧
    (∃ reply, attempt sender (receiver inbox) row s = .ok (.acknowledgement reply) t ∧
      (reply = .recorded ∨ reply = .replayed)) ∧
    later row.id = some ⟨row.binding, some row⟩ ∧ row ∉ later.journal.pending ∧
    (RequestReply.caller row (Accepts (checked row.id))).MTr .ready
      [.request row, .response row] (.accepted row) := by
  have deposited : (initial.record row).2 row.id = some ⟨row.binding, none⟩ := by
    simp [State.record, fresh]
  obtain ⟨prior, found⟩ := present (row := row) ⟨_, deposited⟩ history
  have replay : before.record row = (.replayed, before) := by
    simp [State.record, found]
  rw [replay] at record interleaved
  obtain ⟨current, read⟩ := present (row := row) ⟨_, found⟩ interleaved
  have committed : ((writing.acknowledge row row).1 = .recorded ∨
      (writing.acknowledge row row).1 = .replayed) ∧
      (writing.acknowledge row row).2 row.id = some ⟨row.binding, some row⟩ := by
    rcases eligible with live | live <;> simp [State.acknowledge, live]
  have known := Runtime.retained preserved committed.2
  refine ⟨interrupted first lost, replay, record, ⟨_, attempt_iff.mpr ?_, committed.1⟩,
    known, by rw [State.mem_pending_iff, known]; simp,
    RequestReply.response_trace ⟨rfl, current, read⟩⟩
  rw [read] at lookup
  exact ⟨a, b, c, .replayed, current, pending, record, .inr rfl, lookup, responded⟩

/-- Two continuations of the same admission. Submitting the consumer receipt
would record in one and replay in the other. Both give the caller the same
accepted exchange and first sender acknowledgement. Each store here answers
one attempt at its indicated cut. -/
public theorem processing_independent :
    let item : Occurrence Unit Unit Unit := ⟨(), (), ()⟩
    let empty : State Unit Unit Unit Bool := fun _ => none
    let admitted := (empty.record item).2
    let processed := (admitted.acknowledge item true).2
    (admitted.acknowledge item true).1 = .recorded ∧
    (processed.acknowledge item true).1 = .replayed ∧
    ∃ outbox : Store Unit Unit Unit (Occurrence Unit Unit Unit),
      ∀ cut ∈ [admitted, processed],
        (RequestReply.caller item (Accepts (cut item.id))).MTr .ready
          [.request item, .response item] (.accepted item) ∧
        ∃ destination : Store Unit Unit Unit Bool, ∀ u : Token,
          destination.record item u = .ok .replayed u ∧
          destination.lookup item.id u = .ok (cut item.id) u ∧
          attempt outbox (receiver destination) item u = .ok (.acknowledgement .recorded) u := by
  intro item empty admitted processed
  let pending : State Unit Unit Unit (Occurrence Unit Unit Unit) := fun _ => some ⟨item.binding, none⟩
  let outbox : Store Unit Unit Unit (Occurrence Unit Unit Unit) :=
    ⟨fun r => pure (pending.record r).1, fun r e => pure (pending.acknowledge r e).1,
      fun id => pure (pending id), pure [item]⟩
  refine ⟨rfl, rfl, outbox, ?_⟩
  intro cut member
  let destination : Store Unit Unit Unit Bool :=
    ⟨fun r => pure (cut.record r).1, fun r e => pure (cut.acknowledge r e).1,
      fun id => pure (cut id), pure (if cut item.id = some ⟨item.binding, none⟩ then [item] else [])⟩
  have known : ∃ downstream, cut item.id = some ⟨item.binding, downstream⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some true, rfl⟩
  obtain ⟨downstream, read⟩ := known
  refine ⟨RequestReply.response_trace ⟨rfl, _, read⟩, destination, ?_⟩
  intro u
  have replay : destination.record item u = .ok .replayed u := by
    simp only [destination, State.record, read, ite_true]
    rfl
  refine ⟨replay, rfl, attempt_iff.mpr ⟨u, u, u, _, downstream, rfl, replay, .inr rfl, ?_, rfl⟩⟩
  rw [← read]
  rfl

end Hydra.Controller.Notifications.Inbox
