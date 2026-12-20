module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications.Inbox
public import HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
public import HydraSessions.RequestReply
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications.Inbox
import all HydraSessions.RequestReply
public import HydraFoundationProof.WP
public import HydraNotificationsLaws.Notifications.Runtime

namespace Hydra.Controller.Notifications.Inbox

open Hydra.Protocol Hydra.Semantics
open Hydra.WP Std.WP

variable {Id Destination Payload Evidence : Type}
local notation "Row" => Occurrence Id Destination Payload
local notation "DestinationStore" => Store Id Destination Payload Evidence

variable [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload]

variable {sender : Store Id Destination Payload (Occurrence Id Destination Payload)}
    {inbox : Store Id Destination Payload Evidence} {row receipt : Occurrence Id Destination Payload}
    {s t : World} {reply : WriteResult}

omit [DecidableEq Id] [DecidableEq Destination] [DecidableEq Payload] in
/-- A receipt matches the original request and the recipient's retained
binding, independently of any later processing at that recipient. -/
@[expose] public def Accepts (observed : Option (Entry Destination Payload Evidence)) (row receipt : Row) : Prop :=
  row = receipt ∧ ∃ downstream, observed = some ⟨row.binding, downstream⟩

section
set_option experimental.vcgen true

/-- Every positive verification looked up the submitted binding in the
recipient inbox. A receipt for another occurrence cannot pass. -/
public theorem verified_iff :
    (receiver inbox).verify row receipt s = .ok true t ↔
      ∃ observed, inbox.lookup row.id s = .ok observed t ∧ Accepts observed row receipt := by
  simp only [receiver]
  split
  · rename_i wrong
    constructor
    · intro h; exfalso; apply Triple.of_ok h; vcgen
    · rintro ⟨_, _, eq, _⟩; exact (wrong eq).elim
  rename_i same
  have same' := of_not_not same
  constructor
  · intro run
    obtain ⟨entry, u, hread, hrest⟩ := EIO.bind_ok run
    cases entry with
    | none => exfalso; apply Triple.of_ok hrest; vcgen
    | some entry =>
      obtain ⟨binding, downstream⟩ := entry
      have hok : decide (binding = row.binding) = true ∧ u = t := by
        apply Triple.of_ok hrest; vcgen <;> simp_all
      obtain ⟨htrue, rfl⟩ := hok
      have eq := of_decide_eq_true htrue
      exact ⟨_, hread, same', downstream, by rw [eq]⟩
  · rintro ⟨_, read, _, downstream, rfl⟩
    rw [EIO.bind_of_ok _ read]
    apply Triple.ok_of; vcgen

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
    have hst : ∃ status, inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) := by
      unfold receiver at sent
      obtain ⟨status, w, hrec, hres⟩ := EIO.bind_ok sent
      cases status with
      | recorded =>
        have hw : w = b := by apply Triple.of_ok hres; vcgen; simp_all
        subst hw; exact ⟨_, hrec, .inl rfl⟩
      | replayed =>
        have hw : w = b := by apply Triple.of_ok hres; vcgen; simp_all
        subst hw; exact ⟨_, hrec, .inr rfl⟩
      | conflict | unknown => exfalso; apply Triple.of_ok hres; vcgen; simp_all
    obtain ⟨status, issued, hok⟩ := hst
    exact ⟨a, b, c, status, downstream, found, issued, hok, read, ack⟩
  · rintro ⟨a, b, c, status, downstream, found, issued, success, read, ack⟩
    refine ⟨a, b, c, row, found, ?_, verified_iff.mpr ⟨_, read, rfl, downstream, rfl⟩, ack⟩
    unfold receiver; dsimp only
    rw [EIO.bind_of_ok _ issued]
    apply Triple.ok_of
    rcases success with rfl | rfl <;> vcgen

/-- Losing a recipient write reply propagates the error, without this invocation reaching
the sender acknowledgement. This observation alone cannot decide admission. -/
public theorem interrupted {a : World} {error : IO.Error}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (lost : inbox.record row a = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  unfold attempt receiver
  dsimp only
  rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_error _ (EIO.bind_of_error _ lost)]

/-- Even after an answered deposit, the confirming read can fail. The row
returns that exact error at the read boundary without calling the sender
acknowledgement. This includes a deposit that replied with replay. -/
public theorem confirmation_error {a b : World} {error : IO.Error} {status : WriteResult}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (deposit : inbox.record row a = .ok status b)
    (accepted : status = .recorded ∨ status = .replayed)
    (lost : inbox.lookup row.id b = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  have delivered : (receiver inbox).deliver row a = .ok (some row) b := by
    unfold receiver; dsimp only
    rw [EIO.bind_of_ok _ deposit]
    apply Triple.ok_of
    rcases accepted with rfl | rfl <;> vcgen
  have failed : (receiver inbox).verify row row b = .error error t := by
    simp only [receiver, ne_eq, not_true_eq_false, ite_false]
    exact EIO.bind_of_error _ lost
  unfold attempt
  rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ delivered]
  dsimp only
  rw [EIO.bind_of_error _ failed]

/-- After a matching sender lookup, a deposit answered according to the
recipient model can decline evidence exactly for a conflicting binding.
The attempt then ends at that write, before verification. -/
public theorem no_receipt_iff {before : State Id Destination Payload Evidence} {a b : World}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row.id row.binding).1 b) :
    attempt sender (receiver inbox) row s = .ok .noReceipt t ↔
      t = b ∧ ∃ entry, before row.id = some entry ∧ entry.binding ≠ row.binding := by
  unfold attempt
  rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨evidence, u, hdel, hrest⟩ := EIO.bind_ok h
    cases evidence with
    | none =>
      have hu : u = t := by apply Triple.of_ok hrest; vcgen; simp_all
      subst hu
      unfold receiver at hdel; dsimp only at hdel
      obtain ⟨st, w, hrec, hret⟩ := EIO.bind_ok hdel
      rw [record] at hrec
      obtain ⟨hst, rfl⟩ := EST.Out.ok.inj hrec
      have hconf : (before.record row.id row.binding).1 = .conflict ∧ b = u := by
        cases st with
        | conflict =>
          have hb : b = u := by apply Triple.of_ok hret; vcgen; simp_all
          exact ⟨hst, hb⟩
        | recorded | replayed =>
          exfalso; apply Triple.of_ok hret; vcgen; simp_all
        | unknown =>
          exfalso
          cases hit : before row.id with
          | none => simp [TwoStageLedger.Keyed.State.record, hit] at hst
          | some entry =>
            by_cases eq : entry.binding = row.binding <;>
              simp [TwoStageLedger.Keyed.State.record, hit, eq] at hst
      obtain ⟨hconf, rfl⟩ := hconf
      cases hit : before row.id with
      | none => simp [TwoStageLedger.Keyed.State.record, hit] at hconf
      | some entry =>
        by_cases eq : entry.binding = row.binding
        · simp [TwoStageLedger.Keyed.State.record, hit, eq] at hconf
        · exact ⟨rfl, entry, rfl, eq⟩
    | some ev =>
      exfalso
      obtain ⟨ver, w, _, hlast⟩ := EIO.bind_ok hrest
      cases ver with
      | false => exfalso; apply Triple.of_ok hlast; vcgen; simp_all
      | true =>
        simp only [↓reduceIte] at hlast
        obtain ⟨_, _, _, hfin⟩ := EIO.bind_ok hlast
        exfalso; apply Triple.of_ok hfin; vcgen; simp_all
  · rintro ⟨rfl, entry, hit, wrong⟩
    rw [TwoStageLedger.Keyed.State.record_known before row.id row.binding entry hit,
      ite_eq_right wrong] at record
    have hdel : (receiver inbox).deliver row a = .ok none t := by
      unfold receiver; dsimp only
      rw [EIO.bind_of_ok _ record]
      apply Triple.ok_of; vcgen
    rw [EIO.bind_of_ok _ hdel]
    apply Triple.ok_of; vcgen

end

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
      · simp [TwoStageLedger.Keyed.State.record, same, hit]
      · unfold TwoStageLedger.Keyed.State.record
        split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, hit]
    | acknowledge other value =>
      by_cases same : other.id = row.id
      · simp [TwoStageLedger.Keyed.State.acknowledge, same, hit]
        split
        · cases prior <;> simp [hit, TwoStageLedger.Keyed.updateEntry]
        · exact ⟨_, hit⟩
      · refine ⟨prior, ?_⟩
        unfold TwoStageLedger.Keyed.State.acknowledge
        repeat split <;> try simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, hit]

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
    {start looked failed a b c : World} {cause : IO.Error}
    (first : previous.lookup row.id start = .ok (some ⟨row.binding, none⟩) looked)
    (lost : original.record row looked = .error cause failed)
    (fresh : initial row.id = none)
    (history : Relation.ReflTransGen Runtime.Update (initial.record row.id row.binding).2 before)
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row.id row.binding).1 b)
    (interleaved : Relation.ReflTransGen Runtime.Update (before.record row.id row.binding).2 checked)
    (lookup : inbox.lookup row.id b = .ok (checked row.id) c)
    (eligible : writing row.id = some ⟨row.binding, none⟩ ∨
      writing row.id = some ⟨row.binding, some row⟩)
    (responded : sender.acknowledge row row c = .ok (writing.acknowledge row.id row.binding row).1 t)
    (preserved : Relation.ReflTransGen Runtime.Update (writing.acknowledge row.id row.binding row).2 later) :
    attempt previous (receiver original) row start = .error cause failed ∧
    before.record row.id row.binding = (.replayed, before) ∧
    inbox.record row a = .ok .replayed b ∧
    (∃ reply, attempt sender (receiver inbox) row s = .ok (.acknowledgement reply) t ∧
      (reply = .recorded ∨ reply = .replayed)) ∧
    later row.id = some ⟨row.binding, some row⟩ ∧ (row.id, row.binding) ∉ later.journal.pending ∧
    (RequestReply.caller row (Accepts (checked row.id))).MTr .ready
      [.request row, .response row] (.accepted row) := by
  have deposited : (initial.record row.id row.binding).2 row.id = some ⟨row.binding, none⟩ := by
    simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  obtain ⟨prior, found⟩ := present (row := row) ⟨_, deposited⟩ history
  have replay : before.record row.id row.binding = (.replayed, before) := by
    simp [TwoStageLedger.Keyed.State.record, found]
  rw [replay] at record interleaved
  obtain ⟨current, read⟩ := present (row := row) ⟨_, found⟩ interleaved
  have committed : ((writing.acknowledge row.id row.binding row).1 = .recorded ∨
      (writing.acknowledge row.id row.binding row).1 = .replayed) ∧
      (writing.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
    rcases eligible with live | live <;>
      simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, live]
  have known := Runtime.retained preserved committed.2
  refine ⟨interrupted first lost, replay, record, ⟨_, attempt_iff.mpr ?_, committed.1⟩,
    known, by rw [TwoStageLedger.Keyed.State.mem_pending_iff, known]; simp,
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
    let admitted := (empty.record item.id item.binding).2
    let processed := (admitted.acknowledge item.id item.binding true).2
    (admitted.acknowledge item.id item.binding true).1 = .recorded ∧
    (processed.acknowledge item.id item.binding true).1 = .replayed ∧
    ∃ outbox : Store Unit Unit Unit (Occurrence Unit Unit Unit),
      ∀ cut ∈ [admitted, processed],
        (RequestReply.caller item (Accepts (cut item.id))).MTr .ready
          [.request item, .response item] (.accepted item) ∧
        ∃ destination : Store Unit Unit Unit Bool, ∀ u : World,
          destination.record item u = .ok .replayed u ∧
          destination.lookup item.id u = .ok (cut item.id) u ∧
          attempt outbox (receiver destination) item u = .ok (.acknowledgement .recorded) u := by
  intro item empty admitted processed
  let pending : State Unit Unit Unit (Occurrence Unit Unit Unit) := fun _ => some ⟨item.binding, none⟩
  let outbox : Store Unit Unit Unit (Occurrence Unit Unit Unit) :=
    ⟨fun r => pure (pending.record r.id r.binding).1,
      fun r e => pure (pending.acknowledge r.id r.binding e).1,
      fun id => pure (pending id), pure [item]⟩
  refine ⟨rfl, rfl, outbox, ?_⟩
  intro cut member
  let destination : Store Unit Unit Unit Bool :=
    ⟨fun r => pure (cut.record r.id r.binding).1,
      fun r e => pure (cut.acknowledge r.id r.binding e).1,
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
    simp only [destination, TwoStageLedger.Keyed.State.record, read, ite_true]
    set_option experimental.vcgen true in
    apply Triple.ok_of; vcgen
  have hlook : destination.lookup item.id u = .ok (cut item.id) u := by
    simp only [destination]
    set_option experimental.vcgen true in
    apply Triple.ok_of; vcgen
  refine ⟨replay, hlook, attempt_iff.mpr ⟨u, u, u, _, downstream, ?_, replay, .inr rfl, ?_, ?_⟩⟩
  · simp only [outbox, pending]; set_option experimental.vcgen true in apply Triple.ok_of; vcgen
  · rw [← read]; exact hlook
  · simp only [outbox, pending, TwoStageLedger.Keyed.State.acknowledge]; set_option experimental.vcgen true in apply Triple.ok_of; vcgen

omit [DecidableEq Evidence] in
/-- Any monad homomorphism commutes with `Inbox.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (inbox : StoreM m Id Destination Payload Evidence) :
    (receiverM inbox).map f = receiverM (inbox.map f) := by
  simp only [ReceiverM.map, StoreM.map, receiverM]
  congr 1
  · funext row
    simp only [hf.map_bind]
    congr 1; funext res
    cases res <;> exact hf.map_pure _
  · funext row receipt
    split
    · exact hf.map_pure _
    · simp only [hf.map_bind]
      congr 1; funext entry
      cases entry <;> exact hf.map_pure _

end Hydra.Controller.Notifications.Inbox
