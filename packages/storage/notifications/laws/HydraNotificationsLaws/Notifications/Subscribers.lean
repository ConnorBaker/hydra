module

public import Cslib.Foundations.Control.Monad.IsMonadHom
public import Cslib.Foundations.Control.Monad.IsMonadHom.List
public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import HydraNotifications.Notifications
public import HydraNotifications.Notifications.Inbox
public import HydraNotifications.Notifications.Subscribers
public import HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications
public import HydraSessions.RequestReply
public import Mathlib.Data.Nat.Pairing
public import HydraFoundationProof.WP
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications.Inbox
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraSessions.RequestReply

/-! Inbox, subscriber routing, recovery, and build-decision laws for durable notifications. -/

namespace Hydra.Controller.Notifications

open Hydra.Protocol Hydra.Semantics Hydra.WP Std.WP

namespace Inbox

section
variable {Id Destination Payload Evidence : Type}
local notation "Row" => Occurrence Id Destination Payload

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
  · rename_i wrong; exact ⟨fun h => absurd h (by intro h; apply Triple.of_ok h; vcgen),
      fun ⟨_, _, eq, _⟩ => (wrong eq).elim⟩
  rename_i same; have same' := of_not_not same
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
      exact ⟨_, hread, same', downstream, by rw [of_decide_eq_true htrue]⟩
  · rintro ⟨_, read, _, downstream, rfl⟩
    rw [EIO.bind_of_ok _ read]; apply Triple.ok_of; vcgen

private theorem deliver_ok {status : WriteResult} (deposit : inbox.record row s = .ok status t)
    (accepted : status = .recorded ∨ status = .replayed) :
    (receiver inbox).deliver row s = .ok (some row) t := by
  unfold receiver; dsimp only; rw [EIO.bind_of_ok _ deposit]; apply Triple.ok_of
  rcases accepted with rfl | rfl <;> vcgen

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
    unfold receiver at sent
    obtain ⟨status, w, hrec, hres⟩ := EIO.bind_ok sent
    cases status with
    | recorded | replayed =>
      have hw : w = b := by apply Triple.of_ok hres; vcgen; simp_all
      subst w; exact ⟨a, b, c, _, downstream, found, hrec, by simp, read, ack⟩
    | conflict | unknown => exfalso; apply Triple.of_ok hres; vcgen; simp_all
  · rintro ⟨a, b, c, status, downstream, found, issued, success, read, ack⟩
    exact ⟨a, b, c, row, found, deliver_ok issued success, verified_iff.mpr ⟨_, read, rfl, downstream, rfl⟩, ack⟩

/-- Losing a recipient write reply propagates the error, without this invocation reaching
the sender acknowledgement. This observation alone cannot decide admission. -/
public theorem interrupted {a : World} {error : IO.Error}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (lost : inbox.record row a = .error error t) :
    attempt sender (receiver inbox) row s = .error error t := by
  unfold attempt receiver; dsimp only; rw [EIO.bind_of_ok _ pending]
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
  have failed : (receiver inbox).verify row row b = .error error t := by
    simp only [receiver, ne_eq, not_true_eq_false, ite_false]; exact EIO.bind_of_error _ lost
  unfold attempt; rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [EIO.bind_of_ok _ (deliver_ok deposit accepted)]; dsimp only; rw [EIO.bind_of_error _ failed]

/-- After a matching sender lookup, a deposit answered according to the
recipient model can decline evidence exactly for a conflicting binding.
The attempt then ends at that write, before verification. -/
public theorem no_receipt_iff {before : State Id Destination Payload Evidence} {a b : World}
    (pending : sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a)
    (record : inbox.record row a = .ok (before.record row.id row.binding).1 b) :
    attempt sender (receiver inbox) row s = .ok .noReceipt t ↔
      t = b ∧ ∃ entry, before row.id = some entry ∧ entry.binding ≠ row.binding := by
  unfold attempt; rw [EIO.bind_of_ok _ pending]
  simp only [ne_eq, not_true_eq_false, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨evidence, u, hdel, hrest⟩ := EIO.bind_ok h
    cases evidence with
    | none =>
      have hu : u = t := by apply Triple.of_ok hrest; vcgen; simp_all
      subst hu; unfold receiver at hdel; dsimp only at hdel
      obtain ⟨st, w, hrec, hret⟩ := EIO.bind_ok hdel; rw [record] at hrec
      obtain ⟨hst, rfl⟩ := EST.Out.ok.inj hrec
      have hb : (before.record row.id row.binding).1 = .conflict ∧ b = u := by
        cases st with
        | conflict => exact ⟨hst, by apply Triple.of_ok hret; vcgen; simp_all⟩
        | recorded | replayed => exfalso; apply Triple.of_ok hret; vcgen; simp_all
        | unknown =>
          exfalso; cases hit : before row.id with
          | none => simp [TwoStageLedger.Keyed.State.record, hit] at hst
          | some entry => by_cases eq : entry.binding = row.binding <;>
              simp [TwoStageLedger.Keyed.State.record, hit, eq] at hst
      obtain ⟨hconf, rfl⟩ := hb
      cases hit : before row.id with
      | none => simp [TwoStageLedger.Keyed.State.record, hit] at hconf
      | some entry =>
        by_cases eq : entry.binding = row.binding
        · simp [TwoStageLedger.Keyed.State.record, hit, eq] at hconf
        · exact ⟨rfl, entry, rfl, eq⟩
    | some _ =>
      exfalso; obtain ⟨ver, _, _, hlast⟩ := EIO.bind_ok hrest
      cases ver with
      | false => apply Triple.of_ok hlast; vcgen; simp_all
      | true => simp only [↓reduceIte] at hlast; obtain ⟨_, _, _, hfin⟩ := EIO.bind_ok hlast
                apply Triple.of_ok hfin; vcgen; simp_all
  · rintro ⟨rfl, entry, hit, wrong⟩
    rw [TwoStageLedger.Keyed.State.record_known before row.id row.binding entry hit, ite_eq_right wrong] at record
    have hdel : (receiver inbox).deliver row a = .ok none t := by
      unfold receiver; dsimp only; rw [EIO.bind_of_ok _ record]; apply Triple.ok_of; vcgen
    rw [EIO.bind_of_ok _ hdel]; apply Triple.ok_of; vcgen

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
      · unfold TwoStageLedger.Keyed.State.record; split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm same, hit]
    | acknowledge other value =>
      by_cases same : other.id = row.id
      · simp [TwoStageLedger.Keyed.State.acknowledge, same, hit]; split
        · cases prior <;> simp [hit, TwoStageLedger.Keyed.updateEntry]
        · exact ⟨_, hit⟩
      · refine ⟨prior, ?_⟩; unfold TwoStageLedger.Keyed.State.acknowledge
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
  obtain ⟨_, found⟩ := present (row := row) ⟨_, deposited⟩ history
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
  rw [read] at lookup
  exact ⟨interrupted first lost, replay, record,
    ⟨_, attempt_iff.mpr ⟨a, b, c, .replayed, current, pending, record, .inr rfl, lookup, responded⟩, committed.1⟩,
    known, by rw [TwoStageLedger.Keyed.State.mem_pending_iff, known]; simp,
    RequestReply.response_trace ⟨rfl, current, read⟩⟩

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
      fun r e => pure (pending.acknowledge r.id r.binding e).1, fun id => pure (pending id), pure [item]⟩
  refine ⟨rfl, rfl, outbox, fun cut member => ?_⟩
  let destination : Store Unit Unit Unit Bool :=
    ⟨fun r => pure (cut.record r.id r.binding).1,
      fun r e => pure (cut.acknowledge r.id r.binding e).1,
      fun id => pure (cut id), pure (if cut item.id = some ⟨item.binding, none⟩ then [item] else [])⟩
  obtain ⟨downstream, read⟩ : ∃ downstream, cut item.id = some ⟨item.binding, downstream⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> [exact ⟨none, rfl⟩; exact ⟨some true, rfl⟩]
  refine ⟨RequestReply.response_trace ⟨rfl, _, read⟩, destination, fun u => ?_⟩
  set_option experimental.vcgen true in
  have replay : destination.record item u = .ok .replayed u := by
    simp only [destination, TwoStageLedger.Keyed.State.record, read, ite_true]; exact Triple.ok_of (by vcgen)
  set_option experimental.vcgen true in
  have hlook : destination.lookup item.id u = .ok (cut item.id) u := by
    simp only [destination]; exact Triple.ok_of (by vcgen)
  set_option experimental.vcgen true in
  exact ⟨replay, hlook, attempt_iff.mpr ⟨u, u, u, _, downstream,
    by simp only [outbox, pending]; exact Triple.ok_of (by vcgen), replay, .inr rfl, read ▸ hlook,
    by simp only [outbox, pending, TwoStageLedger.Keyed.State.acknowledge]; exact Triple.ok_of (by vcgen)⟩⟩

omit [DecidableEq Evidence] in
/-- Any monad homomorphism commutes with `Inbox.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (inbox : StoreM m Id Destination Payload Evidence) :
    (receiverM inbox).map f = receiverM (inbox.map f) := by
  simp only [ReceiverM.map, StoreM.map, receiverM]; congr 1
  · funext row; simp only [hf.map_bind]; congr 1; funext res; cases res <;> exact hf.map_pure _
  · funext row receipt; split
    · exact hf.map_pure _
    · simp only [hf.map_bind]; congr 1; funext entry; cases entry <;> exact hf.map_pure _

end
end Inbox

namespace Subscribers

section
variable {Event Subscriber Payload Evidence : Type}
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "InboxStore" => Store (Event × Subscriber) Subscriber Payload Evidence

variable [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
variable {sender : Store (Event × Subscriber) Subscriber Payload
    (Occurrence (Event × Subscriber) Subscriber Payload)}
  {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
  {event : Event} {sub : Subscriber} {payload : Payload}
  {s t : World} {hints : List (Event × Subscriber)}
  {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}

/-- Every attempt on a subscriber occurrence executes precisely the
selected inbox adapter, including the error and resulting IO state. -/
public theorem routed :
    attempt sender (receiver route) (occurrence event sub payload) =
      attempt sender (Inbox.receiver (route sub)) (occurrence event sub payload) := by
  simp only [attempt, receiver, occurrence, ↓reduceIte]; rfl

/-- Recover the exact operations behind an acknowledgement result in a
returned sweep. The typed exchange covers inbox admission even when
the sender refused the proposed receipt. -/
public theorem acknowledged {reply : WriteResult}
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩)
    (member : ((event, sub), .ok (.acknowledgement reply)) ∈ results) :
    ∃ inventory start payload u a b c v status downstream,
      let row := occurrence event sub payload
      sender.pending s = .ok inventory start ∧ row ∈ inventory ∧
      sender.lookup (event, sub) u = .ok (some ⟨row.binding, none⟩) a ∧
      (route sub).record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
      (route sub).lookup (event, sub) b = .ok (some ⟨row.binding, downstream⟩) c ∧
      sender.acknowledge row row c = .ok reply v ∧
      (RequestReply.caller row (Inbox.Accepts (some ⟨row.binding, downstream⟩))).MTr
        .ready [.request row, .response row] (.accepted row) := by
  have trace := Runtime.reconcile_trace sender (receiver route) hints s
  cases read : sender.pending s with
  | error => rw [read] at trace; cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same; subst id
    simp only [receiver] at sent checked
    split at sent
    · subst dest; simp only [ite_true] at checked
      obtain ⟨i, j, k, status, downstream, lookup, deposited, success, seen, offered⟩ :=
        Inbox.attempt_iff.mp ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
      exact ⟨inventory, start, body, u, i, j, k, v, status, downstream, rfl,
        (prioritize_perm ..).mem_iff.mp fromRead, lookup, deposited, success, seen, offered,
        RequestReply.response_trace ⟨rfl, downstream, rfl⟩⟩
    · exfalso; set_option experimental.vcgen true in apply Triple.of_ok sent; vcgen; simp_all

/-- Two subscribers are owed the same payload. If the sender commits one
acknowledgement (possibly losing the reply), the next complete sweep skips
that subscriber. The other key is included exactly if still pending. In
that case even a sweep with no hints attempts the selected subscriber's
row. A changed sender lookup can stop it before any inbox contact. -/
public theorem after_cut
    {first second : Subscriber}
    {before current : State (Event × Subscriber) Subscriber Payload
      (Occurrence (Event × Subscriber) Subscriber Payload)}
    {inventory : List (Occurrence (Event × Subscriber) Subscriber Payload)} {u : World}
    (different : first ≠ second)
    (owed : before (event, first) = some ⟨⟨first, payload⟩, none⟩)
    (other : before (event, second) = some ⟨⟨second, payload⟩, none⟩)
    (history : Relation.ReflTransGen Runtime.Update
      (before.acknowledge (occurrence event first payload).id
        (occurrence event first payload).binding (occurrence event first payload)).2 current)
    (read : sender.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔ (row.id, row.binding) ∈ current.journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩) :
    current (event, first) = some ⟨⟨first, payload⟩, some (occurrence event first payload)⟩ ∧
    (event, first) ∉ results.map Prod.fst ∧ (results.map Prod.fst).Nodup ∧
    ∃ receipt, current (event, second) = some ⟨⟨second, payload⟩, receipt⟩ ∧
      ((event, second) ∈ results.map Prod.fst ↔ receipt = none) ∧
      (receipt = none → ∃ x y result,
        (attempt sender (Inbox.receiver (route second)) (occurrence event second payload)).toBaseIO
          x = ⟨result, y⟩ ∧ ((event, second), result) ∈ results) := by
  let a := occurrence event first payload
  let b := occurrence event second payload
  have kept : (before.acknowledge a.id a.binding a).2 a.id = some ⟨a.binding, some a⟩ := by
    simp [a, occurrence, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed]
  have untouched : (before.acknowledge a.id a.binding a).2 b.id = some ⟨b.binding, none⟩ := by
    simp [a, b, occurrence, TwoStageLedger.Keyed.State.acknowledge,
      TwoStageLedger.Keyed.updateEntry, owed, Ne.symm different, other]
  obtain ⟨known, _, absent⟩ := Runtime.retained_receipt a kept history read complete unique sweep
  obtain ⟨receipt, binding⟩ := Inbox.present (row := b) ⟨_, untouched⟩ history
  obtain ⟨once, keys, covered⟩ := Runtime.complete_sweep current read complete unique sweep
  refine ⟨known, absent, once, receipt, binding, by change b.id ∈ _ ↔ _; rw [keys, binding]; simp, fun pending => ?_⟩
  subst receipt
  obtain ⟨x, y, result, step, member⟩ := covered b ((TwoStageLedger.Keyed.State.mem_pending_iff ..).mpr binding)
  unfold b at step; rw [routed] at step; exact ⟨x, y, result, step, member⟩

/-- Every monadic attempt on a subscriber occurrence executes the selected inbox adapter. -/
public theorem routedM {m : Type → Type _} [Monad m]
    (sender : StoreM m (Event × Subscriber) Subscriber Payload
      (Occurrence (Event × Subscriber) Subscriber Payload))
    (route : Subscriber → StoreM m (Event × Subscriber) Subscriber Payload Evidence)
    (event : Event) (sub : Subscriber) (payload : Payload) :
    attemptM sender (receiverM route) (occurrence event sub payload) =
      attemptM sender (Inbox.receiverM (route sub)) (occurrence event sub payload) := by
  simp only [attemptM, receiverM, occurrence, ↓reduceIte]; rfl

/-- Any monad homomorphism commutes with `Subscribers.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (route : Subscriber → StoreM m (Event × Subscriber) Subscriber Payload Evidence) :
    (receiverM route).map f = receiverM (fun sub => (route sub).map f) := by
  simp only [ReceiverM.map, receiverM]; congr 1
  · funext row; split
    · rw [← Inbox.map_receiverM f hf]; rfl
    · exact hf.map_pure _
  · funext row receipt; split
    · rw [← Inbox.map_receiverM f hf]; rfl
    · exact hf.map_pure _

end

section Acknowledgement

variable {Event Subscriber Payload Evidence : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload

section
set_option experimental.vcgen true

/-- After an inbox confirms the occurrence, the attempt propagates exactly
the errors of the sender's acknowledgement. A confirmed deposit does not
determine whether that write committed or the recipient acted on the message. -/
public theorem acknowledgement_error_iff
    {sender : Store (Event × Subscriber) Subscriber Payload Row}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {event : Event} {sub : Subscriber} {payload : Payload}
    {s a b c t : World} {status : WriteResult} {downstream : Option Evidence} {cause : IO.Error}
    (pending : sender.lookup (event, sub) s = .ok (some ⟨⟨sub, payload⟩, none⟩) a)
    (deposit : (route sub).record (occurrence event sub payload) a = .ok status b)
    (admitted : status = .recorded ∨ status = .replayed)
    (seen : (route sub).lookup (event, sub) b = .ok (some ⟨⟨sub, payload⟩, downstream⟩) c) :
    let row := occurrence event sub payload
    (RequestReply.caller row (Inbox.Accepts (some ⟨row.binding, downstream⟩))).MTr
      .ready [.request row, .response row] (.accepted row) ∧
    (attempt sender (receiver route) row s = .error cause t ↔
      sender.acknowledge row row c = .error cause t) := by
  let row := occurrence event sub payload
  refine ⟨RequestReply.response_trace ⟨rfl, downstream, rfl⟩, ?_⟩
  have sent : (Inbox.receiver (route sub)).deliver row a = .ok (some row) b := by
    unfold Inbox.receiver; dsimp only; rw [EIO.bind_of_ok _ deposit]; apply Triple.ok_of
    rcases admitted with rfl | rfl <;> vcgen
  have checked : (Inbox.receiver (route sub)).verify row row b = .ok true c :=
    Inbox.verified_iff.mpr ⟨_, seen, rfl, downstream, rfl⟩
  change (attempt sender (receiver route) (occurrence event sub payload) s = _ ↔ _)
  rw [routed]
  change (attempt sender (Inbox.receiver (route sub)) row s = _ ↔ _)
  change sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a at pending
  unfold attempt
  simp only [EIO.bind_of_ok _ pending, ne_eq, not_true_eq_false, ite_false, Option.isSome_none,
    Bool.false_eq_true, EIO.bind_of_ok _ sent, EIO.bind_of_ok _ checked, ite_true]
  exact ⟨fun failed => by apply Triple.of_error failed; vcgen; subst_vars; assumption,
    fun h => EIO.bind_of_error _ h⟩

end
end Acknowledgement

/-- Even a complete sweep for every hint list can leave the same obligation
pending forever. The inbox replays a verified deposit while each sender
acknowledgement fails without committing. -/
public theorem repeated_sweeps_without_acknowledgement (cause : IO.Error) :
    let row := occurrence () () ()
    ∃ (sender : Store (Unit × Unit) Unit Unit (Occurrence (Unit × Unit) Unit Unit))
      (route : Unit → Store (Unit × Unit) Unit Unit Unit),
      ∀ (s : World) (hints : List (Unit × Unit)),
        sender.pending s = .ok [row] s ∧
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) s ∧
        (route ()).record row s = .ok .replayed s ∧
        (route ()).lookup row.id s = .ok (some ⟨row.binding, some ()⟩) s ∧
        (receiver route).verify row row s = .ok true s ∧
        sender.acknowledge row row s = .error cause s ∧
        reconcile sender (receiver route) hints s = ⟨.ok [(row.id, .error cause)], s⟩ := by
  let row := occurrence () () ()
  let sender : Store (Unit × Unit) Unit Unit (Occurrence (Unit × Unit) Unit Unit) :=
    ⟨fun _ => pure .replayed, fun _ _ => throw cause, fun _ => pure (some ⟨row.binding, none⟩), pure [row]⟩
  let route : Unit → Store (Unit × Unit) Unit Unit Unit := fun _ =>
    ⟨fun _ => pure .replayed, fun _ _ => pure .replayed, fun _ => pure (some ⟨row.binding, some ()⟩), pure []⟩
  have order (hints : List (Unit × Unit)) : prioritize hints [row] = [row] :=
    List.perm_singleton.mp (prioritize_perm ..)
  set_option experimental.vcgen true in
  refine ⟨sender, route, fun s hints =>
    ⟨Triple.ok_of (by vcgen), Triple.ok_of (by vcgen), Triple.ok_of (by vcgen), Triple.ok_of (by vcgen),
      Triple.ok_of (by unfold receiver Inbox.receiver; dsimp only [route, row]; vcgen; simp_all [occurrence]),
      Triple.error_of (by vcgen), ?_⟩⟩
  have hatt : (attempt sender (receiver route) row).toBaseIO s = ⟨.error cause, s⟩ := by
    rw [EIO.toBaseIO_eq_error]; apply Triple.error_of; unfold attempt receiver Inbox.receiver
    dsimp only [sender, route, row]; vcgen; all_goals simp [row] at *
  have hwalk := Runtime.reconcile_trace sender (receiver route) hints s
  have hpend : sender.pending s = .ok [row] s := Triple.ok_of (by vcgen)
  rw [hpend] at hwalk; dsimp only at hwalk; rw [order] at hwalk
  obtain ⟨_, _, hrec, walk⟩ := hwalk
  cases walk with | cons first rest => rw [hatt] at first; cases first; cases rest; exact hrec

section Publishers

variable {Origin Event Subscriber Payload : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]

/-- Two publications have the same subscriber and payload. From fresh slots,
the second admission is a replay exactly when their event keys agree. -/
public theorem second_admission {Evidence : Type}
    (inbox : State (Event × Subscriber) Subscriber Payload Evidence)
    (first second : Event) (sub : Subscriber) (body : Payload)
    (left : inbox (first, sub) = none) (right : inbox (second, sub) = none) :
    ((inbox.record (occurrence first sub body).id (occurrence first sub body).binding).2.record
      (occurrence second sub body).id (occurrence second sub body).binding).1 =
      if first = second then .replayed else .recorded := by
  by_cases same : first = second
  · subst second; simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, occurrence, left]
  · simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, occurrence,
      left, Ne.symm same, right, same]

/-- Within one logical inbox, a stable event key distinguishes all
independent publications exactly when it is injective on their identities.
An identity can include both the publishing authority and its local event. -/
public theorem independent_admissions_iff (Evidence : Type)
    (key : Origin → Event) (sub : Subscriber) (body : Payload) :
    Function.Injective key ↔
      ∀ x y, x ≠ y → ∀ inbox : State (Event × Subscriber) Subscriber Payload Evidence,
        inbox (key x, sub) = none → inbox (key y, sub) = none →
        ((inbox.record (occurrence (key x) sub body).id (occurrence (key x) sub body).binding).2.record
          (occurrence (key y) sub body).id (occurrence (key y) sub body).binding).1 = .recorded := by
  constructor
  · intro separate x y distinct inbox left right
    rw [second_admission inbox _ _ _ _ left right, ite_eq_right (separate.ne distinct)]
  · intro admit x y collision; by_contra distinct
    have both := admit x y distinct (fun _ => none) rfl rfl
    rw [second_admission _ _ _ _ _ rfl rfl, ite_eq_left collision] at both; contradiction

/-- Encoding a publisher and its local event into one natural number
preserves separate admissions in a shared inbox, even for identical payloads. -/
public theorem paired_admissions {Evidence : Type}
    (x y : Nat × Nat) (distinct : x ≠ y) (sub : Subscriber) (body : Payload)
    (inbox : State (Nat × Subscriber) Subscriber Payload Evidence)
    (left : inbox (Nat.pair x.1 x.2, sub) = none)
    (right : inbox (Nat.pair y.1 y.2, sub) = none) :
    ((inbox.record (occurrence (Nat.pair x.1 x.2) sub body).id
        (occurrence (Nat.pair x.1 x.2) sub body).binding).2.record
      (occurrence (Nat.pair y.1 y.2) sub body).id
      (occurrence (Nat.pair y.1 y.2) sub body).binding).1 = .recorded :=
  (independent_admissions_iff Evidence Nat.pairEquiv sub body).mp
    Nat.pairEquiv.injective x y distinct inbox left right

end Publishers

section Projection

variable {Event Subscriber Payload Evidence : Type}
  [DecidableEq Event] [DecidableEq Subscriber] [DecidableEq Payload]
local notation "Row" => Occurrence (Event × Subscriber) Subscriber Payload
local notation "Sender" => State (Event × Subscriber) Subscriber Payload Row

/-- Project a single subscriber slot. A supplied payload applies the modeled
record operation, including replay or conflict. Its reply may be lost.
Interruption before reaching this subscriber leaves the slot unchanged. -/
public def project (before : Sender) (event : Event) (sub : Subscriber)
    (committed : Option Payload) : Sender :=
  committed.elim before fun body =>
    (before.record (occurrence event sub body).id (occurrence event sub body).binding).2

/-- A terminal decision alone does not put a missing subscriber in a sweep.
Given sound projection from the retained source, a returned complete sweep
whose inventory is taken at this cut attempts the subscriber exactly if
its record committed.
The attempted row uses the authoritative decision and its own route.
The attempt may stop at sender lookup, before contacting that inbox. -/
public theorem projection_cut
    {sender : Store (Event × Subscriber) Subscriber Payload Row}
    {route : Subscriber → Store (Event × Subscriber) Subscriber Payload Evidence}
    {before : Sender} {event : Event} {sub : Subscriber} {payload : Payload}
    {source : Event → Option Payload} {committed : Option Payload}
    {s u t : World} {hints : List (Event × Subscriber)} {inventory : List Row}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (terminal : source event = some payload)
    (sound : ∀ body, committed = some body → source event = some body)
    (missing : before (event, sub) = none)
    (read : sender.pending s = .ok inventory u)
    (complete : ∀ row, row ∈ inventory ↔
      (row.id, row.binding) ∈ (project before event sub committed).journal.pending)
    (unique : (inventory.map Occurrence.id).Nodup)
    (sweep : reconcile sender (receiver route) hints s = ⟨.ok results, t⟩) :
    (results.map Prod.fst).Nodup ∧
    ((event, sub) ∈ results.map Prod.fst ↔ committed.isSome) ∧
    (committed.isSome → ∃ x y result,
      (attempt sender (Inbox.receiver (route sub)) (occurrence event sub payload)).toBaseIO
        x = ⟨result, y⟩ ∧ ((event, sub), result) ∈ results) := by
  obtain ⟨once, keys, covered⟩ :=
    Runtime.complete_sweep (project before event sub committed) read complete unique sweep
  refine ⟨once, ?_, fun recorded => ?_⟩
  · rw [keys]
    cases committed <;> simp [project, TwoStageLedger.Keyed.State.record,
      TwoStageLedger.Keyed.updateEntry, occurrence, missing]
  · obtain ⟨body, effect⟩ := Option.isSome_iff_exists.mp recorded
    have same := Option.some.inj (terminal.symm.trans (sound body effect))
    subst body
    obtain ⟨x, y, result, step, member⟩ := covered (occurrence event sub payload) (by
      rw [TwoStageLedger.Keyed.State.mem_pending_iff]
      simp [effect, project, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, occurrence, missing])
    rw [routed] at step; exact ⟨x, y, result, step, member⟩

/-- For a fixed event and subscriber, any first payload survives the modeled
updates. A later projection of the authoritative decision is a replay exactly
when that payload was right. An incorrect first projection can only conflict,
even when the publisher identifier and subscriber are unchanged. -/
public theorem reproject
    {before later : Sender} {event : Event} {sub : Subscriber} {first actual : Payload}
    (missing : before (event, sub) = none)
    (updates : Relation.ReflTransGen Runtime.Update (project before event sub (some first)) later) :
    later.record (occurrence event sub actual).id (occurrence event sub actual).binding =
      (if first = actual then .replayed else .conflict, later) := by
  let row := occurrence event sub first
  have recorded : project before event sub (some first) row.id = some ⟨row.binding, none⟩ := by
    simp [project, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, row, occurrence, missing]
  obtain ⟨_, kept⟩ := Inbox.present (row := row) ⟨none, recorded⟩ updates
  simp only [row, occurrence] at kept
  simp [TwoStageLedger.Keyed.State.record, occurrence, kept]

end Projection
end Subscribers

namespace BuildDecisions

variable {sender inbox : Ledger} {history : String} {subscriber : Subscriber}
  {s t : World} {reply : WriteResult}

section
set_option experimental.vcgen true

private theorem declined {row : Row} : (pure none : IO (Option Row)) s ≠ .ok (some row) t := by
  intro impossible; apply Triple.of_ok impossible; vcgen; contradiction

/-- The guarded receiver offers an acknowledgement exactly after checking
the publisher, subscriber, destination and the actual inbox admission.
The sender may still refuse the receipt. -/
public theorem acknowledgement_iff {row : Row} :
    attempt sender (receiver history subscriber inbox) row s = .ok (.acknowledgement reply) t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ a b c status downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, none⟩) a ∧
        inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
        inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
        sender.acknowledge row row c = .ok reply t := by
  rw [← Inbox.attempt_iff, Runtime.acknowledgement_iff, Runtime.acknowledgement_iff]
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  by_cases source : row.id.1.history = history
  · by_cases route : row.id.2 = subscriber
    · by_cases dest : row.binding.destination = subscriber
      · simp [source, route, dest]
      · simp [source, route, dest, Ne.symm dest, declined]
    · simp [source, route, declined]
  · simp [source, declined]

/-- Trace an acknowledgement through the actual build decision sweep.
A prior sender receipt can bypass inbox contact and has its own result. -/
public theorem acknowledged
    {event : Event} {sub : Subscriber} {hints : List (Event × Subscriber)}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (sweep : reconcile sender (receiver history subscriber inbox) hints s = ⟨.ok results, t⟩)
    (member : ((event, sub), .ok (.acknowledgement reply)) ∈ results) :
    event.history = history ∧ sub = subscriber ∧
    ∃ inventory start payload u a b c v status downstream,
      let row := Subscribers.occurrence event sub payload
      sender.pending s = .ok inventory start ∧ row ∈ inventory ∧
      sender.lookup row.id u = .ok (some ⟨row.binding, none⟩) a ∧
      inbox.record row a = .ok status b ∧ (status = .recorded ∨ status = .replayed) ∧
      inbox.lookup row.id b = .ok (some ⟨row.binding, downstream⟩) c ∧
      sender.acknowledge row row c = .ok reply v := by
  have trace := Runtime.reconcile_trace sender (receiver history subscriber inbox) hints s
  cases read : sender.pending s with
  | error => rw [read] at trace; cases trace.symm.trans sweep
  | ok inventory start =>
    rw [read] at trace; obtain ⟨_, _, eq, walk⟩ := trace; cases eq.symm.trans sweep
    obtain ⟨⟨id, dest, body⟩, fromRead, same, u, a, b, c, v, receipt, found, sent, checked, ack⟩ :=
      walk.acknowledged _ _ member
    change id = (event, sub) at same; subst id
    obtain ⟨source, route, target, i, j, k, status, downstream, calls⟩ := acknowledgement_iff.mp
      ((Runtime.acknowledgement_iff ..).mpr ⟨_, _, _, _, found, sent, checked, ack⟩)
    change dest = subscriber at target; change sub = subscriber at route; subst dest subscriber
    exact ⟨source, rfl, inventory, start, body, u, i, j, k, v, status, downstream, rfl,
      (prioritize_perm ..).mem_iff.mp fromRead, calls⟩

/-- The sender retained this exact acknowledgement and the guarded inbox
subsequently reported the same admission. These reads need not be atomic.
The recipient's own processing receipt is deliberately unconstrained. -/
public theorem retained_iff {row : Row} :
    retained sender (receiver history subscriber inbox) row s = .ok true t ↔
      row.id.1.history = history ∧ row.id.2 = subscriber ∧ row.binding.destination = subscriber ∧
      ∃ u downstream,
        sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) u ∧
        inbox.lookup row.id u = .ok (some ⟨row.binding, downstream⟩) t := by
  unfold retained
  simp only [receiver, Subscribers.receiver, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h; apply Triple.of_ok h; vcgen
    · exact And.left (by assumption)
    · exact And.right (by assumption)
    · exact ‹row.id.2 = row.binding.destination›.symm.trans (And.right (by assumption))
    · subst_vars
      obtain ⟨_, found, _, downstream, rfl⟩ :=
        Inbox.verified_iff.mp ‹(Inbox.receiver inbox).verify row row _ = .ok true _›
      exact ⟨_, downstream, ‹sender.lookup row.id s = .ok (some ⟨row.binding, some row⟩) _›, found⟩
  · rintro ⟨source, route, dest, u, downstream, read, found⟩
    rw [EIO.bind_of_ok _ read]; simp only [source, route, dest, and_self, ↓reduceIte]
    exact Inbox.verified_iff.mpr ⟨_, found, rfl, downstream, rfl⟩

end

/-- Any monad homomorphism commutes with `BuildDecisions.receiverM`. -/
public theorem map_receiverM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (history : String) (subscriber : Subscriber) (inbox : LedgerM m) :
    (receiverM history subscriber inbox).map f =
      receiverM history subscriber (inbox.map f) := by
  simp only [ReceiverM.map, receiverM]; congr 1
  · funext row; split
    · rw [← Subscribers.map_receiverM f hf]; rfl
    · exact hf.map_pure _
  · funext row receipt; split
    · rw [← Subscribers.map_receiverM f hf]; rfl
    · exact hf.map_pure _

/-- Any monad homomorphism commutes with `BuildDecisions.retainedM`. -/
public theorem map_retainedM {m : Type → Type _} {n : Type → Type _} [Monad m] [Monad n]
    (f : ∀ {α}, m α → n α) (hf : Cslib.IsMonadHom m n f)
    (outbox : LedgerM m)
    (recipient : ReceiverM m (Event × Subscriber) Subscriber Payload Row)
    (row : Row) :
    f (retainedM outbox recipient row) =
      retainedM (outbox.map f) (recipient.map f) row := by
  simp only [retainedM, StoreM.map, ReceiverM.map, hf.map_bind]; congr 1; funext current
  split
  · rfl
  · exact hf.map_pure _

end BuildDecisions

end Hydra.Controller.Notifications