module

public import HydraFoundationProof.WP

public import HydraWebGatewayLaws.Jobsets.NotificationWriter
import all HydraWebGatewayLaws.Jobsets.NotificationWriter
import all HydraWebGatewayLaws.Jobsets.NotificationService
import HydraNotificationsLaws.Notifications.Subscribers.Recovery
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.Runtime

/-! Recovery at the two independently durable journals of a build decision. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery

open Filter Hydra.Controller.Notifications Hydra.Semantics
open BuildDecisions
open BuildDecisions.V1 (outboxScope inboxScope)

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row
local notation "Updates" => Relation.ReflTransGen Runtime.Update

/-- The outbox for one publisher and subscriber, and that subscriber's inbox.
Each projection follows one history across changes of clients. -/
public structure Cut where
  /-- Publications and accepted acknowledgements at the outbox. -/
  sender : History
  /-- Admissions and optional downstream receipts at the recipient. -/
  inbox : History

/-- Only committed changes appear. A failed call can commit silently or
leave no step. The inbox read licensing a submission may have happened
earlier, before concurrent deposits or downstream processing. -/
public inductive Step : Cut → Cut → Prop where
  /-- Register a binding or retry publication at the sender. -/
  | publish (c : Cut) (r : Row) : Step c {c with sender := (c.sender.record r.id r.binding).2}
  /-- Deposit a row or submit downstream evidence in the inbox. -/
  | recipient (c : Cut) (next : History) (change : Runtime.Update c.inbox next) :
      Step c {c with inbox := next}
  /-- Submit evidence verified against a read from the continuing inbox. -/
  | submit (c : Cut) (r evidence : Row) {ledger : Ledger} {s t : World} {read : History}
      (observed : ledger.lookup r.id s = .ok (read r.id) t)
      (verified : (BuildDecisions.receiver r.id.1.history r.id.2 ledger).verify r evidence s =
        .ok true t)
      (since : Updates read c.inbox) :
      Step c {c with sender := (c.sender.acknowledge r.id r.binding evidence).2}

/-- Finite interleavings, including a restart with no intervening writes. -/
public abbrev Path := Relation.ReflTransGen Step

variable {first last : Cut} {row : Row}

/-- The two histories progress independently. -/
public theorem projections (steps : Path first last) :
    Relation.ReflTransGen Writer.Step first.sender last.sender ∧ Updates first.inbox last.inbox := by
  induction steps with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ step ih =>
    cases step with
    | publish r => exact ⟨ih.1.tail (.publish _ r), ih.2⟩
    | recipient _ change => exact ⟨ih.1, ih.2.tail change⟩
    | submit r e _ verified _ => exact ⟨ih.1.tail (.submit _ r e verified), ih.2⟩

/-- Presence leaves the subscriber free to record its own processing receipt. -/
public def Admitted (state : History) (r : Row) : Prop :=
  ∃ downstream, state r.id = some ⟨r.binding, downstream⟩

private theorem admission {ledger : Ledger} {s t : World} {read : History} {e : Row}
    (observed : ledger.lookup row.id s = .ok (read row.id) t)
    (verified : (BuildDecisions.receiver row.id.1.history row.id.2 ledger).verify row e s =
      .ok true t) : Admitted read row := by
  simp only [BuildDecisions.receiver, Subscribers.receiver] at verified
  split at verified
  · split at verified
    · obtain ⟨_, seen, _, hit⟩ := Inbox.verified_iff.mp verified
      cases observed.symm.trans seen
      exact hit
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok verified; vcgen
  · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok verified; vcgen

/-- Starting pending, at every finite cut either the same obligation
remains, or its exact receipt and the original admission both survive. -/
public theorem recover (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (steps : Path first last) :
    last.sender row.id = some ⟨row.binding, none⟩ ∨
      last.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.inbox row := by
  induction steps with
  | refl => exact .inl owed
  | tail _ step ih =>
    rcases ih with pending | ⟨receipt, stored⟩
    · cases step with
      | recipient => exact .inl pending
      | publish r =>
        left
        by_cases key : r.id = row.id
        · simp [TwoStageLedger.Keyed.State.record, key, pending]
        · dsimp only
          unfold TwoStageLedger.Keyed.State.record
          split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm key, pending]
      | submit r e observed verified since =>
        have stored := Inbox.present (row := r) (admission observed verified) since
        rw [Writer.exact_receipt verified]
        by_cases key : r.id = row.id
        · by_cases bind : r.binding = row.binding
          · have eq : r = row := by cases r; cases row; simp_all
            subst r
            exact .inr ⟨by simp [TwoStageLedger.Keyed.State.acknowledge,
              TwoStageLedger.Keyed.updateEntry, pending], stored⟩
          · left
            simp [TwoStageLedger.Keyed.State.acknowledge, key, pending, Ne.symm bind]
        · left
          dsimp only
          unfold TwoStageLedger.Keyed.State.acknowledge
          repeat split <;> try simp [TwoStageLedger.Keyed.updateEntry, Ne.symm key, pending]
    · obtain ⟨sender, inbox⟩ := projections (.single step)
      exact .inr ⟨Runtime.retained (Writer.updates sender) receipt,
        Inbox.present (row := row) stored inbox⟩

/-- The deployed retention check can read the journals at different
times. For a previously pending row, its positive result is equivalent
to an exact sender receipt at the first read and the original route. -/
public theorem retained_iff {later : Cut} {publisher recipient : Ledger}
    {history : String} {sub : Subscriber} {s u t : World}
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (steps : Path first last) (between : Path last later)
    (lookup : publisher.lookup row.id s = .ok (last.sender row.id) u)
    (read : recipient.lookup row.id u = .ok (later.inbox row.id) t) :
    BuildDecisions.retained publisher (BuildDecisions.receiver history sub recipient) row s =
      .ok true t ↔
      row.id.1.history = history ∧ row.id.2 = sub ∧ row.binding.destination = sub ∧
      last.sender row.id = some ⟨row.binding, some row⟩ := by
  rw [BuildDecisions.retained_iff]
  constructor
  · rintro ⟨source, route, target, _, _, found, _⟩
    exact ⟨source, route, target, by have eq := lookup.symm.trans found; injection eq⟩
  · rintro ⟨source, route, target, ack⟩
    rcases recover (row := row) owed steps with pending | ⟨_, stored⟩
    · simp [ack] at pending
    obtain ⟨downstream, kept⟩ := Inbox.present (row := row) stored (projections between).2
    rw [ack] at lookup
    rw [kept] at read
    exact ⟨source, route, target, u, downstream, lookup, read⟩

/-- Roll back just the inbox. A complete sender inventory still omits the
key, yet the combined state cannot be reached from the pending cut. -/
public theorem rollback (v : Visit row)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (receipt : v.state row.id = some ⟨row.binding, some row⟩) :
    v.Settled ∧ ¬ Path first ⟨v.state, first.inbox⟩ := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  refine ⟨⟨receipt, fun hit => by cases (v.pass.retry_iff row receipt read full unique).2.1.mp hit⟩,
    fun steps => ?_⟩
  rcases recover (row := row) owed steps with pending | ⟨_, _, stored⟩
  · simp [receipt] at pending
  · simp [fresh] at stored

/-- A fresh admission can commit while the sender still owes the row.
The inbox can process it before retry. A hidden sender commit instead
makes the next complete sweep omit the row. -/
public theorem replacement (visit : Visit row)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (steps : Path {first with inbox := (first.inbox.record row.id row.binding).2} last)
    (inventory : visit.state = last.sender) :
    last.inbox.record row.id row.binding = (.replayed, last.inbox) ∧
      (((row.id, row.binding) ∈ last.sender.journal.pending ∧ visit.pass.attempted row) ∨
        (visit.Settled ∧ last.sender.acknowledge row.id row.binding row = (.replayed, last.sender))) := by
  have stored : Admitted (first.inbox.record row.id row.binding).2 row :=
    ⟨none, by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩
  obtain ⟨prior, seen⟩ := Inbox.present (row := row) stored (projections steps).2
  refine ⟨by simp [TwoStageLedger.Keyed.State.record, seen], ?_⟩
  obtain ⟨_, _, read, full, unique⟩ := visit.inventory
  rw [inventory] at full
  rcases recover (first := {first with inbox := (first.inbox.record row.id row.binding).2})
      (row := row) owed steps with pending | ⟨ack, _⟩
  · exact .inl ⟨(TwoStageLedger.Keyed.State.mem_pending_iff last.sender row.id row.binding).mpr pending,
      (visit.pass.retry_iff row pending read full unique).2.2 rfl⟩
  · exact .inr ⟨⟨by rw [inventory, ack],
      fun hit => by cases (visit.pass.retry_iff row ack read full unique).2.1.mp hit⟩,
      by simp [TwoStageLedger.Keyed.State.acknowledge, ack]⟩

/-- Sender ledger reopened for this publisher and subscriber. -/
public abbrev sender (v : Visit row) := v.pass.sender (outboxScope row.id.1.history row.id.2)
/-- Recipient ledger reopened at the subscription’s pinned inbox. -/
public abbrev inbox (v : Visit row) := v.pass.inbox inboxScope
/-- Route guard used by the gateway for this subscription. -/
public abbrev handler (v : Visit row) :=
  BuildDecisions.receiver row.id.1.history row.id.2 (inbox v)

/-- The IO state at this row, following the exact preceding attempts,
including their errors, in the actual returned sweep. -/
public def Position (v : Visit row) (s : World) : Prop :=
  ∃ front rest start prior,
    (sender v).pending v.pass.start = .ok (front ++ row :: rest) start ∧
    Runtime.Walk (sender v) (handler v) start front prior s

private theorem splitWalk {v : Visit row} {s t : World} {rows : List Row}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (walk : Runtime.Walk (sender v) (handler v) s rows results t) (member : row ∈ rows) :
    ∃ front rest prior a b result,
      rows = front ++ row :: rest ∧ Runtime.Walk (sender v) (handler v) s front prior a ∧
      (attempt (sender v) (handler v) row).toBaseIO a = ⟨result, b⟩ ∧
      (row.id, result) ∈ results := by
  induction walk with
  | nil => cases member
  | cons tried _ ih =>
    rcases List.mem_cons.mp member with eq | later
    · subst eq
      exact ⟨[], _, [], _, _, _, rfl, .nil, tried, .head _⟩
    obtain ⟨front, rest, prior, _, _, _, rfl, head, run, hit⟩ := ih later
    exact ⟨_ :: front, rest, _ :: prior, _, _, _, rfl, .cons tried head, run, .tail _ hit⟩

/-- Completeness suffices to find the actual row, in any inventory order. -/
public theorem position (v : Visit row) (pending : v.state row.id = some ⟨row.binding, none⟩) :
    ∃ a b result, Position v a ∧
      (attempt (sender v) (handler v) row).toBaseIO a = ⟨result, b⟩ ∧
      (row.id, result) ∈ v.results := by
  obtain ⟨rows, _, read, full, _⟩ := v.inventory
  have trace := Runtime.reconcile_trace (sender v) (handler v) [] v.pass.start
  change (sender v).pending _ = _ at read
  rw [read] at trace
  obtain ⟨_, _, ran, walk⟩ := trace
  cases ran.symm.trans v.pass.reconciled
  simp [prioritize] at walk
  obtain ⟨_, _, _, _, _, _, rfl, head, run, hit⟩ :=
    splitWalk (v := v) walk ((full row).mpr ((TwoStageLedger.Keyed.State.mem_pending_iff v.state row.id row.binding).mpr pending))
  exact ⟨_, _, _, ⟨_, _, _, _, read, head⟩, run, hit⟩

/-- Joint availability and faithful primitive replies at this row. A peer
may already have written by the recheck. Otherwise there must be no
incompatible first deposit. The adapter supplies ordered linearization
points for the calls, without prescribing any returned write status. -/
public def Available (v : Visit row) (initial later : Cut) : Prop :=
  ∀ start, Position v start →
    ∃ seen a, Path initial seen ∧
      (seen.sender row.id = some ⟨row.binding, some row⟩ → Path seen later) ∧
      (sender v).lookup row.id start = .ok (seen.sender row.id) a ∧
      (seen.sender row.id = some ⟨row.binding, none⟩ →
        ∃ before checked writing b c d,
          Path seen before ∧
          (before.inbox row.id = none ∨ Admitted before.inbox row) ∧
          (inbox v).record row a = .ok (before.inbox.record row.id row.binding).1 b ∧
          Path {before with inbox := (before.inbox.record row.id row.binding).2} checked ∧
          (inbox v).lookup row.id b = .ok (checked.inbox row.id) c ∧
          Path checked writing ∧
          (sender v).acknowledge row row c = .ok (writing.sender.acknowledge row.id row.binding row).1 d ∧
          Path {writing with sender := (writing.sender.acknowledge row.id row.binding row).2} later)

private theorem verifiedStep {ledger : Ledger} {s t : World} {checked writing : Cut}
    (target : row.binding.destination = row.id.2)
    (lookup : ledger.lookup row.id s = .ok (checked.inbox row.id) t)
    (admitted : Admitted checked.inbox row) (concurrent : Path checked writing) :
    Step writing {writing with sender := (writing.sender.acknowledge row.id row.binding row).2} := by
  refine .submit writing row row lookup ?_ (projections concurrent).2
  simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true,
    Bool.and_self, ite_true, target]
  exact Inbox.verified_iff.mpr ⟨_, lookup, rfl, admitted⟩


private theorem error_at (v : Visit row) {s t : World} {cause : IO.Error}
    (pos : Position v s) (failed : attempt (sender v) (handler v) row s = .error cause t) :
    (row.id, .error cause) ∈ v.results := by
  obtain ⟨_, _, _, _, read, head⟩ := pos
  have trace := Runtime.reconcile_trace (sender v) (handler v) [] v.pass.start
  rw [read] at trace
  obtain ⟨_, _, ran, walk⟩ := trace
  cases ran.symm.trans v.pass.reconciled
  simp [prioritize] at walk
  obtain ⟨_, equal, next⟩ := Writer.after_prefix head walk
  cases next with
  | cons tried =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr failed] at tried
    cases tried
    rw [equal]
    exact List.mem_append_right _ (.head _)

/-- A deposit error cannot distinguish no change from a hidden commit.
A new receiver missing the admission would record again, even though
both sender inventories still show the same pending obligation. -/
public theorem interrupted (v : Visit row) {s a b : World} {cause : IO.Error}
    (target : row.binding.destination = row.id.2)
    (pos : Position v s)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (lookup : (sender v).lookup row.id s = .ok (first.sender row.id) a)
    (failed : (inbox v).record row a = .error cause b) :
    let delivered := {first with inbox := (first.inbox.record row.id row.binding).2}
    (row.id, .error cause) ∈ v.results ∧ Path first delivered ∧
      first.sender = delivered.sender ∧ (row.id, row.binding) ∈ delivered.sender.journal.pending ∧
      (first.inbox.record row.id row.binding).1 = .recorded ∧
      delivered.inbox.record row.id row.binding = (.replayed, delivered.inbox) ∧
      ¬ Path delivered first := by
  intro delivered
  have stored : delivered.inbox row.id = some ⟨row.binding, none⟩ := by
    simp [delivered, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  refine ⟨error_at v pos (t := b) ?_, .single (.recipient first _ (.record _ row)),
    rfl, (TwoStageLedger.Keyed.State.mem_pending_iff first.sender row.id row.binding).mpr owed,
    by simp [TwoStageLedger.Keyed.State.record, fresh],
    by simp [TwoStageLedger.Keyed.State.record, stored], ?_⟩
  · rw [owed] at lookup
    unfold handler
    rw [Writer.routed (route := ⟨row.id.2, v.recipient⟩) rfl rfl target]
    exact Inbox.interrupted lookup failed
  · intro back
    obtain ⟨_, wrong⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2
    simp [fresh] at wrong

/-- The acknowledgement call fails after a fresh deposit and read.
Both cuts admit the same returned row error. Only one owes a retry.
Changing either history back to the earlier cut can lose evidence.
Every other sender slot agrees before and after this submission. -/
public theorem lost (v : Visit row) {s a b c d : World} {cause : IO.Error}
    (target : row.binding.destination = row.id.2)
    (pos : Position v s)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (lookup : (sender v).lookup row.id s = .ok (first.sender row.id) a)
    (deposit : (inbox v).record row a = .ok (first.inbox.record row.id row.binding).1 b)
    (read : (inbox v).lookup row.id b = .ok ((first.inbox.record row.id row.binding).2 row.id) c)
    (failed : (sender v).acknowledge row row c = .error cause d) :
    let delivered := {first with inbox := (first.inbox.record row.id row.binding).2}
    let confirmed := {delivered with sender := (first.sender.acknowledge row.id row.binding row).2}
    (row.id, .error cause) ∈ v.results ∧
      Path first delivered ∧ Path delivered confirmed ∧
      (row.id, row.binding) ∈ delivered.sender.journal.pending ∧ Admitted delivered.inbox row ∧
      (row.id, row.binding) ∉ confirmed.sender.journal.pending ∧
      confirmed.sender row.id = some ⟨row.binding, some row⟩ ∧
      (∀ id, id ≠ row.id → confirmed.sender id = first.sender id) ∧
      ¬ Path confirmed delivered ∧ ¬ Path delivered first := by
  intro delivered confirmed
  have stored : delivered.inbox row.id = some ⟨row.binding, none⟩ := by
    simp [delivered, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  have acknowledged : confirmed.sender row.id = some ⟨row.binding, some row⟩ := by
    simp [confirmed, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed]
  have commit : Step delivered confirmed :=
    verifiedStep (checked := delivered) target read ⟨_, stored⟩ .refl
  refine ⟨error_at v pos (t := d) ?_, .single (.recipient first _ (.record _ row)),
    .single commit, (TwoStageLedger.Keyed.State.mem_pending_iff first.sender row.id row.binding).mpr owed,
    ⟨_, stored⟩, by simp [TwoStageLedger.Keyed.State.mem_pending_iff, acknowledged], acknowledged, ?_, ?_, ?_⟩
  · rw [owed] at lookup
    change (inbox v).lookup row.id b = .ok (delivered.inbox row.id) c at read
    rw [stored] at read
    rcases row with ⟨⟨event, sub⟩, dest, payload⟩
    change dest = sub at target
    subst dest
    have result := (Subscribers.acknowledgement_error_iff
      (sender := sender v) (route := fun _ => inbox v)
      (event := event) (sub := sub) (payload := payload) (cause := cause) (t := d)
      lookup deposit (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) read).2.mpr failed
    rw [Subscribers.routed] at result
    unfold handler
    rw [Writer.routed (route := ⟨sub, v.recipient⟩) rfl rfl rfl]
    exact result
  · intro id different
    simp [confirmed, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed, different]
  · intro back
    have wrong := Runtime.retained (Writer.updates (projections back).1) acknowledged
    simp [delivered, owed] at wrong
  · intro back
    obtain ⟨_, wrong⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2
    simp [fresh] at wrong

/-- The joint opportunity can encounter a peer receipt or obtain a
successful sender reply. If already admitted, the deposit in the latter
case actually replies with replay, independent of the consumer receipt. -/
public theorem service (v : Visit row)
    (target : row.binding.destination = row.id.2)
    (inventory : v.state = first.sender)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (available : Available v first last) :
    Path first last ∧ last.sender row.id = some ⟨row.binding, some row⟩ ∧
      Admitted last.inbox row ∧
      ((row.id, .ok .alreadyAcknowledged) ∈ v.results ∨
        ∃ start a b reply, Position v start ∧
          (sender v).lookup row.id start = .ok (some ⟨row.binding, none⟩) a ∧
          (Admitted first.inbox row → (inbox v).record row a = .ok .replayed b) ∧
          (reply = .recorded ∨ reply = .replayed) ∧
          (row.id, .ok (.acknowledgement reply)) ∈ v.results) := by
  obtain ⟨start, _, _, pos, run, hit⟩ := position v (inventory ▸ owed)
  obtain ⟨seen, a, prior, after, lookup, ready⟩ := available start pos
  rcases recover (row := row) owed prior with pending | ⟨ack, admitted⟩
  · rw [pending] at lookup
    obtain ⟨before, checked, writing, b, c, d, path, compatible, record, continued, read,
      concurrent, submitted, rest⟩ := ready pending
    have accept : ((before.inbox.record row.id row.binding).1 = .recorded ∨
        (before.inbox.record row.id row.binding).1 = .replayed) ∧
        Admitted (before.inbox.record row.id row.binding).2 row := by
      rcases compatible with fresh | ⟨downstream, known⟩
      · exact ⟨.inl (by simp [TwoStageLedger.Keyed.State.record, fresh]), none,
          by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩
      · exact ⟨.inr (by simp [TwoStageLedger.Keyed.State.record, known]), downstream,
          by simp [TwoStageLedger.Keyed.State.record, known]⟩
    obtain ⟨downstream, kept⟩ :=
      Inbox.present (row := row) accept.2 (projections continued).2
    have submit := verifiedStep target read ⟨_, kept⟩ concurrent
    rw [kept] at read
    have ran : attempt (sender v) (handler v) row start =
        .ok (.acknowledgement (writing.sender.acknowledge row.id row.binding row).1) d :=
      BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, a, b, c, _, downstream,
        lookup, record, accept.1, read, submitted⟩
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr ran] at run
    cases run
    have steps := path.tail (Step.recipient before _ (.record _ row)) |>.trans continued
      |>.trans concurrent
    have written :
        ((writing.sender.acknowledge row.id row.binding row).1 = .recorded ∨
          (writing.sender.acknowledge row.id row.binding row).1 = .replayed) ∧
        (writing.sender.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
      rcases recover (row := row) pending steps with live | ⟨live, _⟩ <;>
        simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, live]
    refine ⟨((prior.trans steps).tail submit).trans rest,
      Runtime.retained (Writer.updates (projections rest).1) written.2,
      Inbox.present (row := row) ⟨_, kept⟩
        ((projections concurrent).2.trans (projections rest).2),
      .inr ⟨_, _, b, _, pos, lookup, ?_, written.1, hit⟩⟩
    intro priorAdmission
    obtain ⟨_, known⟩ := Inbox.present (row := row) priorAdmission
      (projections (prior.trans path)).2
    simpa [TwoStageLedger.Keyed.State.record, known] using record
  · rw [ack] at lookup
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr (Writer.recheck lookup _)] at run
    cases run
    specialize after ack
    exact ⟨prior.trans after, Runtime.retained (Writer.updates (projections after).1) ack,
      Inbox.present (row := row) admitted (projections after).2, .inl hit⟩

/-- The deposit returns but its confirming read fails. A replacement whose
inventory still owes this row can meet a peer receipt or confirm the existing
deposit. Neither case requires a processing receipt. If already recorded at
restart, that separate receipt survives this visit. -/
public theorem confirmation_retry (v retry : Visit row)
    {s a b c : World} {cause : IO.Error} {next : Cut}
    (target : row.binding.destination = row.id.2)
    (pos : Position v s)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (lookup : (sender v).lookup row.id s = .ok (first.sender row.id) a)
    (deposit : (inbox v).record row a = .ok (first.inbox.record row.id row.binding).1 b)
    (failed : (inbox v).lookup row.id b = .error cause c)
    (continued : Path {first with inbox := (first.inbox.record row.id row.binding).2} next)
    (inventory : retry.state = next.sender)
    (pending : next.sender row.id = some ⟨row.binding, none⟩)
    (available : Available retry next last) :
    (row.id, .error cause) ∈ v.results ∧
    Path first last ∧ next.inbox.record row.id row.binding = (.replayed, next.inbox) ∧
    last.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.inbox row ∧
    (∀ receipt, next.inbox row.id = some ⟨row.binding, some receipt⟩ →
      last.inbox row.id = some ⟨row.binding, some receipt⟩) ∧
    ((row.id, .ok .alreadyAcknowledged) ∈ retry.results ∨
      ∃ start u w reply, Position retry start ∧
        (sender retry).lookup row.id start = .ok (some ⟨row.binding, none⟩) u ∧
        (inbox retry).record row u = .ok .replayed w ∧
        (reply = .recorded ∨ reply = .replayed) ∧
        (row.id, .ok (.acknowledgement reply)) ∈ retry.results) := by
  have accepted : (first.inbox.record row.id row.binding).1 = .recorded := by
    simp [TwoStageLedger.Keyed.State.record, fresh]
  have admitted : Admitted next.inbox row :=
    Inbox.present (row := row)
      ⟨none, by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩
      (projections continued).2
  obtain ⟨after, acknowledged, stored, result⟩ := service retry target inventory pending available
  refine ⟨error_at v pos (t := c) ?_,
    (continued.head (.recipient first _ (.record _ row))).trans after,
    (replacement retry owed fresh continued inventory).1, acknowledged, stored,
    fun _ known => Runtime.retained (projections after).2 known, ?_⟩
  · rw [owed] at lookup
    unfold handler
    rw [Writer.routed (route := ⟨row.id.2, v.recipient⟩) rfl rfl target]
    exact Inbox.confirmation_error lookup deposit (.inl accepted) failed
  · rcases result with peer | ⟨start, u, w, reply, position, read, record, ok, hit⟩
    · exact .inl peer
    · exact .inr ⟨start, u, w, reply, position, read, record admitted, ok, hit⟩

/-- The primitive contract is inhabited on the existing gateway example.
A replaying inbox and responsive sender allow settlement. Keeping the
sender at the old snapshot contradicts the very same observations. -/
public theorem replay (s : World) (cause : IO.Error) :
    ∃ (r : Row) (v : Visit r) (initial later : Cut),
      r.binding.destination = r.id.2 ∧ v.state = initial.sender ∧
      initial.sender r.id = some ⟨r.binding, none⟩ ∧ Admitted initial.inbox r ∧
      Available v initial later ∧ ¬ Available v initial initial := by
  let v := Visit.sample s cause true true
  let initial : Cut := ⟨Visit.waiting, Visit.waiting⟩
  let later := {initial with sender := (initial.sender.acknowledge Visit.item.id Visit.item.binding Visit.item).2}
  have owed : initial.sender Visit.item.id = some ⟨Visit.item.binding, none⟩ := by
    simp [initial, Visit.waiting]
  refine ⟨Visit.item, v, initial, later, rfl, rfl, owed, ⟨_, owed⟩, ?_, ?_⟩
  · intro start _
    refine ⟨initial, start, .refl, fun ack => by simp [owed] at ack, ?_, fun _ => ?_⟩
    · rw [owed]
      exact EIO.pure_eq _ _
    · have replayed : initial.inbox.record Visit.item.id Visit.item.binding = (.replayed, initial.inbox) := by
        simp [initial, Visit.waiting, TwoStageLedger.Keyed.State.record]
      refine ⟨initial, initial, initial, start, start, start, .refl, .inr ⟨_, owed⟩,
        by rw [replayed]; exact EIO.pure_eq _ _,
        by rw [replayed], ?_, .refl, ?_, .refl⟩
      · change (inbox v).lookup Visit.item.id start = .ok (initial.sender Visit.item.id) start
        rw [owed]
        exact EIO.pure_eq _ _
      · simp only [TwoStageLedger.Keyed.State.acknowledge, owed, ne_eq, not_true_eq_false, ite_false]
        exact EIO.pure_eq _ _
  · intro available
    have written := (service v rfl rfl owed available).2.1
    simp [owed] at written

/-- Eligibility can lapse and return. Count only visits to this occurrence's
scope. At a joint opportunity the adapter obligations apply only if the
row is actually reached. Subsequent clients may replace either endpoint. -/
public theorem recurring (runs : Nat → Visit row) (cuts : Nat → Cut)
    (eligible : Nat → Prop) (target : row.binding.destination = row.id.2)
    (inventories : ∀ i, (runs i).state = (cuts i).sender)
    (continuous : ∀ i, Path (cuts i) (cuts (i+1)))
    (start : Nat) (owed : (cuts start).sender row.id = some ⟨row.binding, none⟩)
    (opportunities : (∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).sender.journal.pending) →
      ∃ᶠ i in atTop, eligible i ∧ Available (runs i) (cuts i) (cuts (i+1))) :
    ∀ᶠ i in atTop, (runs i).Settled ∧ Admitted (cuts i).inbox row := by
  have path (i j : Nat) (le : i ≤ j) : Path (cuts i) (cuts j) := by
    induction le with
    | refl => exact .refl
    | step _ ih => exact ih.trans (continuous _)
  have progress : ∃ i ≥ start, (row.id, row.binding) ∉ (cuts i).sender.journal.pending := by
    by_contra stalled
    have pending : ∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).sender.journal.pending := by
      exact fun i le => by_contra fun absent => stalled ⟨i, le, absent⟩
    obtain ⟨i, le, _, available⟩ := frequently_atTop.mp (opportunities pending) start
    have served := service (runs i) target (inventories i)
      ((TwoStageLedger.Keyed.State.mem_pending_iff (cuts i).sender row.id row.binding).mp (pending i le))
      available
    have impossible := pending (i+1) (Nat.le_succ_of_le le)
    simp [TwoStageLedger.Keyed.State.mem_pending_iff, served.2.1] at impossible
  obtain ⟨i, le, absent⟩ := progress
  rcases recover (row := row) owed (path start i le) with pending | settled
  · exact (absent ((TwoStageLedger.Keyed.State.mem_pending_iff (cuts i).sender row.id row.binding).mpr pending)).elim
  apply eventually_atTop.mpr
  refine ⟨i, ?_⟩
  intro j hj
  obtain ⟨outbox, recipient⟩ := projections (path _ _ hj)
  have ack := Runtime.retained (Writer.updates outbox) settled.1
  rw [← inventories j] at ack
  obtain ⟨_, _, read, full, unique⟩ := (runs j).inventory
  exact ⟨⟨ack, fun hit => by cases ((runs j).pass.retry_iff row ack read full unique).2.1.mp hit⟩,
    Inbox.present (row := row) settled.2 recipient⟩

end Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery
