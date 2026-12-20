module

public import HydraWebGatewayLaws.Jobsets.NotificationDelivery
public import HydraNotificationsLaws.Notifications.Subscribers.Recovery
public import HydraNotificationsPostgresLaws.Refinement
public import HydraNotificationsSQLiteLaws.Recovery
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraWebGatewayLaws.Jobsets.NotificationDelivery
import all HydraWeb.Jobsets.Notifications
import all HydraNotifications.Notifications.Runtime
import all HydraNotifications.Notifications
import all HydraNotifications.Notifications.Subscribers
import all HydraNotifications.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Inbox
import all HydraNotificationsPostgres.Postgres
import all HydraNotificationsSQLite.SQLite
import all HydraCompletionLaws.Execution.BackendSubstitution.Refinement

/-! Recovery, SQL refinement, finite concurrent interleavings, and cold
retry characterization for build-decision notification journals. -/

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
  | tail _ step ih => cases step with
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
  split at verified <;> try exact absurd (EIO.pure_ok verified).1 (by decide)
  split at verified <;> try exact absurd (EIO.pure_ok verified).1 (by decide)
  obtain ⟨_, seen, _, hit⟩ := Inbox.verified_iff.mp verified
  cases observed.symm.trans seen; exact hit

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
        left; by_cases key : r.id = row.id
        · simp [TwoStageLedger.Keyed.State.record, key, pending]
        · unfold TwoStageLedger.Keyed.State.record
          split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm key, pending]
      | submit r e observed verified since =>
        have stored := Inbox.present (row := r) (admission observed verified) since
        rw [Writer.exact_receipt verified]
        by_cases key : r.id = row.id
        · by_cases bind : r.binding = row.binding
          · have : r = row := by cases r; cases row; simp_all
            subst r
            exact .inr ⟨by simp [TwoStageLedger.Keyed.State.acknowledge,
              TwoStageLedger.Keyed.updateEntry, pending], stored⟩
          · exact .inl (by simp [TwoStageLedger.Keyed.State.acknowledge, key, pending, Ne.symm bind])
        · left; unfold TwoStageLedger.Keyed.State.acknowledge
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
    rw [ack] at lookup; rw [kept] at read
    exact ⟨source, route, target, u, downstream, lookup, read⟩

private theorem settled_of_ack {v : Visit row} {s : History}
    (inv : v.state = s) (ack : s row.id = some ⟨row.binding, some row⟩) : v.Settled := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  have h : v.state row.id = some ⟨row.binding, some row⟩ := inv ▸ ack
  exact ⟨h, fun hit => by cases (v.pass.retry_iff row h read full unique).2.1.mp hit⟩

/-- Roll back just the inbox. A complete sender inventory still omits the
key, yet the combined state cannot be reached from the pending cut. -/
public theorem rollback (v : Visit row)
    (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (receipt : v.state row.id = some ⟨row.binding, some row⟩) :
    v.Settled ∧ ¬ Path first ⟨v.state, first.inbox⟩ := by
  refine ⟨settled_of_ack rfl receipt, fun steps => ?_⟩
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
  · exact .inr ⟨settled_of_ack inventory ack,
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
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨[], _, [], _, _, _, rfl, .nil, tried, .head _⟩
    obtain ⟨front, rest, prior, _, _, _, rfl, head, run, hit⟩ := ih later
    exact ⟨_ :: front, rest, _ :: prior, _, _, _, rfl, .cons tried head, run, .tail _ hit⟩

private theorem visit_walk {v : Visit row} {rows : List Row} {start : World}
    (read : (sender v).pending v.pass.start = .ok rows start) :
    Runtime.Walk (sender v) (handler v) start rows v.results v.finish := by
  have trace := Runtime.reconcile_trace (sender v) (handler v) [] v.pass.start
  rw [read] at trace
  obtain ⟨_, _, ran, walk⟩ := trace
  cases ran.symm.trans v.pass.reconciled
  simpa [prioritize] using walk

/-- Completeness suffices to find the actual row, in any inventory order. -/
public theorem position (v : Visit row) (pending : v.state row.id = some ⟨row.binding, none⟩) :
    ∃ a b result, Position v a ∧
      (attempt (sender v) (handler v) row).toBaseIO a = ⟨result, b⟩ ∧
      (row.id, result) ∈ v.results := by
  obtain ⟨rows, _, read, full, _⟩ := v.inventory
  obtain ⟨_, _, _, _, _, _, rfl, head, run, hit⟩ :=
    splitWalk (v := v) (visit_walk read) ((full row).mpr ((TwoStageLedger.Keyed.State.mem_pending_iff v.state row.id row.binding).mpr pending))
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
  simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true, Bool.and_self, ite_true, target]
  exact Inbox.verified_iff.mpr ⟨_, lookup, rfl, admitted⟩

private theorem error_at (v : Visit row) {s t : World} {cause : IO.Error}
    (pos : Position v s) (failed : attempt (sender v) (handler v) row s = .error cause t) :
    (row.id, .error cause) ∈ v.results := by
  obtain ⟨_, _, _, _, read, head⟩ := pos
  obtain ⟨_, equal, next⟩ := Writer.after_prefix head (visit_walk read)
  cases next with
  | cons tried =>
    rw [EIO.toBaseIO_eq_error.mpr failed] at tried; cases tried; rw [equal]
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
    by simp [TwoStageLedger.Keyed.State.record, stored], fun back => ?_⟩
  · rw [owed] at lookup; unfold handler
    rw [Writer.routed (route := ⟨row.id.2, v.recipient⟩) rfl rfl target]
    exact Inbox.interrupted lookup failed
  · obtain ⟨_, wrong⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2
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
  refine ⟨error_at v pos (t := d) ?_, .single (.recipient first _ (.record _ row)),
    .single (verifiedStep (checked := delivered) target read ⟨_, stored⟩ .refl),
    (TwoStageLedger.Keyed.State.mem_pending_iff first.sender row.id row.binding).mpr owed,
    ⟨_, stored⟩, by simp [TwoStageLedger.Keyed.State.mem_pending_iff, acknowledged], acknowledged,
    fun id different => by simp [confirmed, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed, different],
    fun back => by have wrong := Runtime.retained (Writer.updates (projections back).1) acknowledged; simp [delivered, owed] at wrong,
    fun back => by obtain ⟨_, wrong⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2; simp [fresh] at wrong⟩
  rw [owed] at lookup
  change (inbox v).lookup row.id b = .ok (delivered.inbox row.id) c at read
  rw [stored] at read
  rcases row with ⟨⟨event, sub⟩, dest, payload⟩
  change dest = sub at target; subst dest
  have result := (Subscribers.acknowledgement_error_iff (sender := sender v) (route := fun _ => inbox v)
    (event := event) (sub := sub) (payload := payload) (cause := cause) (t := d)
    lookup deposit (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) read).2.mpr failed
  rw [Subscribers.routed] at result
  unfold handler; rw [Writer.routed (route := ⟨sub, v.recipient⟩) rfl rfl rfl]; exact result

private theorem inbox_record_compat {before : History}
    (compatible : before row.id = none ∨ Admitted before row) :
    ((before.record row.id row.binding).1 = .recorded ∨
      (before.record row.id row.binding).1 = .replayed) ∧
      Admitted (before.record row.id row.binding).2 row := by
  rcases compatible with fresh | ⟨downstream, known⟩
  · exact ⟨.inl (by simp [TwoStageLedger.Keyed.State.record, fresh]), none,
      by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩
  · exact ⟨.inr (by simp [TwoStageLedger.Keyed.State.record, known]), downstream,
      by simp [TwoStageLedger.Keyed.State.record, known]⟩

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
    have accept := inbox_record_compat compatible
    obtain ⟨downstream, kept⟩ := Inbox.present (row := row) accept.2 (projections continued).2
    have submit := verifiedStep target read ⟨_, kept⟩ concurrent
    rw [kept] at read
    have ran : attempt (sender v) (handler v) row start =
        .ok (.acknowledgement (writing.sender.acknowledge row.id row.binding row).1) d :=
      BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, a, b, c, _, downstream,
        lookup, record, accept.1, read, submitted⟩
    rw [EIO.toBaseIO_eq_ok.mpr ran] at run; cases run
    have steps := path.tail (Step.recipient before _ (.record _ row)) |>.trans continued |>.trans concurrent
    have written :
        ((writing.sender.acknowledge row.id row.binding row).1 = .recorded ∨
          (writing.sender.acknowledge row.id row.binding row).1 = .replayed) ∧
        (writing.sender.acknowledge row.id row.binding row).2 row.id = some ⟨row.binding, some row⟩ := by
      rcases recover (row := row) pending steps with live | ⟨live, _⟩ <;>
        simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, live]
    refine ⟨((prior.trans steps).tail submit).trans rest,
      Runtime.retained (Writer.updates (projections rest).1) written.2,
      Inbox.present (row := row) ⟨_, kept⟩ ((projections concurrent).2.trans (projections rest).2),
      .inr ⟨_, _, b, _, pos, lookup, fun priorAdmission => ?_, written.1, hit⟩⟩
    obtain ⟨_, known⟩ := Inbox.present (row := row) priorAdmission (projections (prior.trans path)).2
    simpa [TwoStageLedger.Keyed.State.record, known] using record
  · rw [ack] at lookup
    rw [EIO.toBaseIO_eq_ok.mpr (Writer.recheck lookup _)] at run; cases run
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
  · rw [owed] at lookup; unfold handler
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
  have owed : initial.sender Visit.item.id = some ⟨Visit.item.binding, none⟩ := by simp [initial, Visit.waiting]
  refine ⟨Visit.item, v, initial, later, rfl, rfl, owed, ⟨_, owed⟩, ?_, fun available => ?_⟩
  · intro start _
    refine ⟨initial, start, .refl, fun ack => by simp [owed] at ack, by rw [owed]; exact EIO.pure_eq _ _, fun _ => ?_⟩
    have replayed : initial.inbox.record Visit.item.id Visit.item.binding = (.replayed, initial.inbox) := by
      simp [initial, Visit.waiting, TwoStageLedger.Keyed.State.record]
    refine ⟨initial, initial, initial, start, start, start, .refl, .inr ⟨_, owed⟩,
      by rw [replayed]; exact EIO.pure_eq _ _, by rw [replayed],
      by change (inbox v).lookup Visit.item.id start = .ok (initial.sender Visit.item.id) start
         rw [owed]; exact EIO.pure_eq _ _, .refl,
      by simp only [TwoStageLedger.Keyed.State.acknowledge, owed, ne_eq, not_true_eq_false, ite_false]
         exact EIO.pure_eq _ _, .refl⟩
  · have written := (service v rfl rfl owed available).2.1; simp [owed] at written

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
    induction le with | refl => exact .refl | step _ ih => exact ih.trans (continuous _)
  have progress : ∃ i ≥ start, (row.id, row.binding) ∉ (cuts i).sender.journal.pending := by
    by_contra stalled
    have pending : ∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).sender.journal.pending :=
      fun i le => by_contra fun absent => stalled ⟨i, le, absent⟩
    obtain ⟨i, le, _, available⟩ := frequently_atTop.mp (opportunities pending) start
    have served := service (runs i) target (inventories i)
      ((TwoStageLedger.Keyed.State.mem_pending_iff (cuts i).sender row.id row.binding).mp (pending i le)) available
    have impossible := pending (i+1) (Nat.le_succ_of_le le)
    simp [TwoStageLedger.Keyed.State.mem_pending_iff, served.2.1] at impossible
  obtain ⟨i, le, absent⟩ := progress
  rcases recover (row := row) owed (path start i le) with pending | settled
  · exact (absent ((TwoStageLedger.Keyed.State.mem_pending_iff (cuts i).sender row.id row.binding).mpr pending)).elim
  exact eventually_atTop.mpr ⟨i, fun j hj => ⟨settled_of_ack (inventories j)
    (Runtime.retained (Writer.updates (projections (path _ _ hj)).1) settled.1),
    Inbox.present (row := row) settled.2 (projections (path _ _ hj)).2⟩⟩

end Recovery

/-! Refinement of gateway sweeps over two separately scoped SQL tables.
Silent commits and concurrent writers belong to the same ordered history.
The deployment supplies that order and protects each history on restart. -/

namespace Backend

open Filter Hydra.Controller.Notifications Recovery Hydra.Semantics
open BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- The format assumption for the persisted build-decision types. -/
public structure Format : Prop where
  /-- The event and subscriber pair round trips. -/
  key : Canonical (Event × Subscriber)
  /-- The destination subscriber round trips. -/
  destination : Canonical Subscriber
  /-- The decision payload round trips. -/
  payload : Canonical Payload
  /-- The complete occurrence round trips as a receipt. -/
  receipt : Canonical Row

/-- A handle obtained on this reopen. The two choices are independent. -/
public inductive Client where
  | sqlite (handle : SQLite.History)
  | postgres (handle : Postgres.History)

/-- Select the production store at the scope used by the gateway. -/
public def Client.store (client : Client) (scope : String) : Ledger :=
  match client with
  | .sqlite h => h.publisher scope
  | .postgres h => h.publisher scope

/-- A configured journal returned by the production gateway. -/
public def Configured (access : JournalAccess) : Prop :=
  ∃ journal sqlite s t, Journal.access journal sqlite s = .ok access t

/-- The concrete resume call at this pin, including its exact IO states. -/
public def Resumed (pin : String) (s t : World) : Client → Prop
  | .sqlite h => ∃ exe path, SQLite.resume exe path pin s = .ok h t
  | .postgres h => ∃ service, Postgres.resume service pin s = .ok h t

/-- A configured gateway can only reopen an actual adapter at the
configured pin. This checks the handle selection independently of any
assumptions about SQL replies or durable continuity. -/
public theorem reopened {access : JournalAccess} {s t : World} {stores : String → Ledger}
    (configured : Configured access)
    (opened : access.resume access.pin.identity s = .ok stores t) :
    ∃ client : Client, stores = client.store ∧ Resumed access.pin.identity s t client := by
  obtain ⟨journal, sqlite, u, v, setup⟩ := configured
  unfold Journal.access at setup
  cases journal with
  | sqlite localJournal =>
    have found : ∃ exe, access = ⟨localJournal.pin, fun identity => do
        let h ← SQLite.resume exe localJournal.database identity
        return fun scope => h.publisher scope⟩ := by
      cases sqlite with
      | some exe =>
        dsimp only at setup
        rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)] at setup
        obtain ⟨rfl, _⟩ := EIO.pure_ok setup
        exact ⟨exe, rfl⟩
      | none =>
        dsimp only at setup
        obtain ⟨path, _, _, ok⟩ := EIO.bind_ok setup
        cases path with
        | none => exact (EIO.throw_bind_ok_absurd ok).elim
        | some path =>
          dsimp only at ok
          split at ok
          · rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)] at ok
            obtain ⟨rfl, _⟩ := EIO.pure_ok ok
            exact ⟨⟨path⟩, rfl⟩
          · exact (EIO.throw_bind_ok_absurd ok).elim
    obtain ⟨exe, rfl⟩ := found
    obtain ⟨h, w, run, ok⟩ := EIO.bind_ok opened
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨.sqlite h, rfl, exe, localJournal.database, run⟩
  | postgres target identity =>
    obtain ⟨service, _, _, ok⟩ := EIO.bind_ok setup
    obtain ⟨ha, _⟩ := EIO.pure_ok ok
    cases ha
    obtain ⟨h, w, run, ok⟩ := EIO.bind_ok opened
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨.postgres h, rfl, service, run⟩

/-- Raw SQL evidence for the actual Pending call. -/
public def Pending (client : Client) (scope : String) (raw : Raw) (state : History)
    (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Pending h scope raw state s t
  | .postgres h => Postgres.Pending h scope raw state s t

private theorem Pending.answer {client : Client} {scope : String} {raw : Raw} {state : History}
    {s t : World}
    (call : Pending client scope raw state s t) :
    ∃ rows, (client.store scope).pending s = .ok rows t ∧
      (∀ r : Row, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧
      (rows.map Occurrence.id).Nodup := by
  cases client with
  | sqlite => exact SQLite.Pending.inventory call
  | postgres => exact Postgres.Pending.inventory call

/-- Raw SQL evidence for the actual Lookup call. -/
public def Lookup (client : Client) (scope : String) (raw : Raw) (state : History)
    (key : Event × Subscriber) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Lookup h scope raw state key s t
  | .postgres h => Postgres.Lookup h scope raw state key s t

private theorem Lookup.answer {client : Client} {scope : String} {raw : Raw} {state : History}
    {key : Event × Subscriber} {s t : World}
    (call : Lookup client scope raw state key s t) :
    (client.store scope).lookup key s = .ok (state key) t := by
  cases client with
  | sqlite => exact SQLite.Lookup.result call
  | postgres => exact Postgres.Lookup.result call

/-- Raw SQL evidence for the actual Record call. -/
public def Record (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Record h scope raw after state r s t
  | .postgres h => Postgres.Record h scope raw after state r s t

private theorem Record.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World}
    (call : Record client scope raw after state r s t) :
    (client.store scope).record r s = .ok (state.record r.id r.binding).1 t := by
  cases client with
  | sqlite => exact SQLite.Record.result call
  | postgres => exact Postgres.Record.result call

private theorem Record.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World}
    (call : Record client scope raw after state r s t) :
    after = (raw.record (encodeRow r).id (encodeRow r).binding).2 := by
  cases client with
  | sqlite => exact SQLite.Record.effect call
  | postgres => exact Postgres.Record.effect call

/-- Raw SQL evidence for the actual Acknowledge call. -/
public def Acknowledge (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Acknowledge h scope raw after state r r s t
  | .postgres h => Postgres.Acknowledge h scope raw after state r r s t

private theorem Acknowledge.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World}
    (call : Acknowledge client scope raw after state r s t) :
    (client.store scope).acknowledge r r s = .ok (state.acknowledge r.id r.binding r).1 t := by
  cases client with
  | sqlite => exact SQLite.Acknowledge.result call
  | postgres => exact Postgres.Acknowledge.result call

private theorem Acknowledge.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World}
    (call : Acknowledge client scope raw after state r s t) :
    after = (raw.acknowledge (encodeRow r).id (encodeRow r).binding (encode r)).2 := by
  cases client with
  | sqlite => exact SQLite.Acknowledge.effect call
  | postgres => exact Postgres.Acknowledge.effect call

/-- Changes allowed in the recipient's projection, including arbitrary
downstream receipts. Only the outbox has a verification restriction. -/
public inductive Incoming : Raw → Raw → Prop where
  /-- Attempt to store the occurrence in the inbox. -/
  | deposit (q : Raw) (r : Row) : Incoming q (q.record (encodeRow r).id (encodeRow r).binding).2
  /-- Submit downstream evidence for an inbox entry. -/
  | process (q : Raw) (r evidence : Row) :
      Incoming q (q.acknowledge (encodeRow r).id (encodeRow r).binding (encode evidence)).2

private theorem incoming {q q' : Raw} {h : History} (fmt : Format)
    (rep : Represents q h) (steps : Relation.ReflTransGen Incoming q q') :
    ∃ next : History, Represents q' next ∧ Relation.ReflTransGen Runtime.Update h next := by
  induction steps with
  | refl => exact ⟨h, rep, .refl⟩
  | tail _ step ih =>
    obtain ⟨prior, prev, path⟩ := ih
    cases step with
    | deposit r =>
      exact ⟨_, (prev.record fmt.key fmt.destination fmt.payload r).2, path.tail (.record prior r)⟩
    | process r e =>
      exact ⟨_, (prev.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt r e).2,
        path.tail (.acknowledge prior r e)⟩

/-- Restrict the databases to the subscription's outbox scope and inbox scope. -/
public structure Tables where
  /-- Sender rows at this publisher and subscriber. -/
  outbox : Raw
  /-- Recipient rows at the pinned inbox scope. -/
  inbox : Raw

/-- Both observations refer to the same pair of tables. -/
public structure Models (db : Tables) (cut : Cut) : Prop where
  /-- Encoded outbox rows represent the sender history. -/
  sender : Represents db.outbox cut.sender
  /-- Encoded inbox rows represent the recipient history. -/
  recipient : Represents db.inbox cut.inbox

private theorem sameCut (fmt : Format) {db : Tables} {x y : Cut}
    (l : Models db x) (r : Models db y) : x = y := by
  have left := l.sender.unique r.sender fmt.destination fmt.payload fmt.receipt
  have right := l.recipient.unique r.recipient fmt.destination fmt.payload fmt.receipt
  cases x; cases y
  exact congrArg₂ Cut.mk left right

/-- The raw mutations of authorized writers. A hidden commit counts even
on a lost reply. A sender submission requires the verifying read and the
inbox's intervening mutations, which may include downstream processing. -/
public inductive Commit : Tables → Tables → Prop where
  /-- Publish or retry one encoded obligation. -/
  | publish (db : Tables) (r : Row) :
      Commit db {db with outbox := (db.outbox.record (encodeRow r).id (encodeRow r).binding).2}
  /-- Apply one authorized recipient operation. -/
  | recipient (db : Tables) (q : Raw) (step : Incoming db.inbox q) :
      Commit db {db with inbox := q}
  /-- Submit a receipt after checking the continuing recipient history. -/
  | submit (db : Tables) (r e : Row) {client : Client} {s t : World}
      {prior : Raw} {view : History} (rep : Represents prior view)
      (read : Lookup client inboxScope prior view r.id s t)
      (verified : (BuildDecisions.receiver r.id.1.history r.id.2
        (client.store inboxScope)).verify r e s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior db.inbox) :
      Commit db {db with outbox := (db.outbox.acknowledge (encodeRow r).id (encodeRow r).binding (encode e)).2}

/-- Lift a finite raw interleaving to a typed history, starting only
with the initial representation. Replacement can leave both tables unchanged. -/
public theorem project (fmt : Format) {db db' : Tables} {cut : Cut}
    (model : Models db cut) (steps : Relation.ReflTransGen Commit db db') :
    ∃ later, Models db' later ∧ Path cut later := by
  induction steps with
  | refl => exact ⟨cut, model, .refl⟩
  | tail _ step ih =>
    obtain ⟨c, ⟨out, inn⟩, path⟩ := ih
    cases step with
    | publish r =>
      refine ⟨_, ?_, path.tail (.publish c r)⟩
      exact ⟨(out.record fmt.key fmt.destination fmt.payload r).2, inn⟩
    | recipient _ step =>
      cases step with
      | deposit r =>
        refine ⟨_, ?_, path.tail (.recipient c _ (.record c.inbox r))⟩
        exact ⟨out, (inn.record fmt.key fmt.destination fmt.payload r).2⟩
      | process r e =>
        refine ⟨_, ?_, path.tail (.recipient c _ (.acknowledge c.inbox r e))⟩
        exact ⟨out, (inn.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt r e).2⟩
    | submit r e rep read verified since =>
      obtain ⟨_, next, updates⟩ := incoming fmt rep since
      rw [next.unique inn fmt.destination fmt.payload fmt.receipt] at updates
      refine ⟨_, ?_, path.tail (.submit c r e read.answer verified updates)⟩
      exact ⟨(out.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt r e).2, inn⟩

/-- A database observation at a linearization point. -/
public structure Snapshot where
  /-- The two scoped tables at the cut. -/
  tables : Tables
  /-- The corresponding typed histories. -/
  cut : Cut
  /-- Agreement of the raw and typed entries. -/
  model : Models tables cut

private theorem interval (fmt : Format) {db : Tables} {c : Cut} {last : Snapshot}
    (model : Models db c) (steps : Relation.ReflTransGen Commit db last.tables) :
    Path c last.cut := by
  obtain ⟨_, got, path⟩ := project fmt model steps
  rwa [sameCut fmt got last.model] at path

/-- A returned sweep with the clients actually reopened by this gateway.
Supply the raw SQL inventory observation at its start, before any attempts. -/
public structure Round (row : Row) (initial : Snapshot) where
  /-- Sender journal access for this pass. -/
  journal : JournalAccess
  /-- Recipient journal access for this pass. -/
  recipient : JournalAccess
  /-- IO state before either reopen. -/
  start : World
  /-- IO state after the last attempt. -/
  finish : World
  /-- Ordered per-key replies, including errors. -/
  results : List ((Event × Subscriber) × Except IO.Error AttemptResult)
  /-- Gateway execution on the journals above. -/
  pass : Pass ⟨row.id.2, recipient⟩ journal row.id.1.history start results finish
  /-- Sender handle selected on reopen. -/
  publisher : Client
  /-- Recipient handle selected independently. -/
  subscriber : Client
  /-- The sender operations use this exact handle. -/
  opened : pass.sender = publisher.store
  /-- The receiver operations use this exact handle. -/
  connected : pass.inbox = subscriber.store
  /-- SQL inventory evidence after both opens and before the first attempt. -/
  scan : ∃ t, Pending publisher (outboxScope row.id.1.history row.id.2)
    initial.tables.outbox initial.cut.sender pass.start t

variable {row : Row} {first last : Snapshot}

/-- Starting with the returned configured gateway sweep, recover both
actual adapter opens. To form a round only the raw inventory observation
at the selected sender and IO state is needed. -/
public theorem configured {journal recipient : JournalAccess} {s t : World}
    {results : List ((Event × Subscriber) × Except IO.Error AttemptResult)}
    (outbox : Configured journal) (inbox : Configured recipient)
    (returned : (Subscription.mk row.id.2 recipient).sweep journal row.id.1.history s =
      .ok results t) :
    ∃ (pass : Pass ⟨row.id.2, recipient⟩ journal row.id.1.history s results t)
        (publisher subscriber : Client),
      pass.sender = publisher.store ∧ pass.inbox = subscriber.store ∧
      Resumed journal.pin.identity s pass.opened publisher ∧
      Resumed recipient.pin.identity pass.opened pass.start subscriber ∧
      ∀ (snapshot : Snapshot) u, Pending publisher (outboxScope row.id.1.history row.id.2)
        snapshot.tables.outbox snapshot.cut.sender pass.start u →
        ∃ run : Round row snapshot, run.results = results ∧ run.publisher = publisher ∧
          run.subscriber = subscriber ∧ run.start = s ∧ run.finish = t ∧
          run.journal = journal ∧ run.recipient = recipient := by
  obtain ⟨pass⟩ := sweep_iff.mp returned
  obtain ⟨publisher, pub, openPub⟩ := reopened outbox pass.resumed
  obtain ⟨subscriber, sub, openSub⟩ := reopened inbox pass.connected
  exact ⟨pass, publisher, subscriber, pub, sub, openPub, openSub, fun _ u scan =>
    ⟨⟨journal, recipient, s, t, results, pass, publisher, subscriber, pub, sub, u, scan⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Obtain completeness and key uniqueness from the database reply. -/
public def Round.visit (run : Round row first) : Visit row where
  journal := run.journal
  recipient := run.recipient
  start := run.start
  finish := run.finish
  results := run.results
  pass := run.pass
  state := first.cut.sender
  inventory := by
    obtain ⟨t, scan⟩ := run.scan
    obtain ⟨rows, read, full, unique⟩ := scan.answer
    exact ⟨rows, t, by rw [run.opened]; exact read, full, unique⟩

private theorem Round.sender_eq (run : Round row first) :
    sender run.visit = run.publisher.store (outboxScope row.id.1.history row.id.2) :=
  congrFun run.opened _

private theorem Round.inbox_eq (run : Round row first) :
    Recovery.inbox run.visit = run.subscriber.store inboxScope :=
  congrFun run.connected _

/-- The inventory read is followed in the actual gateway by precisely the
pending attempts. A retained exact acknowledgement therefore suppresses
the row even across a change of clients. -/
public theorem replacement (fmt : Format) (run : Round row last)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩)
    (changes : Relation.ReflTransGen Commit first.tables last.tables) :
    (Subscription.mk row.id.2 run.recipient).sweep run.journal row.id.1.history run.start =
      .ok run.results run.finish ∧
    ((last.cut.sender row.id = some ⟨row.binding, none⟩ ∧ run.pass.attempted row) ∨
      (run.visit.Settled ∧ Admitted last.cut.inbox row ∧
        last.cut.sender.acknowledge row.id row.binding row = (.replayed, last.cut.sender))) := by
  refine ⟨run.visit.returned, ?_⟩
  obtain ⟨_, _, read, full, unique⟩ := run.visit.inventory
  rcases recover (row := row) owed (interval fmt first.model changes) with pending | ⟨ack, seen⟩
  · exact .inl ⟨pending, (run.pass.retry_iff row pending read full unique).2.2 rfl⟩
  · exact .inr ⟨⟨ack, fun hit => by
      cases (run.pass.retry_iff row ack read full unique).2.1.mp hit⟩,
      seen, by simp [TwoStageLedger.Keyed.State.acknowledge, ack]⟩

/-- Successful SQL responses on the branch reached at the actual walk
position. A peer receipt at recheck needs no further calls. Otherwise
a compatible recipient must be available through admission and verification,
and the sender must answer the submission. No write status is prescribed. -/
public def Opportunity (run : Round row first) (later : Snapshot) : Prop :=
  ∀ start, Position run.visit start →
    ∃ (seen : Snapshot) (a : World),
      Relation.ReflTransGen Commit first.tables seen.tables ∧
      (seen.cut.sender row.id = some ⟨row.binding, some row⟩ →
        Relation.ReflTransGen Commit seen.tables later.tables) ∧
      Lookup run.publisher (outboxScope row.id.1.history row.id.2)
        seen.tables.outbox seen.cut.sender row.id start a ∧
      (seen.cut.sender row.id = some ⟨row.binding, none⟩ →
        ∃ (before checked writing : Snapshot) (inboxAfter senderAfter : Raw) (b c d : World),
          Relation.ReflTransGen Commit seen.tables before.tables ∧
          (before.cut.inbox row.id = none ∨ Admitted before.cut.inbox row) ∧
          Record run.subscriber inboxScope before.tables.inbox inboxAfter before.cut.inbox row a b ∧
          Relation.ReflTransGen Commit
            {before.tables with inbox := inboxAfter}
            checked.tables ∧
          Lookup run.subscriber inboxScope checked.tables.inbox checked.cut.inbox row.id b c ∧
          Relation.ReflTransGen Commit checked.tables writing.tables ∧
          Acknowledge run.publisher (outboxScope row.id.1.history row.id.2)
            writing.tables.outbox senderAfter writing.cut.sender row c d ∧
          Relation.ReflTransGen Commit
            {writing.tables with outbox := senderAfter}
            later.tables)

/-- Project each of the ordered calls, including intervening commits, to
the existing two-journal service contract. -/
public theorem available (fmt : Format) (run : Round row first)
    (ready : Opportunity run last) : Available run.visit first.cut last.cut := by
  intro start pos
  obtain ⟨seen, a, prior, rest, lookup, pending⟩ := ready start pos
  refine ⟨seen.cut, a, interval fmt first.model prior,
    fun ack => interval fmt seen.model (rest ack), by rw [run.sender_eq]; exact lookup.answer, ?_⟩
  intro owed
  obtain ⟨before, checked, writing, inboxAfter, senderAfter, b, c, d, path, compatible, record, continued, read,
    concurrent, ack, after⟩ := pending owed
  rw [record.effect] at continued
  rw [ack.effect] at after
  refine ⟨before.cut, checked.cut, writing.cut, b, c, d, interval fmt seen.model path,
    compatible, by rw [run.inbox_eq]; exact record.answer, interval fmt ?_ continued,
    by rw [run.inbox_eq]; exact read.answer, interval fmt checked.model concurrent,
    by rw [run.sender_eq]; exact ack.answer, interval fmt ?_ after⟩
  · exact ⟨before.model.sender,
      (before.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩
  · exact ⟨(writing.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt
      row row).2, writing.model.recipient⟩

/-- Joint opportunities are needed only for a row that remains pending.
Each counted pass reopens independently and may return errors for other rows. -/
public theorem recurring (fmt : Format) (cuts : Nat → Snapshot)
    (runs : ∀ i, Round row (cuts i)) (eligible : Nat → Prop)
    (target : row.binding.destination = row.id.2)
    (changes : ∀ i, Relation.ReflTransGen Commit (cuts i).tables (cuts (i+1)).tables)
    (start : Nat) (owed : (cuts start).cut.sender row.id = some ⟨row.binding, none⟩)
    (opportunities : (∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).cut.sender.journal.pending) →
      ∃ᶠ i in atTop, eligible i ∧ Opportunity (runs i) (cuts (i+1))) :
    ∀ᶠ i in atTop, (runs i).visit.Settled ∧ Admitted (cuts i).cut.inbox row := by
  apply Recovery.recurring (fun i => (runs i).visit) (fun i => (cuts i).cut) eligible target
    (fun _ => rfl) (fun i => interval fmt (cuts i).model (changes i)) start owed
  intro pending
  exact (opportunities pending).mono fun i h => ⟨h.1, available fmt (runs i) h.2⟩

/-- After a fresh admission, including a commit with an unseen reply,
every later deposit replays. A hidden sender commit suppresses the retry.
Without it, and without an intervening peer receipt, the retry is attempted. -/
public theorem retry (fmt : Format) (run : Round row last)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.cut.inbox row.id = none)
    (steps : Relation.ReflTransGen Commit
      {first.tables with inbox := (first.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2} last.tables) :
    last.cut.inbox.record row.id row.binding = (.replayed, last.cut.inbox) ∧
      (((row.id, row.binding) ∈ last.cut.sender.journal.pending ∧ run.pass.attempted row) ∨
        (run.visit.Settled ∧ last.cut.sender.acknowledge row.id row.binding row = (.replayed, last.cut.sender))) := by
  apply Recovery.replacement run.visit owed fresh _ rfl
  exact interval (db := {first.tables with inbox := (first.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2})
    fmt ⟨first.model.sender,
    (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps

/-- A committed submission with no successful reply. The error alone
does not establish a commit. -/
public def Lost (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (cause : IO.Error) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.LostAcknowledge h scope raw after state r r cause s t
  | .postgres h => Postgres.LostAcknowledge h scope raw after state r r cause s t

private theorem Lost.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {cause : IO.Error} {s t : World}
    (call : Lost client scope raw after state r cause s t) :
    (client.store scope).acknowledge r r s = .error cause t ∧
      after = (raw.acknowledge (encodeRow r).id (encodeRow r).binding (encode r)).2 := by
  cases client with
  | sqlite => exact ⟨SQLite.LostAcknowledge.result call, SQLite.LostAcknowledge.effect call⟩
  | postgres => exact ⟨Postgres.LostAcknowledge.result call, Postgres.LostAcknowledge.effect call⟩

/-- Lose the sender reply after a fresh admission and verification,
with no competing write during these calls. Any
combination of the two providers returns a row error. A replacement that
sees these commits and any further authorized writes must skip the row.
The recipient can already have processed it. -/
public theorem lost (fmt : Format) (run : Round row first) (next : Round row last)
    {s a b c d : World} {inboxAfter senderAfter : Raw} {cause : IO.Error}
    (target : row.binding.destination = row.id.2)
    (pos : Position run.visit s)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      first.tables.outbox first.cut.sender row.id s a)
    (deposit : Record run.subscriber inboxScope first.tables.inbox inboxAfter
      first.cut.inbox row a b)
    (read : Lookup run.subscriber inboxScope inboxAfter (first.cut.inbox.record row.id row.binding).2 row.id b c)
    (failed : Lost run.publisher (outboxScope row.id.1.history row.id.2)
      first.tables.outbox senderAfter first.cut.sender row cause c d)
    (steps : Relation.ReflTransGen Commit ⟨senderAfter, inboxAfter⟩ last.tables) :
    (row.id, .error cause) ∈ run.results ∧ next.visit.Settled ∧
      last.cut.inbox.record row.id row.binding = (.replayed, last.cut.inbox) := by
  obtain ⟨error, effect⟩ := failed.answer
  obtain ⟨member, _, _, _, admitted, _, ack, _⟩ :=
    Recovery.lost (first := first.cut) (cause := cause) (a := a) (b := b) (c := c) (d := d)
      run.visit target pos owed fresh (by rw [run.sender_eq]; exact lookup.answer)
        (by rw [run.inbox_eq]; exact deposit.answer) (by rw [run.inbox_eq]; exact read.answer)
        (by rw [run.sender_eq]; exact error)
  rw [effect, deposit.effect] at steps
  have path : Path ⟨(first.cut.sender.acknowledge row.id row.binding row).2,
      (first.cut.inbox.record row.id row.binding).2⟩ last.cut := interval fmt
    ⟨(first.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt row row).2,
      (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps
  have retained := Runtime.retained (Writer.updates (projections path).1) ack
  obtain ⟨_, kept⟩ := Inbox.present (row := row) admitted (projections path).2
  obtain ⟨_, _, scan, full, unique⟩ := next.visit.inventory
  exact ⟨member, ⟨retained, fun hit => by
    cases (next.pass.retry_iff row retained scan full unique).2.1.mp hit⟩,
    by simp [TwoStageLedger.Keyed.State.record, kept]⟩

end Backend

/-! Finite concurrent histories of returned writes at a fixed pair of
notification journals. A caller observes its own ordered replies. -/

namespace Interleaving

open Hydra.Controller.Notifications BuildDecisions JournalJson Hydra.Semantics
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend Recovery Hydra.BackendSubstitution.Refinement

open Hydra.WP
local notation "History" => State (Event × Subscriber) Subscriber Payload Row

/-- The two writes made during delivery. Each targets a different journal. -/
public inductive Operation where
  /-- Submit the occurrence to the inbox. -/
  | deposit
  /-- Acknowledge the occurrence with its own verified receipt. -/
  | submit

/-- One caller can make several attempts against the same slot. -/
public structure Call where
  /-- Worker identity within this interval. -/
  caller : Nat
  /-- Which journal is being written. -/
  operation : Operation
  /-- Exact occurrence, including its binding. -/
  row : Row

/-- Keep the entire call with its answer, including the proposed binding. -/
public abbrev Answer := Call × WriteResult

/-- Replay writes at their linearization points. This computes the journal
effects, independently of whether a worker was authorized to issue them. -/
public def write (c : Cut) (a : Call) : Answer × Cut :=
  match a.operation with
  | .deposit =>
    let p := c.inbox.record a.row.id a.row.binding
    ((a, p.1), {c with inbox := p.2})
  | .submit =>
    let p := c.sender.acknowledge a.row.id a.row.binding a.row
    ((a, p.1), {c with sender := p.2})

/-- Scope and client selection stay fixed for this comparison. Each
caller uses its own pair of reopened handles at the same two histories. -/
public structure Route where
  /-- Publisher history used in the outbox scope. -/
  history : String
  /-- Subscriber name and generation. -/
  subscriber : Subscriber
  /-- Handles for the continuing outbox. -/
  publisher : Nat → Client
  /-- Handles for the continuing inbox. -/
  recipient : Nat → Client

/-- Evidence for one answered SQL write. At a submission the receipt
must have been verified against the continuing inbox. The environment
supplies the order, the protected histories and the untouched frame. -/
public inductive Returned (route : Route) (a b : Snapshot) (call : Call) (reply : WriteResult) : Prop where
  /-- The inbox answered and the outbox did not change. -/
  | deposit {s t : World} (op : call.operation = .deposit)
      (sql : Record (route.recipient call.caller) inboxScope a.tables.inbox b.tables.inbox
        a.cut.inbox call.row s t)
      (answer : ((route.recipient call.caller).store inboxScope).record call.row s = .ok reply t)
      (frame : b.tables.outbox = a.tables.outbox)
  /-- The outbox answered a verified submission and the inbox stayed fixed during the write. -/
  | submit {s t u : World} {prior : Raw} {view : History}
      (op : call.operation = .submit)
      (rep : Represents prior view)
      (read : Lookup (route.recipient call.caller) inboxScope prior view call.row.id s t)
      (verified : (BuildDecisions.receiver route.history route.subscriber
        ((route.recipient call.caller).store inboxScope)).verify call.row call.row s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior a.tables.inbox)
      (sql : Acknowledge (route.publisher call.caller) (outboxScope route.history route.subscriber)
        a.tables.outbox b.tables.outbox a.cut.sender call.row t u)
      (answer : ((route.publisher call.caller).store (outboxScope route.history route.subscriber)).acknowledge
        call.row call.row t = .ok reply u)
      (frame : b.tables.inbox = a.tables.inbox)

variable {route : Route} {a b : Snapshot} {call : Call} {reply : WriteResult}

private theorem Returned.step (fmt : Format)
    (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
    (h : Returned route a b call reply) :
    write a.cut call = ((call, reply), b.cut) ∧ Commit a.tables b.tables := by
  cases h with
  | deposit op sql answer frame =>
    rw [sql.answer] at answer
    cases answer
    have effect := sql.effect
    have db : b.tables = {a.tables with inbox := (a.tables.inbox.record (encodeRow call.row).id (encodeRow call.row).binding).2} := by
      exact congrArg₂ Tables.mk frame effect
    refine ⟨?_, db.symm ▸ Commit.recipient a.tables _ (.deposit _ call.row)⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    apply sameCut fmt _ b.model
    constructor
    · rw [frame]; exact a.model.sender
    · rw [effect]; exact (a.model.recipient.record fmt.key fmt.destination fmt.payload call.row).2
  | submit op rep read verified since sql answer frame =>
    rw [sql.answer] at answer
    cases answer
    have effect := sql.effect
    rw [← history, ← sub] at verified
    have db : b.tables = {a.tables with outbox :=
        (a.tables.outbox.acknowledge (encodeRow call.row).id (encodeRow call.row).binding (encode call.row)).2} := by
      exact congrArg₂ Tables.mk effect frame
    refine ⟨?_, db.symm ▸ Commit.submit a.tables call.row call.row rep read verified since⟩
    simp only [write, op, Prod.mk.injEq, true_and]
    apply sameCut fmt _ b.model
    constructor
    · rw [effect]
      exact (a.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt call.row call.row).2
    · rw [frame]; exact a.model.recipient

/-- One supplied order of returned writes. The same snapshots explain
every caller. The deployment must exclude hidden or other intervening writes. -/
public inductive Trace (route : Route) : Snapshot → List Answer → Snapshot → Prop where
  /-- No returned writes and no change. -/
  | nil (a : Snapshot) : Trace route a [] a
  /-- Prepend one scoped callback at the first cut of the remaining history. -/
  | cons {a b c : Snapshot} {call : Call} {reply : WriteResult} {rest : List Answer}
      (history : call.row.id.1.history = route.history) (sub : call.row.id.2 = route.subscriber)
      (one : Returned route a b call reply) (more : Trace route b rest c) :
      Trace route a ((call, reply) :: rest) c

/-- Refine the joint order before projecting individual callers. -/
public theorem Trace.refines (fmt : Format) {answers : List Answer}
    (h : Trace route a answers b) :
    execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧ Path a.cut b.cut := by
  suffices execute write a.cut (answers.map Prod.fst) = (answers, b.cut) ∧
      Relation.ReflTransGen Commit a.tables b.tables from
    ⟨this.1, interval fmt a.model this.2⟩
  induction h with
  | nil => exact ⟨rfl, .refl⟩
  | cons history sub one _ ih =>
    obtain ⟨step, effect⟩ := one.step fmt history sub
    exact ⟨by simp only [List.map_cons, execute_cons, step, ih.1], ih.2.head effect⟩

private def change (op : Operation) (h : History) (r : Row) : WriteResult × History :=
  match op with
  | .deposit => h.record r.id r.binding
  | .submit => h.acknowledge r.id r.binding r

private theorem local_change (op : Operation) (h : History) (r : Row) :
    change op h r =
      let result := change op (fun _ => h r.id) r
      (result.1, Function.update h r.id (result.2 r.id)) := by
  cases op with
  | deposit =>
    cases found : h r.id with
    | none =>
      simp [change, TwoStageLedger.Keyed.State.record, found]
      funext k; by_cases hk : k = r.id <;>
        simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]
    | some entry =>
      by_cases eq : entry.binding = r.binding <;>
        simp [change, TwoStageLedger.Keyed.State.record, found, eq]
  | submit =>
    cases found : h r.id with
    | none =>
      simp [change, TwoStageLedger.Keyed.State.acknowledge, found]
    | some entry =>
      by_cases eq : entry.binding = r.binding <;> cases receipt : entry.receipt <;>
        simp [change, TwoStageLedger.Keyed.State.acknowledge, found, receipt, eq]
      funext k; by_cases hk : k = r.id <;>
        simp [TwoStageLedger.Keyed.updateEntry, Function.update, hk]

private theorem disjoint (op : Operation) (h : History) (r s : Row) (different : r.id ≠ s.id) :
    (change op (change op h r).2 s).1 = (change op h s).1 ∧
    (change op (change op h r).2 s).2 = (change op (change op h s).2 r).2 := by
  rw [local_change op (change op h r).2 s, local_change op (change op h s).2 r,
    local_change op h r, local_change op h s]
  simp only [Function.update_of_ne different, Function.update_of_ne different.symm]
  exact ⟨trivial, Function.update_comm different _ _ _⟩

/-- Adjacent writes by different callers to different journal slots.
This relation compares model executions. It does not grant authorization. -/
public inductive Swap : List Call → List Call → Prop where
  /-- Exchange two independent writes at the front. -/
  | pair (x y : Call) (tail : List Call) (workers : x.caller ≠ y.caller)
      (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) :
      Swap (x :: y :: tail) (y :: x :: tail)
  /-- Preserve a common earlier write. -/
  | under (x : Call) {left right : List Call} (rest : Swap left right) :
      Swap (x :: left) (x :: right)

private theorem independent (c : Cut) (x y : Call)
    (slots : x.operation ≠ y.operation ∨ x.row.id ≠ y.row.id) :
    (write (write c x).2 y).1 = (write c y).1 ∧
    (write (write c x).2 y).2 = (write (write c y).2 x).2 := by
  cases hx : x.operation <;> cases hy : y.operation
  · have h := disjoint .deposit c.inbox x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1,
      by simp only [write, hx, hy]; exact congrArg (Cut.mk c.sender) h.2⟩
  · simp [write, hx, hy]
  · simp [write, hx, hy]
  · have h := disjoint .submit c.sender x.row y.row (slots.resolve_left (by rw [hx, hy]; simp))
    exact ⟨by simp only [write, hx, hy]; exact congrArg (Prod.mk y) h.1,
      by simp only [write, hx, hy]; exact congrArg (fun s => Cut.mk s c.inbox) h.2⟩

/-- Project the supplied linearization order to one caller, retaining the
full requests and their replies. -/
public def observe (worker : Nat) (answers : List Answer) : List Answer :=
  answers.filter fun a => a.1.caller == worker

private theorem Swap.preserve {l r : List Call} (swap : Swap l r) (worker : Nat) (c : Cut) :
    (execute write c l).map (observe worker) id = (execute write c r).map (observe worker) id := by
  induction swap generalizing c with
  | pair x y tail workers slots =>
    obtain ⟨left, state⟩ := independent c x y slots
    have right := (independent c y x (slots.imp Ne.symm Ne.symm)).1
    have tag (a : Call) : (write c a).1.1 = a := by unfold write; split <;> rfl
    simp only [execute_cons, left, right, state, Prod.map, observe, List.filter_cons, tag]
    by_cases h : x.caller = worker
    · have other : y.caller ≠ worker := h ▸ workers.symm
      simp [h, other]
    · simp [h]
  | under x rest ih =>
    have h := ih (write c x).2
    have p := congrArg Prod.fst h
    have q := congrArg Prod.snd h
    simp only [Prod.map_fst, Prod.map_snd, id_eq, observe] at p q
    simp only [execute_cons, Prod.map, id_eq, observe, List.filter_cons, p, q]

/-- Compare *two* authorized linearizations. Different SQL clients can
serve each. The initial pair of histories and the two scopes must agree. -/
public theorem substitute {publisher recipient : Nat → Client} {x y : Snapshot} {left right : List Answer}
    (fmt : Format) (first : Trace route a left b)
    (second : Trace {route with publisher, recipient} x right y)
    (initial : a.cut = x.cut)
    (order : Relation.ReflTransGen Swap (left.map Prod.fst) (right.map Prod.fst))
    (worker : Nat) :
    observe worker left = observe worker right ∧ b.cut = y.cut := by
  have equal {l r : List Call} (moves : Relation.ReflTransGen Swap l r) :
      (execute write a.cut l).map (observe worker) id =
        (execute write a.cut r).map (observe worker) id := by
    induction moves with
    | refl => rfl
    | tail _ swap ih => exact ih.trans (swap.preserve worker a.cut)
  have result := equal order
  rw [(first.refines fmt).1, initial, (second.refines fmt).1] at result
  exact Prod.mk.inj result

/-- An isolated caller can win both writes. -/
public theorem isolated (c : Cut) (r : Row) (w : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    (execute write c [⟨w, .deposit, r⟩, ⟨w, .submit, r⟩]).1 =
      [(⟨w, .deposit, r⟩, .recorded), (⟨w, .submit, r⟩, .recorded)] := by
  simp [execute_cons, write, TwoStageLedger.Keyed.State.record,
    TwoStageLedger.Keyed.State.acknowledge, owed, fresh]
  rfl

/-- When the first depositor pauses, a second worker can win the
acknowledgement. The two first writes need not belong to one caller. -/
public theorem split_winners (c : Cut) (r : Row) (w v : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    (execute write c [⟨w, .deposit, r⟩, ⟨v, .deposit, r⟩, ⟨v, .submit, r⟩, ⟨w, .submit, r⟩]).1 =
      [(⟨w, .deposit, r⟩, .recorded), (⟨v, .deposit, r⟩, .replayed),
       (⟨v, .submit, r⟩, .recorded), (⟨w, .submit, r⟩, .replayed)] := by
  simp [execute_cons, write, TwoStageLedger.Keyed.State.record,
    TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, owed, fresh]
  rfl

private theorem needs_empty (c : Cut) (calls : List Call) (r : Row) (w : Nat)
    (won : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) :
    c.inbox r.id = none := by
  induction calls generalizing c with
  | nil => exact False.elim (List.not_mem_nil won)
  | cons x xs ih =>
    rw [execute_cons] at won
    rcases List.mem_cons.mp won with here | later
    · cases x with
      | mk i op row =>
        cases op <;> simp [write] at here
        obtain ⟨⟨_, rfl⟩, status⟩ := here
        cases found : c.inbox r.id with
        | none => rfl
        | some e =>
          rw [TwoStageLedger.Keyed.State.record_known _ _ _ _ found] at status
          split at status <;> contradiction
    · have empty := ih _ later
      unfold write at empty
      split at empty
      · unfold TwoStageLedger.Keyed.State.record at empty
        split at empty
        · by_cases same : r.id = x.row.id
          · simp [TwoStageLedger.Keyed.updateEntry, same] at empty
          · simpa [TwoStageLedger.Keyed.updateEntry, same] using empty
        · exact empty
      · exact empty

/-- No product of two isolated winners is a shared history. This holds
even with arbitrarily many intervening returned writes. -/
public theorem exclusive (c : Cut) (calls : List Call) (r : Row) (w v : Nat)
    (first : (⟨w, .deposit, r⟩, .recorded) ∈ (execute write c calls).1)
    (second : (⟨v, .deposit, r⟩, .recorded) ∈ (execute write c calls).1) : w = v := by
  induction calls generalizing c with
  | nil => exact False.elim (List.not_mem_nil first)
  | cons x xs ih =>
    rw [execute_cons] at first second
    have unique (i j : Nat) (here : (⟨i, .deposit, r⟩, .recorded) = (write c x).1)
        (later : (⟨j, .deposit, r⟩, .recorded) ∈ (execute write (write c x).2 xs).1) : False := by
      have key : x = ⟨i, .deposit, r⟩ := by
        have h := congrArg Prod.fst here
        unfold write at h
        split at h <;> exact h.symm
      subst x
      have empty := needs_empty _ _ _ _ later
      have start := needs_empty c (⟨i, .deposit, r⟩ :: xs) r i
        (by rw [execute_cons]; exact List.mem_cons.mpr (.inl here))
      simp [write, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, start] at empty
    rcases List.mem_cons.mp first with a | a <;> rcases List.mem_cons.mp second with b | b
    · exact congrArg (fun p : Answer => p.1.caller) (a.trans b.symm)
    · exact (unique _ _ a b).elim
    · exact (unique _ _ b a).elim
    · exact ih _ a b

/-- Swapping independent storage effects can invalidate the protocol.
An acknowledgement at the empty inbox cut has no authorized path. -/
public theorem missing_admission (c : Cut) (r : Row) (w : Nat)
    (owed : c.sender r.id = some ⟨r.binding, none⟩) (fresh : c.inbox r.id = none) :
    ¬ Path c (write c ⟨w, .submit, r⟩).2 := by
  intro path
  have h := recover owed path
  simp [write, TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry,
    owed, Admitted, fresh] at h

end Interleaving

/-! How much a cold notification retry can establish about a failed deposit. -/

namespace Retry

open Hydra.Controller.Notifications BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson
open Backend Recovery Interleaving Hydra.Semantics

open Hydra.WP
local notation "Between" => Relation.ReflTransGen Commit

/-- A failed inbox call with an independently established SQL commit. -/
public def Hidden (client : Client) (before : Snapshot) (after : Raw)
    (row : Row) (cause : IO.Error) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t
  | .postgres h => Postgres.LostRecord h inboxScope before.tables.inbox after before.cut.inbox row cause s t

/-- Three candidate explanations for a row error. The Boolean describes the
proposed effect on an empty slot. The actual protected cut is separate. -/
public inductive Stop (client : Client) (before : Snapshot) (row : Row)
    (cause : IO.Error) (s : World) : Bool → Raw → Prop where
  /-- The deposit failed and the protected table did not change. -/
  | absent {t : World} (failed : (client.store inboxScope).record row s = .error cause t) :
      Stop client before row cause s false before.tables.inbox
  /-- The deposit committed but its reply was lost. -/
  | hidden {after : Raw} {t : World} (sql : Hidden client before after row cause s t) :
      Stop client before row cause s true after
  /-- The deposit returned and the confirming lookup failed. -/
  | returned {after : Raw} {u t : World}
      (sql : Record client inboxScope before.tables.inbox after before.cut.inbox row s u)
      (failed : (client.store inboxScope).lookup row.id u = .error cause t) :
      Stop client before row cause s true after

/-- The post-call cut, before any peer work. -/
public def post (c : Cut) (r : Row) (committed : Bool) : Cut :=
  if committed then {c with inbox := (c.inbox.record r.id r.binding).2} else c

variable {row : Row} {initial before restart current : Snapshot} {cause : IO.Error}
  {s a : World} {committed : Bool} {after : Raw}

private theorem hidden_answer {client : Client} {t : World}
    (call : Hidden client before after row cause s t) :
    (client.store inboxScope).record row s = .error cause t ∧
      after = (before.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2 := by
  cases client with
  | sqlite => exact ⟨SQLite.LostRecord.result call, SQLite.LostRecord.effect call⟩
  | postgres => exact ⟨Postgres.LostRecord.result call, Postgres.LostRecord.effect call⟩

/-- The observed error is the same in each case. The independently
witnessed effect determines where to start the continuing history. -/
private theorem stopped (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    (pos : Position run.visit s)
    (owed : before.cut.sender row.id = some ⟨row.binding, none⟩)
    (fresh : before.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      before.tables.outbox before.cut.sender row.id s a)
    (failure : Stop run.subscriber before row cause a committed after) :
    (row.id, .error cause) ∈ run.results ∧
    Models ⟨before.tables.outbox, after⟩ (post before.cut row committed) ∧
    Path before.cut (post before.cut row committed) ∧
    (row.id, row.binding) ∈ (post before.cut row committed).sender.journal.pending := by
  have denied {t : World} (err : (run.subscriber.store inboxScope).record row a = .error cause t) :=
    (interrupted run.visit target pos owed fresh (by rw [run.sender_eq]; exact lookup.answer)
      (by rw [run.inbox_eq]; exact err) (a := a) (b := t) (cause := cause)).1
  have pending := (TwoStageLedger.Keyed.State.mem_pending_iff before.cut.sender row.id row.binding).mpr owed
  have changed := (before.model.recipient.record fmt.key fmt.destination fmt.payload row).2
  cases failure with
  | absent failed => exact ⟨denied failed, before.model, .refl, pending⟩
  | hidden sql =>
    obtain ⟨err, rfl⟩ := hidden_answer sql
    exact ⟨denied err, ⟨before.model.sender, changed⟩,
      .single (.recipient before.cut _ (.record _ row)), pending⟩
  | @returned after u t sql failed =>
    rw [sql.effect]
    refine ⟨error_at run.visit pos (t := t) ?_, ⟨before.model.sender, changed⟩,
      .single (.recipient before.cut _ (.record _ row)), pending⟩
    unfold handler
    rw [Writer.routed (route := ⟨row.id.2, run.recipient⟩) rfl rfl target, run.sender_eq, run.inbox_eq]
    have found := lookup.answer
    rw [owed] at found
    exact Inbox.confirmation_error found sql.answer
      (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) failed

/-- Read, deposit, confirm and submit at this position of the reopened
sweep. The two scoped tables are framed during the four calls. Supply
SQL evidence and cuts, without assuming any particular returned status. -/
public structure Contact (retry : Round row restart) (current last : Snapshot)
    (start : World) : Prop where
  /-- Exact IO states between the four callbacks. -/
  calls : ∃ u v w t,
    Lookup retry.publisher (outboxScope row.id.1.history row.id.2)
      current.tables.outbox current.cut.sender row.id start u ∧
    Record retry.subscriber inboxScope current.tables.inbox last.tables.inbox
      current.cut.inbox row u v ∧
    Lookup retry.subscriber inboxScope last.tables.inbox
      (current.cut.inbox.record row.id row.binding).2 row.id v w ∧
    Acknowledge retry.publisher (outboxScope row.id.1.history row.id.2)
      current.tables.outbox last.tables.outbox current.cut.sender row w t

/-- A fresh admission is exactly a vacant slot at the retry cut.
A matching admission instead replays, regardless of consumer progress. -/
public def Reply (c : Cut) (r : Row) (reply : WriteResult) : Prop :=
  (c.inbox r.id = none ∧ reply = .recorded) ∨ (Admitted c.inbox r ∧ reply = .replayed)

/-- One worker's pair of SQL writes, retaining its exact reopened clients. -/
public def clients (retry : Round row restart) : Interleaving.Route :=
  ⟨row.id.1.history, row.id.2, fun _ => retry.publisher, fun _ => retry.subscriber⟩

variable {last : Snapshot}

/-- The exact IO chain for this row, with the consumer receipt (if any)
kept separate from the occurrence submitted to the sender. -/
public def Confirmed (retry : Round row restart) (reply : WriteResult) (start finish : World) : Prop :=
  ∃ i j k downstream,
    (sender retry.visit).lookup row.id start = .ok (some ⟨row.binding, none⟩) i ∧
    (Recovery.inbox retry.visit).record row i = .ok reply j ∧
    (Recovery.inbox retry.visit).lookup row.id j = .ok (some ⟨row.binding, downstream⟩) k ∧
    (sender retry.visit).acknowledge row row k = .ok .recorded finish

/-- Authorize the submission using the actual confirmation read and
obtain the ordered pair of returned writes in the retrying sweep. -/
public theorem contact (fmt : Format) (retry : Round row restart)
    (target : row.binding.destination = row.id.2)
    (owed : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row)
    (ready : Contact retry current last s) :
    ∃ t reply, Confirmed retry reply s t ∧
      Reply current.cut row reply ∧
      attempt (sender retry.visit) (handler retry.visit) row s = .ok (.acknowledgement .recorded) t ∧
      Trace (clients retry) current
        [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨u, v, w, t, lookup, deposit, read, submit⟩ := ready.calls
  have rep := (current.model.recipient.record fmt.key fmt.destination fmt.payload row).2
  rw [← deposit.effect] at rep
  let check : Snapshot :=
    ⟨⟨current.tables.outbox, last.tables.inbox⟩,
     ⟨current.cut.sender, (current.cut.inbox.record row.id row.binding).2⟩, current.model.sender, rep⟩
  have stored : Reply current.cut row (current.cut.inbox.record row.id row.binding).1 ∧
      Admitted check.cut.inbox row := by
    have acc := inbox_record_compat compatible
    rcases compatible with empty | ⟨_, known⟩
    · exact ⟨.inl ⟨empty, by simp [TwoStageLedger.Keyed.State.record, empty]⟩, acc.2⟩
    · exact ⟨.inr ⟨⟨_, known⟩, by simp [TwoStageLedger.Keyed.State.record, known]⟩, acc.2⟩
  have verified : (BuildDecisions.receiver row.id.1.history row.id.2
      (retry.subscriber.store inboxScope)).verify row row v = .ok true w := by
    simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true,
      Bool.and_self, ite_true, target]
    exact Inbox.verified_iff.mpr ⟨_, read.answer, rfl, stored.2⟩
  have accepted := submit.answer
  have ack : (current.cut.sender.acknowledge row.id row.binding row).1 = .recorded := by
    simp [TwoStageLedger.Keyed.State.acknowledge, owed]
  rw [ack] at accepted
  have pending := lookup.answer
  rw [owed] at pending
  obtain ⟨downstream, kept⟩ := stored.2
  have checked := read.answer
  rw [show (current.cut.inbox.record row.id row.binding).2 row.id = _ from kept] at checked
  have evidence : Confirmed retry (current.cut.inbox.record row.id row.binding).1 s t := by
    unfold Confirmed
    rw [retry.sender_eq, retry.inbox_eq]
    exact ⟨u, v, w, downstream, pending, deposit.answer, checked, accepted⟩
  refine ⟨t, _, evidence, stored.1, ?_,
    .cons (b := check) rfl rfl (.deposit rfl deposit deposit.answer rfl)
      (.cons rfl rfl (.submit rfl rep read verified .refl submit accepted rfl) (.nil _))⟩
  have ok : (current.cut.inbox.record row.id row.binding).1 = .recorded ∨
      (current.cut.inbox.record row.id row.binding).1 = .replayed := stored.1.imp And.right And.right
  unfold handler
  rw [retry.sender_eq, retry.inbox_eq]
  exact BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, u, v, w, _, downstream,
    pending, deposit.answer, ok, checked, accepted⟩

variable {observed : Snapshot} {u v : World}

/-- The first sweep and a separate protected observation at its exact
post-effect cut. The environment supplies the order, with no intervening
writes before this read. The caller may learn of the error later. -/
public structure Failure (run : Round row initial) (before observed : Snapshot)
    (cause : IO.Error) (committed : Bool) (u v : World) : Prop where
  /-- Earlier rows of the sweep can have changed the journals. -/
  prior : Between initial.tables before.tables
  /-- This row still has its original obligation. -/
  owed : before.cut.sender row.id = some ⟨row.binding, none⟩
  /-- The slot was empty immediately before the attempt. -/
  fresh : before.cut.inbox row.id = none
  /-- The failing attempt did not change the sender. -/
  frame : observed.tables.outbox = before.tables.outbox
  /-- Supply the actual post-table, independently of the callback error. -/
  failed : ∃ s a, Position run.visit s ∧
    Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      before.tables.outbox before.cut.sender row.id s a ∧
    Stop run.subscriber before row cause a committed observed.tables.inbox
  /-- The recipient reads the exact key in the protected post-table. -/
  read : Lookup run.subscriber inboxScope observed.tables.inbox observed.cut.inbox row.id u v

/-- At the fixed first cut the independent read distinguishes absence
from either kind of commit, even though all three give the same row error. -/
public theorem distinguish (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    (h : Failure run before observed cause committed u v) :
    (row.id, .error cause) ∈ run.results ∧
    Path initial.cut observed.cut ∧ observed.cut = post before.cut row committed ∧
    observed.cut.sender row.id = some ⟨row.binding, none⟩ ∧
    (run.subscriber.store inboxScope).lookup row.id u =
      .ok (if committed then some ⟨row.binding, none⟩ else none) v := by
  obtain ⟨_, _, pos, lookup, failure⟩ := h.failed
  obtain ⟨error, model, path, _⟩ := stopped fmt run target pos h.owed h.fresh lookup failure
  have same : observed.cut = post before.cut row committed :=
    sameCut fmt observed.model ⟨by rw [h.frame]; exact model.sender, model.recipient⟩
  refine ⟨error, ?_, same, ?_, ?_⟩
  · rw [same]; exact (interval fmt initial.model h.prior).trans path
  · rw [same]; cases committed <;> exact h.owed
  · rw [h.read.answer, same]
    cases committed <;>
      simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]

/-- The same independent read cannot support both explanations, even
if different post-snapshots or end tokens were proposed for it. -/
public theorem unique (fmt : Format) (run : Round row initial)
    (target : row.binding.destination = row.id.2)
    {other : Snapshot} {w : World} {alternative : Bool}
    (one : Failure run before observed cause committed u v)
    (two : Failure run before other cause alternative u w) : committed = alternative := by
  have left := (distinguish fmt run target one).2.2.2.2
  have right := (distinguish fmt run target two).2.2.2.2
  have eq := left.symm.trans right
  cases committed <;> cases alternative <;> first | rfl | cases eq

/-- Follow the failed row across restart to a pending recheck and four
responsive calls. An unchanged vacancy gives a fresh deposit. Either
earlier commit forces replay. A receipt already observed upon restart
survives. Other rows and downstream processing may advance in the gaps. -/
public theorem cold (fmt : Format) (run : Round row initial) (retry : Round row restart)
    (target : row.binding.destination = row.id.2)
    (h : Failure run before observed cause committed u v)
    (gap : Between observed.tables restart.tables)
    (prefixWork : Between restart.tables current.tables)
    (pending : current.cut.sender row.id = some ⟨row.binding, none⟩)
    (compatible : committed = false → current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row)
    (ready : ∀ start, Position retry.visit start → Contact retry current last start) :
    (row.id, .error cause) ∈ run.results ∧
    (row.id, .ok (.acknowledgement .recorded)) ∈ retry.results ∧
    Path initial.cut last.cut ∧
    last.cut.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.cut.inbox row ∧
    (∀ receipt, restart.cut.inbox row.id = some ⟨row.binding, some receipt⟩ →
      last.cut.inbox row.id = some ⟨row.binding, some receipt⟩) ∧
    ∃ start finish reply, Position retry.visit start ∧ Confirmed retry reply start finish ∧
      Reply current.cut row reply ∧ (committed = true → reply = .replayed) ∧
      Trace (clients retry) current
        [(⟨0, .deposit, row⟩, reply), (⟨0, .submit, row⟩, .recorded)] last := by
  obtain ⟨err, path, same, owed, _⟩ := distinguish fmt run target h
  have first := interval fmt observed.model gap
  have prior := interval fmt restart.model prefixWork
  have inventory : retry.visit.state row.id = some ⟨row.binding, none⟩ := by
    rcases recover (row := row) owed first with live | ⟨known, _⟩
    · exact live
    · have kept := Runtime.retained (Writer.updates (projections prior).1) known
      simp [pending] at kept
  have replay (yes : committed = true) : Admitted current.cut.inbox row := by
    apply Inbox.present (row := row) _ (projections (first.trans prior)).2
    rw [same, yes]
    exact ⟨none, by simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, h.fresh]⟩
  have valid : current.cut.inbox row.id = none ∨ Admitted current.cut.inbox row := by
    cases e : committed with
    | true => exact .inr (replay e)
    | false => exact compatible e
  obtain ⟨start, _, _, pos, tried, hit⟩ := position retry.visit inventory
  obtain ⟨finish, reply, answer, status, success, trace⟩ :=
    contact fmt retry target pending valid (ready start pos)
  rw [EIO.toBaseIO_eq_ok.mpr success] at tried
  cases tried
  obtain ⟨execution, done⟩ := trace.refines fmt
  have settled : last.cut.sender row.id = some ⟨row.binding, some row⟩ := by
    rw [← show _ = last.cut from congrArg Prod.snd execution]
    change (current.cut.sender.acknowledge row.id row.binding row).2 row.id = _
    simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, pending]
  have admitted : Admitted last.cut.inbox row := by
    rcases recover (row := row) pending done with left | right
    · simp [settled] at left
    · exact right.2
  refine ⟨err, hit, ((path.trans first).trans prior).trans done, settled, admitted,
    fun _ kept => Runtime.retained (projections (prior.trans done)).2 kept,
    start, _, reply, pos, answer, status, ?_, trace⟩
  intro yes
  rcases status with ⟨empty, _⟩ | ⟨_, eq⟩
  · obtain ⟨_, stored⟩ := replay yes
    simp [stored] at empty
  · exact eq

/-- A peer completes the same delivery after the independent observation.
The first effect determines the peer's deposit status. The replacement
sweep omits the settled key, while a direct replay returns the original
occurrence and preserves the consumer's separate receipt. The supplied
order concerns effects and does not order the two sweep returns. -/
public theorem peer_settled (fmt : Format) (run : Round row initial)
    (peer : Round row observed) (reopened : Round row restart)
    (target : row.binding.destination = row.id.2)
    (failure : Failure run before observed cause committed u v)
    (ready : ∀ start, Position peer.visit start → Contact peer observed last start)
    {processed : Snapshot} {receipt : Row}
    (work : Between last.tables processed.tables)
    (consumer : processed.cut.inbox row.id = some ⟨row.binding, some receipt⟩)
    (gap : Between processed.tables restart.tables)
    {recipient : Client}
    (again : Record recipient inboxScope restart.tables.inbox after restart.cut.inbox row s a) :
    let deposit : WriteResult := if committed then .replayed else .recorded
    (row.id, .error cause) ∈ run.results ∧
    (row.id, .ok (.acknowledgement .recorded)) ∈ peer.results ∧
    (∃ start finish, Position peer.visit start ∧ Confirmed peer deposit start finish) ∧
    Trace (clients peer) observed
      [(⟨0, .deposit, row⟩, deposit), (⟨0, .submit, row⟩, .recorded)] last ∧
    last.cut = ⟨(before.cut.sender.acknowledge row.id row.binding row).2,
      (before.cut.inbox.record row.id row.binding).2⟩ ∧
    Path initial.cut restart.cut ∧ reopened.visit.Settled ∧
    restart.cut.inbox row.id = some ⟨row.binding, some receipt⟩ ∧
    restart.cut.inbox.record row.id row.binding = (.replayed, restart.cut.inbox) ∧
    (recipient.store inboxScope).record row s = .ok .replayed a ∧
    (BuildDecisions.receiver row.id.1.history row.id.2 (recipient.store inboxScope)).deliver row s =
      .ok (some row) a ∧ after = restart.tables.inbox := by
  obtain ⟨_, _, same, owed, _⟩ := distinguish fmt run target failure
  have empty (no : committed = false) : observed.cut.inbox row.id = none := by
    rw [same, no]
    exact failure.fresh
  obtain ⟨error, answer, path, settled, _, _, start, finish, reply, pos, confirmed, status, forced, trace⟩ :=
    cold fmt run peer target failure .refl .refl owed (fun no => .inl (empty no)) ready
  have result : reply = if committed then TwoStageLedger.Keyed.WriteResult.replayed else .recorded := by
    cases eq : committed with
    | true => exact forced eq
    | false =>
      rcases status with ⟨_, fresh⟩ | ⟨⟨_, present⟩, _⟩
      · exact fresh
      · rw [empty eq] at present
        contradiction
  subst reply
  have journals : last.cut = ⟨(before.cut.sender.acknowledge row.id row.binding row).2,
      (before.cut.inbox.record row.id row.binding).2⟩ := by
    rw [← show _ = last.cut from congrArg Prod.snd (trace.refines fmt).1]
    change Cut.mk (observed.cut.sender.acknowledge row.id row.binding row).2
      (observed.cut.inbox.record row.id row.binding).2 = _
    rw [same]
    cases committed
    · rfl
    · simp [post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, failure.fresh]
  have first := interval fmt last.model work
  have second := interval fmt processed.model gap
  have suffix := first.trans second
  have kept := Runtime.retained (projections second).2 consumer
  have known := Runtime.retained (Writer.updates (projections suffix).1) settled
  have replay : restart.cut.inbox.record row.id row.binding = (.replayed, restart.cut.inbox) := by
    simp [TwoStageLedger.Keyed.State.record, kept]
  have returned : (recipient.store inboxScope).record row s = .ok .replayed a := by
    simpa only [replay] using again.answer
  refine ⟨error, answer, ⟨start, finish, pos, confirmed⟩, trace, journals, path.trans suffix,
    settled_of_ack rfl known, kept, replay, returned, ?_, ?_⟩
  · simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true,
      Bool.and_self, ite_true, target, Inbox.receiver]
    rw [EIO.bind_of_ok _ returned]
    exact EIO.pure_eq _ _
  · rw [again.effect]
    have raw := (restart.model.recipient.record fmt.key fmt.destination fmt.payload row).1
    rw [replay] at raw
    unfold TwoStageLedger.Keyed.State.record at raw ⊢
    split at raw <;> first | contradiction | rfl

/-- Even a reader of both complete later journals cannot decide which
attempt first deposited the row. After no effect a peer can fill the
slot. After a hidden commit no peer action is necessary. -/
public theorem peer_fill (c : Cut) (r : Row) (fresh : c.inbox r.id = none) :
    let later := post c r true
    post c r false ≠ later ∧
    Path (post c r false) later ∧ Path (post c r true) later ∧
    later.inbox.record r.id r.binding = (.replayed, later.inbox) ∧
    ¬ ∃ infer : Cut → Bool, ∀ committed cut,
      Path (post c r committed) cut → infer cut = committed := by
  intro later
  have filled : Path (post c r false) later := .single (.recipient c _ (.record _ r))
  have stored : later.inbox r.id = some ⟨r.binding, none⟩ := by
    simp [later, post, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  refine ⟨?_, filled, .refl, by simp [TwoStageLedger.Keyed.State.record, stored], ?_⟩
  · intro eq
    rw [← eq] at stored
    simp [post, fresh] at stored
  · rintro ⟨infer, correct⟩
    have wrong := (correct false later filled).symm.trans (correct true later .refl)
    contradiction

end Retry

end Hydra.Web.Jobsets.BuildNotifications.Subscription
