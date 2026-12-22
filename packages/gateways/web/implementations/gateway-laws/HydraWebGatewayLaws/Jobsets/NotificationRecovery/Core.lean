module

public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraNotificationsLaws.Notifications.Subscribers
public import HydraNotificationsPostgresLaws.Refinement
public import HydraNotificationsSQLiteLaws.Recovery
public import HydraCompletionLaws.Execution.BackendSubstitution.Refinement
import all HydraWebGatewayLaws.Jobsets.Notifications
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
  | recipient (c : Cut) (next : History) (change : Runtime.Update c.inbox next) : Step c {c with inbox := next}
  /-- Submit evidence verified against a read from the continuing inbox. -/
  | submit (c : Cut) (r evidence : Row) {ledger : Ledger} {s t : World} {read : History}
      (observed : ledger.lookup r.id s = .ok (read r.id) t)
      (verified : (BuildDecisions.receiver r.id.1.history r.id.2 ledger).verify r evidence s = .ok true t)
      (since : Updates read c.inbox) : Step c {c with sender := (c.sender.acknowledge r.id r.binding evidence).2}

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
    (verified : (BuildDecisions.receiver row.id.1.history row.id.2 ledger).verify row e s = .ok true t) : Admitted read row := by
  simp only [BuildDecisions.receiver, Subscribers.receiver] at verified
  split at verified <;> try exact absurd (EIO.pure_ok verified).1 (by decide)
  split at verified <;> try exact absurd (EIO.pure_ok verified).1 (by decide)
  obtain ⟨_, seen, _, hit⟩ := Inbox.verified_iff.mp verified; cases observed.symm.trans seen; exact hit

/-- Starting pending, at every finite cut either the same obligation
remains, or its exact receipt and the original admission both survive. -/
public theorem recover (owed : first.sender row.id = some ⟨row.binding, none⟩) (steps : Path first last) :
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
        · unfold TwoStageLedger.Keyed.State.record; split <;> simp [TwoStageLedger.Keyed.updateEntry, Ne.symm key, pending]
      | submit r e observed verified since =>
        have stored := Inbox.present (row := r) (admission observed verified) since
        rw [Writer.exact_receipt verified]
        by_cases key : r.id = row.id
        · by_cases bind : r.binding = row.binding
          · have : r = row := by cases r; cases row; simp_all
            subst r; exact .inr ⟨by simp [TwoStageLedger.Keyed.State.acknowledge, TwoStageLedger.Keyed.updateEntry, pending], stored⟩
          · exact .inl (by simp [TwoStageLedger.Keyed.State.acknowledge, key, pending, Ne.symm bind])
        · left; unfold TwoStageLedger.Keyed.State.acknowledge
          repeat split <;> try simp [TwoStageLedger.Keyed.updateEntry, Ne.symm key, pending]
    · obtain ⟨sender, inbox⟩ := projections (.single step)
      exact .inr ⟨Runtime.retained (Writer.updates sender) receipt, Inbox.present (row := row) stored inbox⟩

private theorem settled_of_ack {v : Visit row} {s : History}
    (inv : v.state = s) (ack : s row.id = some ⟨row.binding, some row⟩) : v.Settled := by
  obtain ⟨_, _, read, full, unique⟩ := v.inventory
  exact ⟨inv ▸ ack, fun hit => by cases (v.pass.retry_iff row (inv ▸ ack) read full unique).2.1.mp hit⟩

/-- Roll back just the inbox. A complete sender inventory still omits the
key, yet the combined state cannot be reached from the pending cut. -/
public theorem rollback (v : Visit row) (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none) (receipt : v.state row.id = some ⟨row.binding, some row⟩) :
    v.Settled ∧ ¬ Path first ⟨v.state, first.inbox⟩ := by
  refine ⟨settled_of_ack rfl receipt, fun steps => ?_⟩
  rcases recover (row := row) owed steps with pending | ⟨_, _, stored⟩ <;> simp_all

/-- A fresh admission can commit while the sender still owes the row.
The inbox can process it before retry. A hidden sender commit instead
makes the next complete sweep omit the row. -/
public theorem replacement (visit : Visit row) (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.inbox row.id = none)
    (steps : Path {first with inbox := (first.inbox.record row.id row.binding).2} last) (inventory : visit.state = last.sender) :
    last.inbox.record row.id row.binding = (.replayed, last.inbox) ∧
      (((row.id, row.binding) ∈ last.sender.journal.pending ∧ visit.pass.attempted row) ∨
        (visit.Settled ∧ last.sender.acknowledge row.id row.binding row = (.replayed, last.sender))) := by
  obtain ⟨prior, seen⟩ := Inbox.present (row := row)
    ⟨none, by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩ (projections steps).2
  refine ⟨by simp [TwoStageLedger.Keyed.State.record, seen], ?_⟩
  obtain ⟨_, _, read, full, unique⟩ := visit.inventory; rw [inventory] at full
  rcases recover (first := {first with inbox := (first.inbox.record row.id row.binding).2})
      (row := row) owed steps with pending | ⟨ack, _⟩
  · exact .inl ⟨(TwoStageLedger.Keyed.State.mem_pending_iff last.sender row.id row.binding).mpr pending,
      (visit.pass.retry_iff row pending read full unique).2.2 rfl⟩
  · exact .inr ⟨settled_of_ack inventory ack, by simp [TwoStageLedger.Keyed.State.acknowledge, ack]⟩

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
    ∃ front rest prior a b result, rows = front ++ row :: rest ∧ Runtime.Walk (sender v) (handler v) s front prior a ∧
      (attempt (sender v) (handler v) row).toBaseIO a = ⟨result, b⟩ ∧ (row.id, result) ∈ results := by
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
  simpa [prioritize] using reconcile_walk read v.pass.reconciled

/-- Completeness suffices to find the actual row, in any inventory order. -/
public theorem position (v : Visit row) (pending : v.state row.id = some ⟨row.binding, none⟩) :
    ∃ a b result, Position v a ∧
      (attempt (sender v) (handler v) row).toBaseIO a = ⟨result, b⟩ ∧
      (row.id, result) ∈ v.results := by
  obtain ⟨rows, _, read, full, _⟩ := v.inventory
  obtain ⟨_, _, _, _, _, _, rfl, head, run, hit⟩ := splitWalk (v := v) (visit_walk read)
    ((full row).mpr ((TwoStageLedger.Keyed.State.mem_pending_iff v.state row.id row.binding).mpr pending))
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
    (target : row.binding.destination = row.id.2) (lookup : ledger.lookup row.id s = .ok (checked.inbox row.id) t)
    (admitted : Admitted checked.inbox row) (concurrent : Path checked writing) :
    Step writing {writing with sender := (writing.sender.acknowledge row.id row.binding row).2} := by
  refine .submit writing row row lookup ?_ (projections concurrent).2
  simp only [BuildDecisions.receiver, Subscribers.receiver, beq_self_eq_true, Bool.and_self, ite_true, target]
  exact Inbox.verified_iff.mpr ⟨_, lookup, rfl, admitted⟩

private theorem error_at (v : Visit row) {s t : World} {cause : IO.Error}
    (pos : Position v s) (failed : attempt (sender v) (handler v) row s = .error cause t) : (row.id, .error cause) ∈ v.results := by
  obtain ⟨_, _, _, _, read, head⟩ := pos; obtain ⟨_, equal, next⟩ := Writer.after_prefix head (visit_walk read)
  cases next with | cons tried => rw [EIO.toBaseIO_eq_error.mpr failed] at tried; cases tried; rw [equal]; exact List.mem_append_right _ (.head _)

private theorem handler_routed (v : Visit row) (target : row.binding.destination = row.id.2) :
    attempt (sender v) (handler v) row = attempt (sender v) (Inbox.receiver (inbox v)) row := by
  unfold handler; exact Writer.routed (route := ⟨row.id.2, v.recipient⟩) rfl rfl target

/-- A deposit error cannot distinguish no change from a hidden commit.
A new receiver missing the admission would record again, even though
both sender inventories still show the same pending obligation. -/
public theorem interrupted (v : Visit row) {s a b : World} {cause : IO.Error}
    (target : row.binding.destination = row.id.2) (pos : Position v s)
    (owed : first.sender row.id = some ⟨row.binding, none⟩) (fresh : first.inbox row.id = none)
    (lookup : (sender v).lookup row.id s = .ok (first.sender row.id) a) (failed : (inbox v).record row a = .error cause b) :
    let delivered := {first with inbox := (first.inbox.record row.id row.binding).2}
    (row.id, .error cause) ∈ v.results ∧ Path first delivered ∧
      first.sender = delivered.sender ∧ (row.id, row.binding) ∈ delivered.sender.journal.pending ∧
      (first.inbox.record row.id row.binding).1 = .recorded ∧
      delivered.inbox.record row.id row.binding = (.replayed, delivered.inbox) ∧ ¬ Path delivered first := by
  intro delivered
  have stored : delivered.inbox row.id = some ⟨row.binding, none⟩ := by
    simp [delivered, TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]
  refine ⟨error_at v pos (t := b) (by rw [handler_routed v target]; exact Inbox.interrupted (owed ▸ lookup) failed),
    .single (.recipient first _ (.record _ row)), rfl,
    (TwoStageLedger.Keyed.State.mem_pending_iff first.sender row.id row.binding).mpr owed,
    by simp [TwoStageLedger.Keyed.State.record, fresh],
    by simp [TwoStageLedger.Keyed.State.record, stored], fun back => ?_⟩
  obtain ⟨_, wrong⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2; simp [fresh] at wrong

/-- The acknowledgement call fails after a fresh deposit and read.
Both cuts admit the same returned row error. Only one owes a retry.
Changing either history back to the earlier cut can lose evidence.
Every other sender slot agrees before and after this submission. -/
public theorem lost (v : Visit row) {s a b c d : World} {cause : IO.Error}
    (target : row.binding.destination = row.id.2) (pos : Position v s)
    (owed : first.sender row.id = some ⟨row.binding, none⟩) (fresh : first.inbox row.id = none)
    (lookup : (sender v).lookup row.id s = .ok (first.sender row.id) a)
    (deposit : (inbox v).record row a = .ok (first.inbox.record row.id row.binding).1 b)
    (read : (inbox v).lookup row.id b = .ok ((first.inbox.record row.id row.binding).2 row.id) c)
    (failed : (sender v).acknowledge row row c = .error cause d) :
    let delivered := {first with inbox := (first.inbox.record row.id row.binding).2}
    let confirmed := {delivered with sender := (first.sender.acknowledge row.id row.binding row).2}
    (row.id, .error cause) ∈ v.results ∧ Path first delivered ∧ Path delivered confirmed ∧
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
    fun back => by have w := Runtime.retained (Writer.updates (projections back).1) acknowledged; simp [delivered, owed] at w,
    fun back => by obtain ⟨_, w⟩ := Inbox.present (row := row) ⟨_, stored⟩ (projections back).2; simp [fresh] at w⟩
  change (inbox v).lookup row.id b = .ok (delivered.inbox row.id) c at read; rw [stored] at read
  rcases row with ⟨⟨event, sub⟩, dest, payload⟩; change dest = sub at target; subst dest
  have result := (Subscribers.acknowledgement_error_iff (sender := sender v) (route := fun _ => inbox v)
    (event := event) (sub := sub) (payload := payload) (cause := cause) (t := d)
    (owed ▸ lookup) deposit (.inl (by simp [TwoStageLedger.Keyed.State.record, fresh])) read).2.mpr failed
  rw [Subscribers.routed] at result; rw [handler_routed v rfl]; exact result

private theorem inbox_record_compat {before : History} (compatible : before row.id = none ∨ Admitted before row) :
    ((before.record row.id row.binding).1 = .recorded ∨ (before.record row.id row.binding).1 = .replayed) ∧
      Admitted (before.record row.id row.binding).2 row := by
  rcases compatible with fresh | ⟨downstream, known⟩
  · exact ⟨.inl (by simp [TwoStageLedger.Keyed.State.record, fresh]), none, by simp [TwoStageLedger.Keyed.State.record, TwoStageLedger.Keyed.updateEntry, fresh]⟩
  · exact ⟨.inr (by simp [TwoStageLedger.Keyed.State.record, known]), downstream, by simp [TwoStageLedger.Keyed.State.record, known]⟩

/-- The joint opportunity can encounter a peer receipt or obtain a
successful sender reply. If already admitted, the deposit in the latter
case actually replies with replay, independent of the consumer receipt. -/
public theorem service (v : Visit row) (target : row.binding.destination = row.id.2)
    (inventory : v.state = first.sender) (owed : first.sender row.id = some ⟨row.binding, none⟩)
    (available : Available v first last) :
    Path first last ∧ last.sender row.id = some ⟨row.binding, some row⟩ ∧ Admitted last.inbox row ∧
      ((row.id, .ok .alreadyAcknowledged) ∈ v.results ∨
        ∃ start a b reply, Position v start ∧ (sender v).lookup row.id start = .ok (some ⟨row.binding, none⟩) a ∧
          (Admitted first.inbox row → (inbox v).record row a = .ok .replayed b) ∧
          (reply = .recorded ∨ reply = .replayed) ∧ (row.id, .ok (.acknowledgement reply)) ∈ v.results) := by
  obtain ⟨start, _, _, pos, run, hit⟩ := position v (inventory ▸ owed)
  obtain ⟨seen, a, prior, after, lookup, ready⟩ := available start pos
  rcases recover (row := row) owed prior with pending | ⟨ack, admitted⟩
  · rw [pending] at lookup
    obtain ⟨before, checked, writing, b, c, d, path, compatible, record, continued, read, concurrent, submitted, rest⟩ := ready pending
    have accept := inbox_record_compat compatible
    obtain ⟨downstream, kept⟩ := Inbox.present (row := row) accept.2 (projections continued).2
    have submit := verifiedStep target read ⟨_, kept⟩ concurrent; rw [kept] at read
    have ran : attempt (sender v) (handler v) row start =
        .ok (.acknowledgement (writing.sender.acknowledge row.id row.binding row).1) d :=
      BuildDecisions.acknowledgement_iff.mpr ⟨rfl, rfl, target, a, b, c, _, downstream, lookup, record, accept.1, read, submitted⟩
    rw [EIO.toBaseIO_eq_ok.mpr ran] at run; cases run
    have steps := path.tail (Step.recipient before _ (.record _ row)) |>.trans continued |>.trans concurrent
    have written : ((writing.sender.acknowledge row.id row.binding row).1 = .recorded ∨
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
  · rw [ack] at lookup; rw [EIO.toBaseIO_eq_ok.mpr (Writer.recheck lookup _)] at run; cases run
    exact ⟨prior.trans (after ack), Runtime.retained (Writer.updates (projections (after ack)).1) ack,
      Inbox.present (row := row) admitted (projections (after ack)).2, .inl hit⟩

/-- The primitive contract is inhabited on the existing gateway example.
A replaying inbox and responsive sender allow settlement. Keeping the
sender at the old snapshot contradicts the very same observations. -/
public theorem replay (s : World) (cause : IO.Error) :
    ∃ (r : Row) (v : Visit r) (initial later : Cut),
      r.binding.destination = r.id.2 ∧ v.state = initial.sender ∧
      initial.sender r.id = some ⟨r.binding, none⟩ ∧ Admitted initial.inbox r ∧
      Available v initial later ∧ ¬ Available v initial initial := by
  let v := Visit.sample s cause true true; let initial : Cut := ⟨Visit.waiting, Visit.waiting⟩
  have owed : initial.sender Visit.item.id = some ⟨Visit.item.binding, none⟩ := by simp [initial, Visit.waiting]
  have replayed : initial.inbox.record Visit.item.id Visit.item.binding = (.replayed, initial.inbox) := by
    simp [initial, Visit.waiting, TwoStageLedger.Keyed.State.record]
  refine ⟨Visit.item, v, initial, {initial with sender := (initial.sender.acknowledge Visit.item.id Visit.item.binding Visit.item).2},
    rfl, rfl, owed, ⟨_, owed⟩, fun start _ => ⟨initial, start, .refl, fun ack => by simp [owed] at ack,
      by rw [owed]; exact EIO.pure_eq _ _, fun _ => ⟨initial, initial, initial, start, start, start, .refl, .inr ⟨_, owed⟩,
        by rw [replayed]; exact EIO.pure_eq _ _, by rw [replayed],
        by change (inbox v).lookup Visit.item.id start = .ok (initial.sender Visit.item.id) start; rw [owed]; exact EIO.pure_eq _ _,
        .refl, by simp only [TwoStageLedger.Keyed.State.acknowledge, owed, ne_eq, not_true_eq_false, ite_false]; exact EIO.pure_eq _ _, .refl⟩⟩,
    fun available => by have written := (service v rfl rfl owed available).2.1; simp [owed] at written⟩

/-- Eligibility can lapse and return. Count only visits to this occurrence's
scope. At a joint opportunity the adapter obligations apply only if the
row is actually reached. Subsequent clients may replace either endpoint. -/
public theorem recurring (runs : Nat → Visit row) (cuts : Nat → Cut) (eligible : Nat → Prop)
    (target : row.binding.destination = row.id.2) (inventories : ∀ i, (runs i).state = (cuts i).sender)
    (continuous : ∀ i, Path (cuts i) (cuts (i+1))) (start : Nat) (owed : (cuts start).sender row.id = some ⟨row.binding, none⟩)
    (opportunities : (∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).sender.journal.pending) →
      ∃ᶠ i in atTop, eligible i ∧ Available (runs i) (cuts i) (cuts (i+1))) :
    ∀ᶠ i in atTop, (runs i).Settled ∧ Admitted (cuts i).inbox row := by
  have path (i j : Nat) (le : i ≤ j) : Path (cuts i) (cuts j) := by
    induction le with | refl => exact .refl | step _ ih => exact ih.trans (continuous _)
  have progress : ∃ i ≥ start, (row.id, row.binding) ∉ (cuts i).sender.journal.pending := by
    by_contra stalled
    have pending : ∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).sender.journal.pending := fun i le => by_contra fun a => stalled ⟨i, le, a⟩
    obtain ⟨i, le, _, available⟩ := frequently_atTop.mp (opportunities pending) start
    have served := service (runs i) target (inventories i)
      ((TwoStageLedger.Keyed.State.mem_pending_iff (cuts i).sender row.id row.binding).mp (pending i le)) available
    have impossible := pending (i+1) (Nat.le_succ_of_le le); simp [TwoStageLedger.Keyed.State.mem_pending_iff, served.2.1] at impossible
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

open Filter Hydra.Controller.Notifications _root_.Hydra.Web.Jobsets.BuildNotifications.Subscription.Recovery Hydra.Semantics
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
    have found : ∃ exe, access = ⟨localJournal.pin, fun identity =>
        SQLite.resume exe localJournal.database identity >>= fun h => pure fun scope => h.publisher scope⟩ := by
      cases sqlite with
      | some exe =>
        dsimp only at setup; rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)] at setup
        obtain ⟨rfl, _⟩ := EIO.pure_ok setup; exact ⟨exe, rfl⟩
      | none =>
        dsimp only at setup; obtain ⟨path, _, _, ok⟩ := EIO.bind_ok setup
        cases path with | none => exact (EIO.throw_bind_ok_absurd ok).elim | some path =>
          dsimp only at ok; split at ok
          · rw [EIO.bind_of_ok _ (EIO.pure_eq _ _)] at ok; obtain ⟨rfl, _⟩ := EIO.pure_ok ok; exact ⟨⟨path⟩, rfl⟩
          · exact (EIO.throw_bind_ok_absurd ok).elim
    obtain ⟨exe, rfl⟩ := found
    obtain ⟨h, _, run, ok⟩ := EIO.bind_ok opened; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨.sqlite h, rfl, exe, localJournal.database, run⟩
  | postgres target identity =>
    obtain ⟨service, _, _, ok⟩ := EIO.bind_ok setup; obtain ⟨ha, _⟩ := EIO.pure_ok ok; cases ha
    obtain ⟨h, _, run, ok⟩ := EIO.bind_ok opened; obtain ⟨rfl, rfl⟩ := EIO.pure_ok ok
    exact ⟨.postgres h, rfl, service, run⟩

/-- Raw SQL evidence for the actual Pending call. -/
public def Pending (client : Client) (scope : String) (raw : Raw) (state : History)
    (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Pending h scope raw state s t
  | .postgres h => Postgres.Pending h scope raw state s t

private theorem Pending.answer {client : Client} {scope : String} {raw : Raw} {state : History} {s t : World}
    (call : Pending client scope raw state s t) :
    ∃ rows, (client.store scope).pending s = .ok rows t ∧
      (∀ r : Row, r ∈ rows ↔ (r.id, r.binding) ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup := by
  cases client with | sqlite => exact SQLite.Pending.inventory call | postgres => exact Postgres.Pending.inventory call

/-- Raw SQL evidence for the actual Lookup call. -/
public def Lookup (client : Client) (scope : String) (raw : Raw) (state : History)
    (key : Event × Subscriber) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Lookup h scope raw state key s t
  | .postgres h => Postgres.Lookup h scope raw state key s t

private theorem Lookup.answer {client : Client} {scope : String} {raw : Raw} {state : History}
    {key : Event × Subscriber} {s t : World} (call : Lookup client scope raw state key s t) :
    (client.store scope).lookup key s = .ok (state key) t := by
  cases client with | sqlite => exact SQLite.Lookup.result call | postgres => exact Postgres.Lookup.result call

/-- Raw SQL evidence for the actual Record call. -/
public def Record (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Record h scope raw after state r s t
  | .postgres h => Postgres.Record h scope raw after state r s t

private theorem Record.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World} (call : Record client scope raw after state r s t) :
    (client.store scope).record r s = .ok (state.record r.id r.binding).1 t := by
  cases client with | sqlite => exact SQLite.Record.result call | postgres => exact Postgres.Record.result call

private theorem Record.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World} (call : Record client scope raw after state r s t) :
    after = (raw.record (encodeRow r).id (encodeRow r).binding).2 := by
  cases client with | sqlite => exact SQLite.Record.effect call | postgres => exact Postgres.Record.effect call

/-- Raw SQL evidence for the actual Acknowledge call. -/
public def Acknowledge (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.Acknowledge h scope raw after state r r s t
  | .postgres h => Postgres.Acknowledge h scope raw after state r r s t

private theorem Acknowledge.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World} (call : Acknowledge client scope raw after state r s t) :
    (client.store scope).acknowledge r r s = .ok (state.acknowledge r.id r.binding r).1 t := by
  cases client with | sqlite => exact SQLite.Acknowledge.result call | postgres => exact Postgres.Acknowledge.result call

private theorem Acknowledge.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : World} (call : Acknowledge client scope raw after state r s t) :
    after = (raw.acknowledge (encodeRow r).id (encodeRow r).binding (encode r)).2 := by
  cases client with | sqlite => exact SQLite.Acknowledge.effect call | postgres => exact Postgres.Acknowledge.effect call

/-- Changes allowed in the recipient's projection, including arbitrary
downstream receipts. Only the outbox has a verification restriction. -/
public inductive Incoming : Raw → Raw → Prop where
  /-- Attempt to store the occurrence in the inbox. -/
  | deposit (q : Raw) (r : Row) : Incoming q (q.record (encodeRow r).id (encodeRow r).binding).2
  /-- Submit downstream evidence for an inbox entry. -/
  | process (q : Raw) (r evidence : Row) : Incoming q (q.acknowledge (encodeRow r).id (encodeRow r).binding (encode evidence)).2

private theorem incoming {q q' : Raw} {h : History} (fmt : Format) (rep : Represents q h)
    (steps : Relation.ReflTransGen Incoming q q') :
    ∃ next : History, Represents q' next ∧ Relation.ReflTransGen Runtime.Update h next := by
  induction steps with
  | refl => exact ⟨h, rep, .refl⟩
  | tail _ step ih =>
    obtain ⟨prior, prev, path⟩ := ih; cases step with
    | deposit r => exact ⟨_, (prev.record fmt.key fmt.destination fmt.payload r).2, path.tail (.record prior r)⟩
    | process r e => exact ⟨_, (prev.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt r e).2, path.tail (.acknowledge prior r e)⟩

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

private theorem sameCut (fmt : Format) {db : Tables} {x y : Cut} (l : Models db x) (r : Models db y) : x = y := by
  cases x; cases y
  exact congrArg₂ Cut.mk (l.sender.unique r.sender fmt.destination fmt.payload fmt.receipt)
    (l.recipient.unique r.recipient fmt.destination fmt.payload fmt.receipt)

/-- The raw mutations of authorized writers. A hidden commit counts even
on a lost reply. A sender submission requires the verifying read and the
inbox's intervening mutations, which may include downstream processing. -/
public inductive Commit : Tables → Tables → Prop where
  /-- Publish or retry one encoded obligation. -/
  | publish (db : Tables) (r : Row) : Commit db {db with outbox := (db.outbox.record (encodeRow r).id (encodeRow r).binding).2}
  /-- Apply one authorized recipient operation. -/
  | recipient (db : Tables) (q : Raw) (step : Incoming db.inbox q) : Commit db {db with inbox := q}
  /-- Submit a receipt after checking the continuing recipient history. -/
  | submit (db : Tables) (r e : Row) {client : Client} {s t : World} {prior : Raw} {view : History}
      (rep : Represents prior view) (read : Lookup client inboxScope prior view r.id s t)
      (verified : (BuildDecisions.receiver r.id.1.history r.id.2 (client.store inboxScope)).verify r e s = .ok true t)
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
    | publish r => refine ⟨_, ?_, path.tail (.publish c r)⟩; exact ⟨(out.record fmt.key fmt.destination fmt.payload r).2, inn⟩
    | recipient _ step => cases step with
      | deposit r => refine ⟨_, ?_, path.tail (.recipient c _ (.record c.inbox r))⟩; exact ⟨out, (inn.record fmt.key fmt.destination fmt.payload r).2⟩
      | process r e => refine ⟨_, ?_, path.tail (.recipient c _ (.acknowledge c.inbox r e))⟩; exact ⟨out, (inn.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt r e).2⟩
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
    (model : Models db c) (steps : Relation.ReflTransGen Commit db last.tables) : Path c last.cut := by
  obtain ⟨_, got, path⟩ := project fmt model steps; rwa [sameCut fmt got last.model] at path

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
    (returned : (Subscription.mk row.id.2 recipient).sweep journal row.id.1.history s = .ok results t) :
    ∃ (pass : Pass ⟨row.id.2, recipient⟩ journal row.id.1.history s results t) (publisher subscriber : Client),
      pass.sender = publisher.store ∧ pass.inbox = subscriber.store ∧
      Resumed journal.pin.identity s pass.opened publisher ∧ Resumed recipient.pin.identity pass.opened pass.start subscriber ∧
      ∀ (snapshot : Snapshot) u, Pending publisher (outboxScope row.id.1.history row.id.2)
        snapshot.tables.outbox snapshot.cut.sender pass.start u →
        ∃ run : Round row snapshot, run.results = results ∧ run.publisher = publisher ∧
          run.subscriber = subscriber ∧ run.start = s ∧ run.finish = t ∧
          run.journal = journal ∧ run.recipient = recipient := by
  obtain ⟨pass⟩ := sweep_iff.mp returned
  obtain ⟨publisher, pub, openPub⟩ := reopened outbox pass.resumed
  obtain ⟨subscriber, sub, openSub⟩ := reopened inbox pass.connected
  exact ⟨pass, publisher, subscriber, pub, sub, openPub, openSub, fun _ u scan =>
    ⟨⟨journal, recipient, s, t, results, pass, publisher, subscriber, pub, sub, u, scan⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Obtain completeness and key uniqueness from the database reply. -/
public def Round.visit (run : Round row first) : Visit row where
  journal := run.journal; recipient := run.recipient; start := run.start; finish := run.finish
  results := run.results; pass := run.pass; state := first.cut.sender
  inventory := by
    obtain ⟨t, scan⟩ := run.scan; obtain ⟨rows, read, full, unique⟩ := scan.answer
    exact ⟨rows, t, run.opened ▸ read, full, unique⟩

private theorem Round.sender_eq (run : Round row first) :
    sender run.visit = run.publisher.store (outboxScope row.id.1.history row.id.2) := congrFun run.opened _

private theorem Round.inbox_eq (run : Round row first) :
    Recovery.inbox run.visit = run.subscriber.store inboxScope := congrFun run.connected _

/-- The inventory read is followed in the actual gateway by precisely the
pending attempts. A retained exact acknowledgement therefore suppresses
the row even across a change of clients. -/
public theorem replacement (fmt : Format) (run : Round row last)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩) (changes : Relation.ReflTransGen Commit first.tables last.tables) :
    (Subscription.mk row.id.2 run.recipient).sweep run.journal row.id.1.history run.start = .ok run.results run.finish ∧
    ((last.cut.sender row.id = some ⟨row.binding, none⟩ ∧ run.pass.attempted row) ∨
      (run.visit.Settled ∧ Admitted last.cut.inbox row ∧
        last.cut.sender.acknowledge row.id row.binding row = (.replayed, last.cut.sender))) := by
  refine ⟨run.visit.returned, ?_⟩
  obtain ⟨_, _, read, full, unique⟩ := run.visit.inventory
  rcases recover (row := row) owed (interval fmt first.model changes) with pending | ⟨ack, seen⟩
  · exact .inl ⟨pending, (run.pass.retry_iff row pending read full unique).2.2 rfl⟩
  · exact .inr ⟨settled_of_ack rfl ack, seen, by simp [TwoStageLedger.Keyed.State.acknowledge, ack]⟩

/-- Successful SQL responses on the branch reached at the actual walk
position. A peer receipt at recheck needs no further calls. Otherwise
a compatible recipient must be available through admission and verification,
and the sender must answer the submission. No write status is prescribed. -/
public def Opportunity (run : Round row first) (later : Snapshot) : Prop :=
  ∀ start, Position run.visit start →
    ∃ (seen : Snapshot) (a : World),
      Relation.ReflTransGen Commit first.tables seen.tables ∧
      (seen.cut.sender row.id = some ⟨row.binding, some row⟩ → Relation.ReflTransGen Commit seen.tables later.tables) ∧
      Lookup run.publisher (outboxScope row.id.1.history row.id.2) seen.tables.outbox seen.cut.sender row.id start a ∧
      (seen.cut.sender row.id = some ⟨row.binding, none⟩ →
        ∃ (before checked writing : Snapshot) (inboxAfter senderAfter : Raw) (b c d : World),
          Relation.ReflTransGen Commit seen.tables before.tables ∧
          (before.cut.inbox row.id = none ∨ Admitted before.cut.inbox row) ∧
          Record run.subscriber inboxScope before.tables.inbox inboxAfter before.cut.inbox row a b ∧
          Relation.ReflTransGen Commit {before.tables with inbox := inboxAfter} checked.tables ∧
          Lookup run.subscriber inboxScope checked.tables.inbox checked.cut.inbox row.id b c ∧
          Relation.ReflTransGen Commit checked.tables writing.tables ∧
          Acknowledge run.publisher (outboxScope row.id.1.history row.id.2)
            writing.tables.outbox senderAfter writing.cut.sender row c d ∧
          Relation.ReflTransGen Commit {writing.tables with outbox := senderAfter} later.tables)

/-- Project each of the ordered calls, including intervening commits, to
the existing two-journal service contract. -/
public theorem available (fmt : Format) (run : Round row first) (ready : Opportunity run last) :
    Available run.visit first.cut last.cut := by
  intro start pos
  obtain ⟨seen, a, prior, rest, lookup, pending⟩ := ready start pos
  refine ⟨seen.cut, a, interval fmt first.model prior, fun ack => interval fmt seen.model (rest ack),
    run.sender_eq ▸ lookup.answer, fun owed => ?_⟩
  obtain ⟨before, checked, writing, _, _, b, c, d, path, compatible, record, continued, read, concurrent, ack, after⟩ := pending owed
  rw [record.effect] at continued; rw [ack.effect] at after
  refine ⟨before.cut, checked.cut, writing.cut, b, c, d, interval fmt seen.model path, compatible,
    run.inbox_eq ▸ record.answer, interval fmt ?_ continued, run.inbox_eq ▸ read.answer,
    interval fmt checked.model concurrent, run.sender_eq ▸ ack.answer, interval fmt ?_ after⟩
  · exact ⟨before.model.sender, (before.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩
  · exact ⟨(writing.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt row row).2, writing.model.recipient⟩

/-- Joint opportunities are needed only for a row that remains pending.
Each counted pass reopens independently and may return errors for other rows. -/
public theorem recurring (fmt : Format) (cuts : Nat → Snapshot) (runs : ∀ i, Round row (cuts i))
    (eligible : Nat → Prop) (target : row.binding.destination = row.id.2)
    (changes : ∀ i, Relation.ReflTransGen Commit (cuts i).tables (cuts (i+1)).tables)
    (start : Nat) (owed : (cuts start).cut.sender row.id = some ⟨row.binding, none⟩)
    (opportunities : (∀ i ≥ start, (row.id, row.binding) ∈ (cuts i).cut.sender.journal.pending) →
      ∃ᶠ i in atTop, eligible i ∧ Opportunity (runs i) (cuts (i+1))) :
    ∀ᶠ i in atTop, (runs i).visit.Settled ∧ Admitted (cuts i).cut.inbox row :=
  Recovery.recurring (fun i => (runs i).visit) (fun i => (cuts i).cut) eligible target
    (fun _ => rfl) (fun i => interval fmt (cuts i).model (changes i)) start owed
    fun pending => (opportunities pending).mono fun i h => ⟨h.1, available fmt (runs i) h.2⟩

/-- After a fresh admission, including a commit with an unseen reply,
every later deposit replays. A hidden sender commit suppresses the retry.
Without it, and without an intervening peer receipt, the retry is attempted. -/
public theorem retry (fmt : Format) (run : Round row last)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩) (fresh : first.cut.inbox row.id = none)
    (steps : Relation.ReflTransGen Commit
      {first.tables with inbox := (first.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2} last.tables) :
    last.cut.inbox.record row.id row.binding = (.replayed, last.cut.inbox) ∧
      (((row.id, row.binding) ∈ last.cut.sender.journal.pending ∧ run.pass.attempted row) ∨
        (run.visit.Settled ∧ last.cut.sender.acknowledge row.id row.binding row = (.replayed, last.cut.sender))) :=
  Recovery.replacement run.visit owed fresh
    (interval (db := {first.tables with inbox := (first.tables.inbox.record (encodeRow row).id (encodeRow row).binding).2})
      fmt ⟨first.model.sender, (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps) rfl

/-- A committed submission with no successful reply. The error alone
does not establish a commit. -/
public def Lost (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (cause : IO.Error) (s t : World) : Prop :=
  match client with
  | .sqlite h => SQLite.LostAcknowledge h scope raw after state r r cause s t
  | .postgres h => Postgres.LostAcknowledge h scope raw after state r r cause s t

private theorem Lost.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {cause : IO.Error} {s t : World} (call : Lost client scope raw after state r cause s t) :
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
    (target : row.binding.destination = row.id.2) (pos : Position run.visit s)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩) (fresh : first.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2) first.tables.outbox first.cut.sender row.id s a)
    (deposit : Record run.subscriber inboxScope first.tables.inbox inboxAfter first.cut.inbox row a b)
    (read : Lookup run.subscriber inboxScope inboxAfter (first.cut.inbox.record row.id row.binding).2 row.id b c)
    (failed : Lost run.publisher (outboxScope row.id.1.history row.id.2) first.tables.outbox senderAfter first.cut.sender row cause c d)
    (steps : Relation.ReflTransGen Commit ⟨senderAfter, inboxAfter⟩ last.tables) :
    (row.id, .error cause) ∈ run.results ∧ next.visit.Settled ∧
      last.cut.inbox.record row.id row.binding = (.replayed, last.cut.inbox) := by
  obtain ⟨error, effect⟩ := failed.answer
  obtain ⟨member, _, _, _, admitted, _, ack, _⟩ := Recovery.lost (first := first.cut) (cause := cause)
    (a := a) (b := b) (c := c) (d := d) run.visit target pos owed fresh (run.sender_eq ▸ lookup.answer)
    (run.inbox_eq ▸ deposit.answer) (run.inbox_eq ▸ read.answer) (run.sender_eq ▸ error)
  rw [effect, deposit.effect] at steps
  have path : Path ⟨(first.cut.sender.acknowledge row.id row.binding row).2,
      (first.cut.inbox.record row.id row.binding).2⟩ last.cut := interval fmt
    ⟨(first.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt row row).2,
      (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps
  obtain ⟨_, kept⟩ := Inbox.present (row := row) admitted (projections path).2
  exact ⟨member, settled_of_ack rfl (Runtime.retained (Writer.updates (projections path).1) ack),
    by simp [TwoStageLedger.Keyed.State.record, kept]⟩

end Backend

end Hydra.Web.Jobsets.BuildNotifications.Subscription
