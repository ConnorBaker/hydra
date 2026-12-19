module

public import HydraWebGatewayLaws.Jobsets.NotificationRecovery
import all HydraWebGatewayLaws.Jobsets.NotificationRecovery
import all HydraWebGatewayLaws.Jobsets.NotificationService
import all HydraWeb.Jobsets.Notifications
import HydraFoundationProof.WP
public import HydraNotificationsPostgres.Refinement
public import HydraNotificationsSQLite.Recovery
public import HydraNotificationsJson.Recovery
import all HydraNotificationsPostgres.Postgres
import all HydraNotificationsSQLite.SQLite
import all HydraNotifications.Notifications
public import HydraNotificationsLaws.Notifications
import all HydraNotifications.Notifications.BuildDecisions
public import HydraNotificationsLaws.Notifications.BuildDecisions
import all HydraNotifications.Notifications.Subscribers
public import HydraNotificationsLaws.Notifications.Subscribers
import all HydraNotifications.Notifications.Runtime
public import HydraWebGatewayLaws.Jobsets.Notifications
public import HydraNotificationsLaws.Notifications.Runtime
public import HydraNotificationsJsonLaws.Recovery
public import HydraNotificationsPostgresLaws.Refinement
public import HydraNotificationsSQLiteLaws.Recovery

/-! Refinement of gateway sweeps over two separately scoped SQL tables.
Silent commits and concurrent writers belong to the same ordered history.
The deployment supplies that order and protects each history on restart. -/

namespace Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend

open Filter Hydra.Controller.Notifications Recovery
open BuildDecisions JournalJson
open BuildDecisions.V1 (outboxScope inboxScope)
open scoped Hydra.Controller.Notifications.OccurrenceJson

local notation "Token" => ST.Internal.Void IO.RealWorld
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
public def Resumed (pin : String) (s t : Token) : Client → Prop
  | .sqlite h => ∃ exe path, SQLite.resume exe path pin s = .ok h t
  | .postgres h => ∃ service, Postgres.resume service pin s = .ok h t

/-- A configured gateway can only reopen an actual adapter at the
configured pin. This checks the handle selection independently of any
assumptions about SQL replies or durable continuity. -/
public theorem reopened {access : JournalAccess} {s t : Token} {stores : String → Ledger}
    (configured : Configured access)
    (opened : access.resume access.pin.identity s = .ok stores t) :
    ∃ client : Client, stores = client.store ∧ Resumed access.pin.identity s t client := by
  obtain ⟨journal, sqlite, u, v, setup⟩ := configured
  unfold Journal.access at setup
  cases journal with
  | sqlite localJournal =>
    have step {α β : Type} {x : IO α} {f : α → IO β} {b' : β} {u0 v0 : Token}
        (hx : (x >>= f) u0 = .ok b' v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b' v0 := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    have found : ∃ exe, access = ⟨localJournal.pin, fun identity => do
        let h ← SQLite.resume exe localJournal.database identity
        return fun scope => h.publisher scope⟩ := by
      cases sqlite with
      | some exe =>
        dsimp only at setup
        have hok : ⟨localJournal.pin, fun identity => do
            let h ← SQLite.resume exe localJournal.database identity
            return fun scope => h.publisher scope⟩ = access := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in
          apply Triple.of_ok setup; vcgen; simp_all
        exact ⟨exe, hok.symm⟩
      | none =>
        dsimp only at setup
        obtain ⟨path, _, _, ok⟩ := step setup
        cases path with
        | none => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen
        | some path =>
          dsimp only at ok
          split at ok
          · have hok : ⟨localJournal.pin, fun identity => do
                let h ← SQLite.resume ⟨path⟩ localJournal.database identity
                return fun scope => h.publisher scope⟩ = access := by
              open Hydra.WP Std.WP in set_option experimental.vcgen true in
              apply Triple.of_ok ok; vcgen; simp_all
            exact ⟨⟨path⟩, hok.symm⟩
          · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen
    obtain ⟨exe, rfl⟩ := found
    obtain ⟨h, w, run, ok⟩ := step opened
    have hok : (fun scope => h.publisher scope) = stores ∧ w = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen <;> simp_all
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨.sqlite h, rfl, exe, localJournal.database, run⟩
  | postgres target identity =>
    have step {α β : Type} {x : IO α} {f : α → IO β} {b' : β} {u0 v0 : Token}
        (hx : (x >>= f) u0 = .ok b' v0) : ∃ a w, x u0 = .ok a w ∧ f a w = .ok b' v0 := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨service, _, _, ok⟩ := step setup
    have ha : ⟨.remote "postgres" identity, fun expected => do
        let opened ← Postgres.resume service expected
        pure fun scope => opened.publisher scope⟩ = access := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok ok; vcgen; simp_all
    cases ha
    obtain ⟨h, w, run, ok⟩ := step opened
    have hok : (fun scope => h.publisher scope) = stores ∧ w = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen <;> simp_all
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨.postgres h, rfl, service, run⟩

/-- Raw SQL evidence for the actual Pending call. -/
public def Pending (client : Client) (scope : String) (raw : Raw) (state : History)
    (s t : Token) : Prop :=
  match client with
  | .sqlite h => SQLite.Pending h scope raw state s t
  | .postgres h => Postgres.Pending h scope raw state s t

private theorem Pending.answer {client : Client} {scope : String} {raw : Raw} {state : History}
    {s t : Token}
    (call : Pending client scope raw state s t) :
    ∃ rows, (client.store scope).pending s = .ok rows t ∧
      (∀ r, r ∈ rows ↔ r ∈ state.journal.pending) ∧ (rows.map Occurrence.id).Nodup := by
  cases client with
  | sqlite => exact SQLite.Pending.inventory call
  | postgres => exact Postgres.Pending.inventory call

/-- Raw SQL evidence for the actual Lookup call. -/
public def Lookup (client : Client) (scope : String) (raw : Raw) (state : History)
    (key : Event × Subscriber) (s t : Token) : Prop :=
  match client with
  | .sqlite h => SQLite.Lookup h scope raw state key s t
  | .postgres h => Postgres.Lookup h scope raw state key s t

private theorem Lookup.answer {client : Client} {scope : String} {raw : Raw} {state : History}
    {key : Event × Subscriber} {s t : Token}
    (call : Lookup client scope raw state key s t) :
    (client.store scope).lookup key s = .ok (state key) t := by
  cases client with
  | sqlite => exact SQLite.Lookup.result call
  | postgres => exact Postgres.Lookup.result call

/-- Raw SQL evidence for the actual Record call. -/
public def Record (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : Token) : Prop :=
  match client with
  | .sqlite h => SQLite.Record h scope raw after state r s t
  | .postgres h => Postgres.Record h scope raw after state r s t

private theorem Record.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : Token}
    (call : Record client scope raw after state r s t) :
    (client.store scope).record r s = .ok (state.record r).1 t := by
  cases client with
  | sqlite => exact SQLite.Record.result call
  | postgres => exact Postgres.Record.result call

private theorem Record.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : Token}
    (call : Record client scope raw after state r s t) :
    after = (raw.record (encodeRow r)).2 := by
  cases client with
  | sqlite => exact SQLite.Record.effect call
  | postgres => exact Postgres.Record.effect call

/-- Raw SQL evidence for the actual Acknowledge call. -/
public def Acknowledge (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (s t : Token) : Prop :=
  match client with
  | .sqlite h => SQLite.Acknowledge h scope raw after state r r s t
  | .postgres h => Postgres.Acknowledge h scope raw after state r r s t

private theorem Acknowledge.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : Token}
    (call : Acknowledge client scope raw after state r s t) :
    (client.store scope).acknowledge r r s = .ok (state.acknowledge r r).1 t := by
  cases client with
  | sqlite => exact SQLite.Acknowledge.result call
  | postgres => exact Postgres.Acknowledge.result call

private theorem Acknowledge.effect {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {s t : Token}
    (call : Acknowledge client scope raw after state r s t) :
    after = (raw.acknowledge (encodeRow r) (encode r)).2 := by
  cases client with
  | sqlite => exact SQLite.Acknowledge.effect call
  | postgres => exact Postgres.Acknowledge.effect call

/-- Changes allowed in the recipient's projection, including arbitrary
downstream receipts. Only the outbox has a verification restriction. -/
public inductive Incoming : Raw → Raw → Prop where
  /-- Attempt to store the occurrence in the inbox. -/
  | deposit (q : Raw) (r : Row) : Incoming q (q.record (encodeRow r)).2
  /-- Submit downstream evidence for an inbox entry. -/
  | process (q : Raw) (r evidence : Row) :
      Incoming q (q.acknowledge (encodeRow r) (encode evidence)).2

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

/-- The raw mutations of authorized writers. A hidden commit counts even
on a lost reply. A sender submission requires the verifying read and the
inbox's intervening mutations, which may include downstream processing. -/
public inductive Commit : Tables → Tables → Prop where
  /-- Publish or retry one encoded obligation. -/
  | publish (db : Tables) (r : Row) :
      Commit db {db with outbox := (db.outbox.record (encodeRow r)).2}
  /-- Apply one authorized recipient operation. -/
  | recipient (db : Tables) (q : Raw) (step : Incoming db.inbox q) :
      Commit db {db with inbox := q}
  /-- Submit a receipt after checking the continuing recipient history. -/
  | submit (db : Tables) (r e : Row) {client : Client} {s t : Token}
      {prior : Raw} {view : History} (rep : Represents prior view)
      (read : Lookup client inboxScope prior view r.id s t)
      (verified : (BuildDecisions.receiver r.id.1.history r.id.2
        (client.store inboxScope)).verify r e s = .ok true t)
      (since : Relation.ReflTransGen Incoming prior db.inbox) :
      Commit db {db with outbox := (db.outbox.acknowledge (encodeRow r) (encode e)).2}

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
  obtain ⟨⟨outbox, recipient⟩, ⟨out, inn⟩, path⟩ := project fmt model steps
  have left := out.unique last.model.sender fmt.destination fmt.payload fmt.receipt
  have right := inn.unique last.model.recipient fmt.destination fmt.payload fmt.receipt
  dsimp only at left right
  subst outbox recipient
  exact path


/-- A returned sweep with the clients actually reopened by this gateway.
Supply the raw SQL inventory observation at its start, before any attempts. -/
public structure Round (row : Row) (initial : Snapshot) where
  /-- Sender journal access for this pass. -/
  journal : JournalAccess
  /-- Recipient journal access for this pass. -/
  recipient : JournalAccess
  /-- IO state before either reopen. -/
  start : Token
  /-- IO state after the last attempt. -/
  finish : Token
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
public theorem configured {journal recipient : JournalAccess} {s t : Token}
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
        last.cut.sender.acknowledge row row = (.replayed, last.cut.sender))) := by
  refine ⟨run.visit.returned, ?_⟩
  obtain ⟨_, _, read, full, unique⟩ := run.visit.inventory
  rcases recover (row := row) owed (interval fmt first.model changes) with pending | ⟨ack, seen⟩
  · exact .inl ⟨pending, (run.pass.retry_iff row pending read full unique).2.2 rfl⟩
  · exact .inr ⟨⟨ack, fun hit => by
      cases (run.pass.retry_iff row ack read full unique).2.1.mp hit⟩,
      seen, by simp [State.acknowledge, ack]⟩

/-- Successful SQL responses on the branch reached at the actual walk
position. A peer receipt at recheck needs no further calls. Otherwise
a compatible recipient must be available through admission and verification,
and the sender must answer the submission. No write status is prescribed. -/
public def Opportunity (run : Round row first) (later : Snapshot) : Prop :=
  ∀ start, Position run.visit start →
    ∃ (seen : Snapshot) (a : Token),
      Relation.ReflTransGen Commit first.tables seen.tables ∧
      (seen.cut.sender row.id = some ⟨row.binding, some row⟩ →
        Relation.ReflTransGen Commit seen.tables later.tables) ∧
      Lookup run.publisher (outboxScope row.id.1.history row.id.2)
        seen.tables.outbox seen.cut.sender row.id start a ∧
      (seen.cut.sender row.id = some ⟨row.binding, none⟩ →
        ∃ (before checked writing : Snapshot) (inboxAfter senderAfter : Raw) (b c d : Token),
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
  have senderEq : sender run.visit = run.publisher.store (outboxScope row.id.1.history row.id.2) :=
    congrFun run.opened _
  have inboxEq : Recovery.inbox run.visit = run.subscriber.store inboxScope := congrFun run.connected _
  refine ⟨seen.cut, a, interval fmt first.model prior,
    fun ack => interval fmt seen.model (rest ack), by rw [senderEq]; exact lookup.answer, ?_⟩
  intro owed
  obtain ⟨before, checked, writing, inboxAfter, senderAfter, b, c, d, path, compatible, record, continued, read,
    concurrent, ack, after⟩ := pending owed
  rw [record.effect] at continued
  rw [ack.effect] at after
  refine ⟨before.cut, checked.cut, writing.cut, b, c, d, interval fmt seen.model path,
    compatible, by rw [inboxEq]; exact record.answer, interval fmt ?_ continued,
    by rw [inboxEq]; exact read.answer, interval fmt checked.model concurrent,
    by rw [senderEq]; exact ack.answer, interval fmt ?_ after⟩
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
    (opportunities : (∀ i ≥ start, row ∈ (cuts i).cut.sender.journal.pending) →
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
      {first.tables with inbox := (first.tables.inbox.record (encodeRow row)).2} last.tables) :
    last.cut.inbox.record row = (.replayed, last.cut.inbox) ∧
      ((row ∈ last.cut.sender.journal.pending ∧ run.pass.attempted row) ∨
        (run.visit.Settled ∧ last.cut.sender.acknowledge row row = (.replayed, last.cut.sender))) := by
  apply Recovery.replacement run.visit owed fresh _ rfl
  exact interval (db := {first.tables with inbox := (first.tables.inbox.record (encodeRow row)).2})
    fmt ⟨first.model.sender,
    (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps

/-- A committed submission with no successful reply. The error alone
does not establish a commit. -/
public def Lost (client : Client) (scope : String) (raw after : Raw) (state : History)
    (r : Row) (cause : IO.Error) (s t : Token) : Prop :=
  match client with
  | .sqlite h => SQLite.LostAcknowledge h scope raw after state r r cause s t
  | .postgres h => Postgres.LostAcknowledge h scope raw after state r r cause s t

private theorem Lost.answer {client : Client} {scope : String} {raw after : Raw} {state : History}
    {r : Row} {cause : IO.Error} {s t : Token}
    (call : Lost client scope raw after state r cause s t) :
    (client.store scope).acknowledge r r s = .error cause t ∧
      after = (raw.acknowledge (encodeRow r) (encode r)).2 := by
  cases client with
  | sqlite => exact ⟨SQLite.LostAcknowledge.result call, SQLite.LostAcknowledge.effect call⟩
  | postgres => exact ⟨Postgres.LostAcknowledge.result call, Postgres.LostAcknowledge.effect call⟩

/-- Lose the sender reply after a fresh admission and verification,
with no competing write during these calls. Any
combination of the two providers returns a row error. A replacement that
sees these commits and any further authorized writes must skip the row.
The recipient can already have processed it. -/
public theorem lost (fmt : Format) (run : Round row first) (next : Round row last)
    {s a b c d : Token} {inboxAfter senderAfter : Raw} {cause : IO.Error}
    (target : row.binding.destination = row.id.2)
    (pos : Position run.visit s)
    (owed : first.cut.sender row.id = some ⟨row.binding, none⟩)
    (fresh : first.cut.inbox row.id = none)
    (lookup : Lookup run.publisher (outboxScope row.id.1.history row.id.2)
      first.tables.outbox first.cut.sender row.id s a)
    (deposit : Record run.subscriber inboxScope first.tables.inbox inboxAfter
      first.cut.inbox row a b)
    (read : Lookup run.subscriber inboxScope inboxAfter (first.cut.inbox.record row).2 row.id b c)
    (failed : Lost run.publisher (outboxScope row.id.1.history row.id.2)
      first.tables.outbox senderAfter first.cut.sender row cause c d)
    (steps : Relation.ReflTransGen Commit ⟨senderAfter, inboxAfter⟩ last.tables) :
    (row.id, .error cause) ∈ run.results ∧ next.visit.Settled ∧
      last.cut.inbox.record row = (.replayed, last.cut.inbox) := by
  have senderEq : sender run.visit = run.publisher.store (outboxScope row.id.1.history row.id.2) :=
    congrFun run.opened _
  have inboxEq : Recovery.inbox run.visit = run.subscriber.store inboxScope := congrFun run.connected _
  obtain ⟨error, effect⟩ := failed.answer
  obtain ⟨member, _, _, _, admitted, _, ack, _⟩ :=
    Recovery.lost (first := first.cut) (cause := cause) (a := a) (b := b) (c := c) (d := d)
      run.visit target pos owed fresh (by rw [senderEq]; exact lookup.answer)
        (by rw [inboxEq]; exact deposit.answer) (by rw [inboxEq]; exact read.answer)
        (by rw [senderEq]; exact error)
  rw [effect, deposit.effect] at steps
  have path : Path ⟨(first.cut.sender.acknowledge row row).2, (first.cut.inbox.record row).2⟩
      last.cut := interval fmt
    ⟨(first.model.sender.acknowledge fmt.key fmt.destination fmt.payload fmt.receipt row row).2,
      (first.model.recipient.record fmt.key fmt.destination fmt.payload row).2⟩ steps
  have retained := Runtime.retained (Writer.updates (projections path).1) ack
  obtain ⟨_, kept⟩ := Inbox.present (row := row) admitted (projections path).2
  obtain ⟨_, _, scan, full, unique⟩ := next.visit.inventory
  exact ⟨member, ⟨retained, fun hit => by
    cases (next.pass.retry_iff row retained scan full unique).2.1.mp hit⟩,
    by simp [State.record, kept]⟩

end Hydra.Web.Jobsets.BuildNotifications.Subscription.Backend
