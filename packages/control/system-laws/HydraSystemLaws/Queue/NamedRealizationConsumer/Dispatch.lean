module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
public import HydraCompletionApi.ReservedGrant
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraWorkerLaws.WorkerDispatch.Retirement
import all HydraSystemLaws.Queue.NamedRealizationConsumer.Service
import all HydraSystemLaws.Queue.DurableQueue.HeldService
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraQueueSQLiteLaws.NamedRealizationConsumer
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import all HydraQueueLaws.WorkerDispatch.Projected
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorker.WorkerDispatch
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorkerServer.Grpc
import all Init.Control.Except

/-! Follow a successful assignment from its comparison to the first
Start on a named SQLite route. Neither a scheduler checkpoint nor a
successful worker reply is required to reconstruct the handle. -/

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

open Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.Completion.ResourceReservedSQLite
open Hydra.WP Std.WP

/-- Dispatch identity reconstructed entirely from the stored comparison. -/
@[expose] public def handle (row : RecordedGrant) : Control.DispatchHandle :=
  ⟨row.call.key, ⟨row.call.operation, row.call.request.claimant,
    row.assignment, row.call.request.descriptor⟩⟩

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

variable {row : RecordedGrant} {before after : State}

/-- The completed comparison in the protected history. No response at the
grant caller is required. The adapter must commit the matching charge in
the same transaction and retain it until an authorized release. -/
public structure Issued (row : RecordedGrant) (before after : State) : Prop where
  /-- No earlier comparison used this key and operation. -/
  fresh : before.records (row.call.key, row.call.operation) = none
  /-- The authoritative comparison installed this assignment. -/
  compared : before.grant row.call.key row.call.operation row.call.request =
    (.recorded (.granted row.assignment), after)

section Reservation

local notation "Slot" => Key × Authorized.Assignment
local notation "Placement" => ReservedGrant.Placement Slot String Unit
local notation "Journal" => GrantRecovery.State UInt64 UInt64 Placement

/-- The policy claim carries the named binding. The adapter must interpret
its resource vector as the charge at the assigned slot. -/
@[expose] public def placement (row : RecordedGrant) : GrantRecovery.Request UInt64 Placement :=
  ⟨row.call.request.claimant, row.call.request.expected,
    ⟨row.call.request.descriptor, [(row.call.key, row.assignment)], ()⟩⟩

/-- Project the joint ledger onto exactly the fields the named client reads. -/
@[expose] public def journal (s : Journal) : State :=
  ⟨s.authority, fun k => (s.records k).map fun r =>
    ⟨⟨r.request.claimant, r.request.expected, r.request.descriptor.claim⟩, r.receipt⟩, s.latest⟩

end Reservation

/-- The dispatch already exists at the commit point. Even a replay after
resolution or replacement cannot reinstall it. -/
public theorem Issued.recover (won : Issued row before after) :
    after.pendingDispatch row.call.key = some (handle row).dispatch ∧
    ∀ last, Path after last →
      last.records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩ ∧
      last.grant row.call.key row.call.operation row.call.request =
        (.recorded (.granted row.assignment), last) := by
  have record := before.fresh_grant_record _ _ row.call.request won.fresh
  have result := congrArg Prod.fst (before.fresh_grant_refines _ _ row.call.request won.fresh)
  rw [won.compared] at record result
  cases granted : (before.authority.assign row.call.key row.call.request.expected).1 with
  | none => simp [granted] at result
  | some a =>
    simp [granted] at result; subst a
    have dispatch := before.fresh_grant_dispatch _ _ _ _ won.fresh granted; rw [won.compared] at dispatch
    exact ⟨dispatch, fun last path =>
      let kept := GrantRecovery.State.records_survive_steps path (by simpa [granted] using record)
      ⟨kept, last.replay _ _ _ _ kept⟩⟩

/-- With no saved cursor, exact inventory and a retained slot locate
the *first* task page even after the original grant reply disappeared.
The roster can include historical grants whose dispatch is no longer current. -/
public theorem Issued.first (won : Issued row before after) {last : State} (history : Path after last)
    (c : Cold) (held : Set (Key × Authorized.Assignment))
    (live : (row.call.key, row.assignment) ∈ held)
    (range : c.lo ≤ row.call.key.request ∧ row.call.key.request ≤ c.hi)
    (inventory : ∀ g, g ∈ c.roster ↔ c.lo ≤ g.call.key.request ∧ g.call.key.request ≤ c.hi ∧
      (g.call.key, g.assignment) ∈ held ∧ last.records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩)
    (stable : ∀ n, n * c.size < c.roster.length → c.Stable n) :
    ∃ k < c.roster.length, row ∈ (c.window (k / c.size)).rows ∧
      ∀ i < k / c.size, row ∉ (c.window i).rows := by
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp ((inventory row).mpr ⟨range.1, range.2, live, (won.recover.2 _ history).1⟩)
  exact ⟨k, hk, eq ▸ (stable (k / c.size) ((Nat.div_mul_le_self k c.size).trans_lt hk)).first k hk⟩

variable {K : Type} {scan : Scan K} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}

/-- Inputs and successful calls up to, but excluding, the Start transport.
Worker readiness here means a bound client and a pending snapshot.
All the local reads refer to one configured ledger and activation. -/
public structure Ready (scan : Scan K) (clients : Std.HashMap UInt64 ScopedTransport)
    (row : RecordedGrant) (sample : State) where
  /-- Reservation history and active worker scope. -/
  id : Identity
  /-- Store and launch journal at this identity. -/
  ledger : Ledger id
  /-- Transport selected by claimant. -/
  tr : ScopedTransport
  /-- Client which verifies the activation before each command. -/
  client : Client
  /-- Exact work expected by the evidence policy. -/
  work : LaunchDescriptor.Expected
  /-- Inner launch descriptor. -/
  payload : String
  /-- Task entry. -/
  entryAt : World
  /-- Input to the receipt lookup. -/
  readAt : World
  /-- Input to the charge check. -/
  heldAt : World
  /-- Local verification after the charge check. -/
  checkedAt : World
  /-- Input to current dispatch lookup. -/
  dispatchAt : World
  /-- Client entry for Bind. -/
  bindAt : World
  /-- Client entry for Observe. -/
  observeAt : World
  /-- Client entry for Start. -/
  startAt : World
  /-- Transport entry after the last successful check. -/
  sendAt : World
  /-- The held inventory and store share the reservation lineage. -/
  pin : ledger.store.authority.lineage = some scan.pin
  /-- Both handles and the client use the configured SQLite path. -/
  via : Projected.SQLiteClient ledger scan.exe scan.config.ledger tr client
  /-- The table selects this transport for the original claimant. -/
  picked : clients[row.call.request.claimant]? = some tr
  /-- The task verifies the activation before looking up the receipt. -/
  entry : verifySQLite id scan.exe scan.config.ledger entryAt = .ok () readAt
  /-- The receipt lookup reflects the sampled history. -/
  lookup : ledger.store.authority.lookupGrantReceipt row.call.key row.call.operation
    row.call.request readAt =
      .ok (sample.lookupGrantReceipt row.call.key row.call.operation row.call.request) heldAt
  /-- The exact dispatch wins while this grant remains charged. -/
  charged : ledger.store.winnerWhileHeld row.call.key (handle row).dispatch heldAt =
    .ok (some (handle row).dispatch) checkedAt
  /-- The route still passes verification after that read. -/
  verified : verifySQLite id scan.exe scan.config.ledger checkedAt = .ok () dispatchAt
  /-- The original descriptor yields the expected launch policy. -/
  descriptor : LaunchDescriptor.NamedCapacity.interpret row.call.request.descriptor = .ok (payload, work)
  /-- The dispatch read agrees with the sample. -/
  current : ledger.store.authority.dispatch row.call.key dispatchAt =
    .ok (sample.pendingDispatch row.call.key) bindAt
  /-- Bind returns a bound handle. -/
  bound : Sent client (handle row) .bind (.binding .bound) bindAt observeAt
  /-- Observe finds permission pending with no local result. -/
  pending : Sent client (handle row) .observe (.observation (some ⟨.pending, none⟩)) observeAt startAt
  /-- The last local check before invoking the Start transport. -/
  authorized : verifySQLite id scan.exe scan.config.ledger startAt = .ok () sendAt

variable {sample : State}

private theorem Ready.sent (v : Ready scan clients row sample) :
    (v.client.send (handle row) .start).toIO v.startAt = (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt := by
  have via := v.via; unfold Projected.SQLiteClient at via; rw [via.2.2]; dsimp only [checkedClient]
  cases hOut : v.tr.send v.id.scope (handle row) .start v.sendAt
  rw [Hydra.WP.BaseIO.toIO_eq_ok.mpr hOut]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all [v.authorized]

private theorem Ready.failed (v : Ready scan clients row sample) {grant : Grant} (same : grant.handle = handle row)
    {failure : Control.Failure} {t : World} (lost : (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt = .ok (.error failure) t) :
    v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt = .ok (.error (.command .start failure)) t := by
  have bound := v.bound; have pending := v.pending; have send := v.sent.trans lost
  rw [← same] at bound pending send
  unfold Client.advance
  rw [continue_ok (bind_of_sent bound)]; simp only [↓reduceIte]
  rw [continue_ok (observe_of_sent pending rfl)]; simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  have failed : (v.client.call grant .start).run v.startAt = .ok (.error (.command .start failure)) t := by
    have hSend := Hydra.WP.BaseIO.toIO_eq_ok.mp send; apply Triple.ok_of; unfold Client.call ExceptT.run ExceptT.mk
    set_option experimental.vcgen true in vcgen <;> simp_all
  change ((v.client.call grant .start).run >>= ExceptT.bindCont _) v.startAt = _; rw [EIO.bind_of_ok _ failed]; exact EIO.pure_eq _ t

private theorem Ready.advanced (v : Ready scan clients row sample)
    {grant : Grant} (same : grant.handle = handle row)
    {result : Hydra.WorkerExecution.StartResult} {u t : World}
    (reply : (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt = .ok (.ok (.start result)) u)
    (active : Sent v.client (handle row) .observe (.observation (some ⟨.active, none⟩)) u t) :
    v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok (.ok (.observed (some ⟨.active, none⟩) (some result) none)) t := by
  rw [advance_observed_iff, same]
  exact ⟨rfl, _, _, _, v.bound, ⟨_, _, rfl, rfl, v.pending, v.sent.trans reply⟩, active, rfl, rfl⟩

/-- The actual task on this row, with route selection left intact. -/
@[expose] public def Ready.task (v : Ready scan clients row sample)
    (release : Control.DispatchHandle → IO Unit) :=
  poll v.ledger scan.exe scan.config.ledger clients[row.call.request.claimant]?
    release row.call row.assignment

private theorem Ready.task_result (v : Ready scan clients row sample)
    {grant : Grant} (same : grant.handle = handle row)
    (receipt : recover v.ledger.store.authority row.call v.readAt = .ok (.granted grant) v.heldAt)
    (current : sample.pendingDispatch row.call.key = some (handle row).dispatch)
    (release : Control.DispatchHandle → IO Unit)
    {t : World} {result : Except Error Progress}
    (progress : v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok result t) :
    (∀ e, result = .error e → v.task release v.entryAt =
      .error (IO.userError "unconfirmed realization worker command") t) ∧
    (∀ r u, result = .ok (.observed (some ⟨.active, none⟩) (some r) none) →
      r ≠ .unavailable → v.ledger.store.authority.dispatch row.call.key t =
        .ok (some (handle row).dispatch) u → v.task release v.entryAt = .ok () u) := by
  have via := v.via; unfold Projected.SQLiteClient at via
  unfold Replay.matchesOutput at progress; unfold Ready.task poll advanceWith
  rw [v.picked]; erw [EIO.bind_of_ok _ v.entry, EIO.bind_of_ok _ receipt]; simp only [same, handle, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ v.charged]; dsimp only; erw [EIO.bind_of_ok _ v.verified]; rw [v.descriptor, IO.ofExcept_ok_eq]
  erw [EIO.bind_of_ok _ (EIO.pure_eq _ v.dispatchAt), EIO.bind_of_ok _ v.current]; simp only [current, handle, ↓reduceIte, ← via.2.2]
  erw [EIO.bind_of_ok _ (EIO.pure_eq v.client v.bindAt), EIO.bind_of_ok _ progress]
  exact ⟨fun _ eq => eq ▸ EIO.bind_throw_eq _ _ t, fun r u eq ok read => by
    subst eq; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all⟩

/-- Dispatch at the controller boundary. A failed Start reply fails this
task even if the worker consumed permission. A start or adoption followed
by an active snapshot without output returns normally while the same
dispatch remains current. -/
public def Ready.Dispatched (v : Ready scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  ∃ route ∈ scan.config.realizationWorkers,
    route.claimant = row.call.request.claimant ∧ v.tr = connect route ∧
    ReservationScope.valid v.id.scope ∧
    Projected.pinnedRead v.id scan.exe scan.config.ledger v.startAt =
      .ok (v.id.history, some v.id.scope) v.sendAt ∧
    (v.client.send (handle row) .start).toIO v.startAt =
      ((connect route).send v.id.scope (handle row) .start).toIO v.sendAt ∧
    ∃ grant, recover v.ledger.store.authority row.call v.readAt = .ok (.granted grant) v.heldAt ∧
      grant.handle = handle row ∧ ∀ release,
      (∀ cause t, ((connect route).send v.id.scope (handle row) .start).toIO v.sendAt =
          .ok (.error cause) t →
        v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t) ∧
      (∀ result u t w, ((connect route).send v.id.scope (handle row) .start).toIO v.sendAt =
          .ok (.ok (.start result)) u → result ≠ .unavailable →
        Sent v.client (handle row) .observe (.observation (some ⟨.active, none⟩)) u t →
        v.ledger.store.authority.dispatch row.call.key t = .ok (some (handle row).dispatch) w →
        v.task release v.entryAt = .ok () w)

/-- Reconstruct from the grant receipt and the selected row. No separate
outbox, retained controller handle, or prior worker response is used. -/
public theorem Issued.dispatch (won : Issued row before after)
    (path : Path after sample)
    (opened : scan.config.clients connect = .ok clients)
    (current : sample.pendingDispatch row.call.key = some (handle row).dispatch)
    (v : Ready scan clients row sample) : v.Dispatched connect := by
  have lookup := v.lookup; rw [sample.lookupGrantReceipt_recorded _ _ _ _ (won.recover.2 _ path).1] at lookup
  let grant := WorkerDispatch.observed (handle row); have same : grant.handle = handle row := (WorkerDispatch.observed_eq _ _).mp rfl
  have receipt : WorkerDispatch.recover v.ledger.store.authority row.call v.readAt = .ok (.granted grant) v.heldAt :=
    (recover_iff ..).mpr ⟨row.assignment, lookup, same⟩
  have bound := v.bound; rw [← same] at bound
  obtain ⟨route, member, _, _, claim, via, _⟩ := Projected.sqlite_recovered_send opened v.picked receipt v.via bound
  have verified := v.authorized; unfold verifySQLite at verified; obtain ⟨valid, read⟩ := Projected.route_ok verified
  refine ⟨route, member, claim, via, valid, read, via ▸ v.sent, grant, receipt, same, fun release => ?_⟩; rw [← via]
  exact ⟨fun _ _ lost => (v.task_result same receipt current release (v.failed same lost)).1 _ rfl,
    fun _ _ _ _ resp ok active check => (v.task_result same receipt current release (v.advanced same resp active)).2 _ _ rfl ok check⟩

/-- One interval of worker and ledger availability. It covers the actual
transport at the last verification, an active snapshot with no result yet,
and an unchanged authority read. Immediate local results have a separate
completion path. -/
public def Ready.Available (v : Ready scan clients row sample) : Prop :=
  ∃ result u t w, (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt =
      .ok (.ok (.start result)) u ∧ result ≠ .unavailable ∧
    Sent v.client (handle row) .observe (.observation (some ⟨.active, none⟩)) u t ∧
    v.ledger.store.authority.dispatch row.call.key t = .ok (some (handle row).dispatch) w

/-- The client sends Start on the original handle. The task returns at
the final dispatch read without proposing completion or asking to retire. -/
public def Ready.Accepted (v : Ready scan clients row sample) : Prop :=
  ∃ result u t w, Sent v.client (handle row) .start (.start result) v.startAt u ∧
    result ≠ .unavailable ∧
    Sent v.client (handle row) .observe (.observation (some ⟨.active, none⟩)) u t ∧
    v.ledger.store.authority.dispatch row.call.key t = .ok (some (handle row).dispatch) w ∧
    ∀ release, v.task release v.entryAt = .ok () w

/-- A guard application in the protected ledger is sufficient even if
its reply reaches neither worker nor controller. Later reads cannot
reactivate this handle and replay cannot add a second decision. -/
public theorem Issued.hidden (won : Issued row before after) (path : Path after sample)
    (current : sample.pendingDispatch row.call.key = some (handle row).dispatch)
    (outcome : Outcome) :
    let committed := sample.resolve row.call.key row.call.request.claimant row.assignment outcome
    committed.1 = .committed ∧ ∀ last, Path committed.2 last →
      last.authority row.call.key = .terminal row.assignment outcome ∧
      last.pendingDispatch row.call.key = none ∧
      last.grant row.call.key row.call.operation row.call.request =
        (.recorded (.granted row.assignment), last) ∧
      last.resolve row.call.key row.call.request.claimant row.assignment outcome =
        (.alreadyCommitted, last) := by
  have issued := sample.pending_dispatch_authority _ current
  have latest : sample.latest row.call.key = some row.call.operation := by
    unfold GrantRecovery.State.pendingDispatch GrantRecovery.State.currentRecord at current
    cases known : sample.latest row.call.key with
    | none => simp [known, issued] at current
    | some op => simp only [known, issued] at current; cases entry : sample.records (row.call.key, op) with
      | none => simp [entry] at current | some r => simp only [entry] at current; split at current <;> simp_all [handle]
  have record := (won.recover.2 _ path).1
  let next := (sample.resolve row.call.key row.call.request.claimant row.assignment outcome).2
  have effect : (sample.resolve row.call.key row.call.request.claimant row.assignment outcome).1 = .committed ∧
      next.authority row.call.key = .terminal row.assignment outcome ∧ next.latest row.call.key = some row.call.operation := by
    simp [next, GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, latest, record, issued, handle, Authorized.State.resolve]
  refine ⟨effect.1, fun last later => ?_⟩
  obtain ⟨terminal, same⟩ := ExecutionAuthority.Worker.Report.keep effect.2.1 later
  obtain ⟨kept, replay⟩ := won.recover.2 last ((path.tail (.resolve _ _ _ _ _)).trans later)
  exact ⟨terminal, by simp [GrantRecovery.State.pendingDispatch, terminal], replay,
    by simp [GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, terminal, same, effect.2.2, kept, Authorized.State.resolve]⟩

section Progress
open Cslib Filter HeldService ResourceReservedSQLite

variable {S L : Type} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}

/-- One winning realization revision with the exact row. Other consumers,
failed comparisons and controller restarts do not advance this clock. -/
public def Offered (scan : Scan K) (row : RecordedGrant) (clock : S → Nat)
    (states : ωSequence S) (i : Nat) : Prop :=
  clock (states (i+1)) = clock (states i) + 1 ∧ realizationHit scan row (clock (states i))

/-- A return from the configured Start transport, including an error.
The client sees that same response and state. Every transport failure
stops the poll there, even after a hidden effect. -/
public def Ready.Attempt {sample : State} (v : Ready scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  v.Dispatched connect ∧
  ∃ answer t, (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt = .ok answer t ∧
    (v.client.send (handle row) .start).toIO v.startAt = .ok answer t ∧
    ∀ cause, answer = .error cause → ∀ release,
      v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t

/-- A prepared task has a concrete Start result without assuming a
successful acknowledgement, an active snapshot or any completion. -/
public theorem Ready.attempt {sample : State} (v : Ready scan clients row sample)
    (sent : v.Dispatched connect) : v.Attempt connect := by
  refine ⟨sent, ?_⟩
  obtain ⟨_, _, _, via, _, _, same, _, _, _, done⟩ := sent; rw [← via] at same done
  let result := v.tr.send v.id.scope (handle row) .start v.sendAt
  exact ⟨result.val, result.state, Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl,
    same.trans (Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl), fun cause failed release =>
      (done release).1 cause result.state (by rw [← failed]; exact Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl)⟩

end Progress

end Hydra.Controller.NamedRealizationConsumer.Dispatch

namespace Hydra.Controller.NamedRealizationConsumer.CompletionCut

open Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.WorkerExecution (StartResult)
open Hydra.Controller.WorkerDispatch.Client (bind observe propose call)
open Hydra.Controller.WorkerDispatch (Succeeds bound read call_ok policy)
open Hydra.WP Std.WP

variable {client : Client} {grant : Grant} {accept : Evidence → IO Bool}
  {e : Evidence} {why : IO.Error} {s t : World}

private abbrev Interrupted (action : ExceptT Error IO α) (e : Evidence) (why : IO.Error)
    (s t : World) : Prop :=
  action.run s = .ok (.error (.command (.complete e) (.unobserved why))) t

/-- The actual advance reached the final policy check and sent Complete
for the accepted evidence. This caller cut supplies no worker effect. -/
public def Attempted (client : Client) (h : DispatchHandle) (accept : Evidence → IO Bool)
    (snapshot : Snapshot) (e : Evidence) (why : IO.Error) (s sendAt t : World) : Prop :=
  ∃ started b u v,
    snapshot.localReply = some (.ok e) ∧ snapshot.replyFitsPhase = true ∧
    Sent client h .bind (.binding .bound) s b ∧
    CheckedBeforeObservation client h snapshot started b u ∧
    Sent client h .observe (.observation (some snapshot)) u v ∧
    accept e v = .ok true sendAt ∧
    (client.send h (.complete e)).toIO sendAt = .ok (.error (.unobserved why)) t

open Client.NamedControl (Listener Paired Permitted)
open ExecutionAuthority (Worker CompletionResult)
open Hydra.Controller.WorkerDispatch.Client.NamedControl (nonobserve)
open Hydra.Agent.Grpc (interpret completionReply)

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- Recheck the echoed evidence against this worker's own named output. -/
public def classify (echo : Evidence) (output : Except IO.Error Store.Realization.Bundle) : IO (Option Outcome) :=
  pure (if output.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none)

/-- The caller checks the route and loses a committed reply at the adapter boundary. -/
public def hideCommit (verify : BaseIO (Except IO.Error Unit)) (call : Call)
    (scope : String) (handle : DispatchHandle) (output : Evidence) (cause : IO.Error) :
    BaseIO (Except Failure Reply) := do
  if let .error why ← verify then return .error (.unobserved why)
  match ← (ScopedTransport.viaGrpc call).send scope handle (.complete output) with
  | .ok (.completion (.decided .committed)) => return .error (.unobserved cause)
  | other => return other

/-- This caller send checked the route, forwarded the exact command, and
discarded the checked committed reply. Pairing still requires attribution
to the installed callback for this request. -/
public structure Dropped (client : Client) (listener : Listener) (handle : DispatchHandle)
    (scope : String) (output : Evidence) (cause : IO.Error) (before : World) : Prop where
  /-- The success of the preflight pins the next lower transport call. -/
  exchange : ∃ (verify : BaseIO (Except IO.Error Unit)) (server : _root_.Grpc.Server)
      (call : Call) (u v a b : World),
    client.send handle (.complete output) = hideCommit verify call scope handle output cause ∧
    verify before = ⟨.ok (), u⟩ ∧
    listener.Installed server ∧ Paired server call ⟨handle, .complete output⟩ scope u v a b ∧
    (ScopedTransport.viaGrpc call).send scope handle (.complete output) u =
      ⟨.ok (.completion (.decided .committed)), v⟩

/-- Interpret the actual resolve invocation as the comparison at this cut.
The same protected history supplies the current full dispatch. -/
public structure AtCut (worker : Native) (handle : DispatchHandle) (cut : Ledger) : Prop where
  /-- Full dispatch, with its operation and descriptor, at the comparison. -/
  pending : cut.pendingDispatch handle.key = some handle.dispatch
  /-- The resolver used by this worker. -/
  guard : ∃ authority, worker.UsesExecutionAt handle authority ∧
    ∀ a b, authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded a =
      .ok .committed b → (cut.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded).1 = .committed

open Hydra.RequestResolution
open Hydra.Agent.ExecutionAuthority.Worker.Report (retained winner)

end Hydra.Controller.NamedRealizationConsumer.CompletionCut

namespace Hydra.Controller.NamedRealizationConsumer.TerminalRetirement

open Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch
open Dispatch (Issued handle)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.NamedRealizationConsumer (advanceWith checkedClient)
open Hydra.Controller.WorkerDispatch (exists_grant)
open Hydra.WP Std.WP
local notation "LedgerState" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

/-- The next visit reads the original receipt and charge, then samples the
current dispatch and the launch journal. The two logical reads reflect
one protected history cut. -/
public structure Visit {id : Identity} (ledger : Ledger id) (row : RecordedGrant)
    (last : LedgerState) (entry retireAt : World) : Prop where
  /-- Entry checks, exact reads and a consumed launch journal record. -/
  observed : ∃ readAt heldAt checkedAt dispatchAt journalAt launch work recorded,
    ledger.verify entry = .ok () readAt ∧
    ledger.store.authority.lookupGrantReceipt row.call.key row.call.operation row.call.request readAt =
      .ok (last.lookupGrantReceipt row.call.key row.call.operation row.call.request) heldAt ∧
    ledger.store.winnerWhileHeld row.call.key (handle row).dispatch heldAt =
      .ok (some (handle row).dispatch) checkedAt ∧
    ledger.verify checkedAt = .ok () dispatchAt ∧
    LaunchDescriptor.NamedCapacity.interpret row.call.request.descriptor = .ok (launch, work) ∧
    ledger.store.authority.dispatch row.call.key dispatchAt =
      .ok (last.pendingDispatch row.call.key) journalAt ∧
    ledger.journal.read row.call.key (handle row).dispatch journalAt = .ok recorded retireAt ∧
    (recorded = .claimed ∨ recorded = .retiredClaimed)

/-- The outer consumer keeps an observed settlement or still-present
phase. Release is a separate worker and authority effect. -/
public def finish : Except Error Retirement → IO Unit
  | .ok (.settlement (.settled _)) | .ok (.unconfirmed (some _)) => pure ()
  | _ => throw (IO.userError "unconfirmed realization retirement")

variable {id : Identity} {ledger : Ledger id} {transport : ScopedTransport}
  {row : RecordedGrant} {before issued cut last : LedgerState}
  {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
  {entry retireAt : World}

open Hydra.Controller.WorkerDispatch (Succeeds call_ok bound pure_ok throw_not)
variable {client : Client} {grant : Grant} {s t : World}

end Hydra.Controller.NamedRealizationConsumer.TerminalRetirement

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

open Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.Completion.ResourceReservedSQLite
open Hydra.WP Std.WP

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

/-- From a fresh authoritative comparison `Issued row before after`, the
grant receipt and pending dispatch survive across retries and replacements;
a prepared `Ready` task yields a concrete `Dispatched` and `Attempt` exchange
against the configured worker route (including error/lost replies), and any
terminal `resolve` commit becomes permanently irrevocable and idempotent. -/
public theorem Issued.eligibility_correspondence
    {K : Type} {scan : Scan K} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}
    {row : RecordedGrant} {before after sample : State}
    (won : Issued row before after)
    (path : Path after sample)
    (opened : scan.config.clients connect = .ok clients)
    (current : sample.pendingDispatch row.call.key = some (handle row).dispatch)
    (v : Ready scan clients row sample)
    (outcome : Outcome) :
    (after.pendingDispatch row.call.key = some (handle row).dispatch ∧
      sample.records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩ ∧
      sample.grant row.call.key row.call.operation row.call.request =
        (.recorded (.granted row.assignment), sample)) ∧
    v.Dispatched connect ∧
    v.Attempt connect ∧
    (let committed := sample.resolve row.call.key row.call.request.claimant row.assignment outcome
     committed.1 = .committed ∧ ∀ last, Path committed.2 last →
       last.authority row.call.key = .terminal row.assignment outcome ∧
       last.pendingDispatch row.call.key = none ∧
       last.grant row.call.key row.call.operation row.call.request =
         (.recorded (.granted row.assignment), last) ∧
       last.resolve row.call.key row.call.request.claimant row.assignment outcome =
         (.alreadyCommitted, last)) := by
  have recovered := won.recover
  have disp := won.dispatch path opened current v
  exact ⟨⟨recovered.1, recovered.2 sample path⟩, disp, v.attempt disp, won.hidden path current outcome⟩

/-- Joint dispatch and eventual service refinement: combines an atomic
authoritative comparison (`Issued row before after`, whose pending dispatch and
grant receipt survive across retries before and after first send), the
authenticated receiver effect check (`Ready.Dispatched` and `Ready.Attempt`),
irrevocable hidden-commit handling (`Issued.hidden`), and eventual confirmed
service (`HeldService.realization`) under explicit authority availability,
worker readiness, and fair retry assumptions. -/
public theorem joint_transaction_and_eventual_dispatch
    {S L : Type} {K : Type} [LinearOrder K]
    {ts : Cslib.LTS S L} {states : Cslib.ωSequence S} {labels : Cslib.ωSequence L}
    {w : HeldService.Watch S}
    {scan : Scan K} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}
    {row : RecordedGrant} {before after sample : State}
    (won : Issued row before after)
    (path : Path after sample)
    (opened : scan.config.clients connect = .ok clients)
    (current : sample.pendingDispatch row.call.key = some (handle row).dispatch)
    (v : Ready scan clients row sample)
    (outcome : Outcome)
    (run : HeldService.Maximal ts states labels)
    (fair : w.Fair (HeldService.realizationHit scan row) ts states labels)
    (history : Nat → State)
    (initial : Path GrantRecovery.State.empty (history 0))
    (order : ∀ j, Path (history j) (history (j + 1)))
    (stored : (history 0).records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩)
    (faithful : ∀ i, ∀ g ∈ scan.rows i, (history i).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ cut, scan.Wins row start cut ∧
        HeldService.Keeps w.eligible (HeldService.realizationHit scan row) start
          (scan.delay row start cut))
    (executed : Nat → Service.Visit scan clients row → Prop)
    (serve : ∀ i, HeldService.Reached ts states labels (i + 1) →
      w.Visit (HeldService.realizationHit scan row) (states i) (states (i + 1)) →
        ∃ visit cut, executed i visit ∧
          visit.AtCut (history (w.next (states i))) cut (history (w.next (states i) + 1))) :
    (after.pendingDispatch row.call.key = some (handle row).dispatch ∧
      sample.records (row.call.key, row.call.operation) =
        some ⟨row.call.request, .granted row.assignment⟩ ∧
      sample.grant row.call.key row.call.operation row.call.request =
        (.recorded (.granted row.assignment), sample)) ∧
    v.Dispatched connect ∧
    v.Attempt connect ∧
    (let committed := sample.resolve row.call.key row.call.request.claimant row.assignment outcome
     committed.1 = .committed ∧ ∀ last, Path committed.2 last →
       last.authority row.call.key = .terminal row.assignment outcome ∧
       last.pendingDispatch row.call.key = none ∧
       last.grant row.call.key row.call.operation row.call.request =
         (.recorded (.granted row.assignment), last) ∧
       last.resolve row.call.key row.call.request.claimant row.assignment outcome =
         (.alreadyCommitted, last)) ∧
    ∃ i, HeldService.Reached ts states labels (i + 1) ∧
      w.Visit (HeldService.realizationHit scan row) (states i) (states (i + 1)) ∧
      ∃ visit cut, executed i visit ∧
        visit.AtCut (history (w.next (states i))) cut (history (w.next (states i) + 1)) ∧
        visit.Confirmed cut connect ∧
        ∀ last, Path (history (w.next (states i) + 1)) last →
          last.authority row.call.key = .terminal row.assignment .succeeded ∧
          last.grant row.call.key row.call.operation row.call.request =
            (.recorded (.granted row.assignment), last) := by
  refine ⟨⟨won.recover.1, won.recover.2 sample path⟩, won.dispatch path opened current v,
    v.attempt (won.dispatch path opened current v), won.hidden path current outcome, ?_⟩
  exact HeldService.realization run fair opened history initial order stored faithful
    window executed serve

end Hydra.Controller.NamedRealizationConsumer.Dispatch
