module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
public import HydraCompletionApi.ReservedGrant
public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Cold
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.WorkerDispatch.Observation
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
import all HydraWorkerLaws.WorkerDispatch.Observation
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

/-- A fresh success projects to one dispatch comparison and adds just its
assignment to the inventory. Retrying changes neither the charge nor the grant. -/
public theorem reserved {C R : Type} [Fintype R]
    (limit : C → R → Nat) (charge : C → Slot → R → Nat)
    (authorized eligible : Reservation.State Slot C →
      Reservation.Proposal Slot (Key × UInt64 × String) → Prop)
    [DecidableRel authorized] [DecidableRel eligible]
    (s : ReservedGrant.State Slot C UInt64 UInt64 String Unit)
    (fresh : s.completion.records (row.call.key, row.call.operation) = none)
    (granted : (s.reserveGrant limit charge authorized eligible row.call.key row.call.operation
      (placement row)).1 = .grant (.recorded (.granted row.assignment))) :
    let next := (s.reserveGrant limit charge authorized eligible row.call.key row.call.operation
      (placement row)).2
    Issued row (journal s.completion) (journal next.completion) ∧
    next.reservation.held = insert (row.call.key, row.assignment) s.reservation.held ∧
    next.reserveGrant limit charge authorized eligible row.call.key row.call.operation (placement row) =
      (.grant (.recorded (.granted row.assignment)), next) := by
  obtain ⟨admitted, assigned⟩ := (s.fresh_grant_iff limit charge authorized eligible _ _ _ _ fresh).mp granted
  have accepted := (s.reservation.reserve_succeeds_iff limit charge authorized eligible _).mpr admitted
  have installed := (s.fresh_grant_installs limit charge authorized eligible _ _ _ _ fresh granted).1
  refine ⟨⟨by simp [journal, fresh], ?_⟩, by rw [installed]; simp [placement],
    (s.retry_after_comparison limit charge authorized eligible _ _ _ fresh accepted).trans (Prod.ext granted rfl)⟩
  have comparison := congrArg Prod.fst (s.completion.fresh_grant_refines _ _ (placement row) fresh)
  dsimp only at comparison
  simp only [ReservedGrant.State.reserveGrant, fresh, accepted, ↓reduceIte, comparison, assigned, Option.elim_some]
  change (s.completion.authority.assign row.call.key row.call.request.expected).1 = some row.assignment at assigned
  simp [journal, GrantRecovery.State.grant, GrantRecovery.State.remember, fresh, placement, assigned]
  funext key; by_cases same : key = (row.call.key, row.call.operation) <;> simp [Semantics.WithReceipts.updateKey, same]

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

public theorem Ready.accepted (v : Ready scan clients row sample)
    (checked : v.Dispatched connect) (available : v.Available) : v.Accepted := by
  obtain ⟨_, _, _, via, _, _, _, _, _, _, done⟩ := checked; obtain ⟨r, u, t, w, start, ok, active, read⟩ := available
  refine ⟨r, u, t, w, v.sent.trans start, ok, active, read, fun release => (done release).2 _ _ _ _ (via ▸ start) ok active read⟩

/-- Fair retry for an unstarted assignment. Count winning page reads.
If no visit had a pending snapshot and available service, preserve
the assignment and give it one complete window of available service.
Other tasks and earlier attempts can fail. -/
public theorem Issued.eventually [LinearOrder K] (won : Issued row before after)
    (opened : scan.config.clients connect = .ok clients) (run : Nat → State)
    (initial : run 0 = after) (order : ∀ i, Path (run i) (run (i+1)))
    (faithful : ∀ i, ∀ g ∈ scan.rows i, (run i).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (id : Identity) (visits : ∀ i, Ready scan clients row (run i) → Prop)
    (attributed : ∀ i v, visits i v → scan.Read i ∧ row ∈ scan.rows i ∧ v.id = id ∧
      (run i).pendingDispatch row.call.key = some (handle row).dispatch)
    (stable : ∀ i, (run i).pendingDispatch row.call.key = some (handle row).dispatch →
      (¬ ∃ v, visits i v ∧ v.Available) → (run (i+1)).pendingDispatch row.call.key = some (handle row).dispatch)
    (fair : (∀ i, (run i).pendingDispatch row.call.key = some (handle row).dispatch) →
      ∃ start possible, scan.Wins row start possible ∧
      ∀ d ≤ scan.delay row start possible, scan.Read (start+d) → row ∈ scan.rows (start+d) →
        ∃ v, visits (start+d) v ∧ v.Available) :
    ∃ i, scan.Read i ∧ row ∈ scan.rows i ∧
      ∃ v : Ready scan clients row (run i), visits i v ∧ v.id = id ∧ v.Dispatched connect ∧ v.Accepted := by
  have history (i : Nat) : Path after (run i) := by induction i with | zero => rw [initial] | succ n ih => exact ih.trans (order n)
  have progress : ∃ i v, visits i v ∧ v.Available := by
    by_contra absent
    have always (i : Nat) : (run i).pendingDispatch row.call.key = some (handle row).dispatch := by
      induction i with | zero => rw [initial]; exact won.recover.1 | succ n ih => exact stable n ih fun h => absent ⟨n, h⟩
    obtain ⟨start, _, win, service⟩ := fair always
    obtain ⟨d, bound, read, mem⟩ := win.exact_row ⟨run, (won.recover.2 _ (history 0)).1, order, faithful⟩
    exact absent ⟨start+d, service d bound read mem⟩
  obtain ⟨i, v, visited, service⟩ := progress; obtain ⟨read, mem, same, pending⟩ := attributed i v visited
  have checked := won.dispatch (history _) opened pending v
  exact ⟨i, read, mem, v, visited, same, checked, v.accepted checked service⟩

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

/-- Revisit the exact receipt arbitrarily late on the global execution,
even with arbitrarily many intervening stutters. The finite tuple set and
the saved cursor may differ between successful windows. -/
public theorem recurring [LinearOrder K] (auth : scan.Authentic row)
    (clock : S → Nat) (run : Maximal ts states labels)
    (enabled : ∀ i, Reached ts states labels i → ¬ ts.IsTerminal (states i))
    (step : ∀ i, Reached ts states labels (i+1) →
      clock (states (i+1)) = clock (states i) ∨ clock (states (i+1)) = clock (states i) + 1)
    (fair : ts.OmegaExecution states labels →
      ∃ᶠ i in atTop, clock (states (i+1)) = clock (states i) + 1)
    (windows : ts.OmegaExecution states labels →
      ∃ᶠ j in atTop, ∃ cut, scan.Wins row j cut) :
    ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i := by
  apply frequently_atTop.mpr; intro n
  let w : Watch S := ⟨clock, fun _ => True, fun j => clock (states 0) + n ≤ j⟩
  have active : w.Fair (realizationHit scan row) ts states labels :=
    ⟨trivial, fun i r _ => enabled i r, fun i r _ => step i r, fun _ _ _ _ => trivial, fun infinite _ => fair infinite⟩
  obtain ⟨i, reached, _, advance, late, found⟩ := active.visit run fun infinite _ => by
    obtain ⟨j, bound, _, win⟩ := frequently_atTop.mp (windows infinite) (clock (states 0) + n)
    obtain ⟨d, le, read, mem⟩ := win.exact_row auth
    exact ⟨j, Nat.le_trans (Nat.le_add_right _ _) bound, _, ⟨bound, fun _ _ prev _ => Nat.le.step prev⟩, d, le, read, mem⟩
  have speed (k : Nat) (hk : k ≤ i) : clock (states k) ≤ clock (states 0) + k := by
    induction k with | zero => exact le_rfl | succ k ih => have := step k (fun j lt => reached j (by omega)); have := ih (by omega); omega
  exact ⟨i, Nat.le_of_add_le_add_left (late.trans (speed i le_rfl)), reached, advance, found⟩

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

/-- A continuously pending grant has recurrent exact Start attempts.
Task fairness is conditional on recurrent offers. Eventual readiness
concerns only calls preceding Start. The receipt and dispatch reads
agree with the page's history sample. -/
public theorem Issued.repeated [LinearOrder K] {before after : State} (won : Issued row before after)
    (opened : scan.config.clients connect = .ok clients)
    (history : Nat → State) (initial : history 0 = after)
    (order : ∀ j, Path (history j) (history (j+1)))
    (preserved : ∀ j, (history j).pendingDispatch row.call.key = some (handle row).dispatch →
      (history (j+1)).pendingDispatch row.call.key = some (handle row).dispatch)
    (faithful : ∀ j, ∀ g ∈ scan.rows j, (history j).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (clock : S → Nat) (run : Maximal ts states labels)
    (enabled : ∀ i, Reached ts states labels i → ¬ ts.IsTerminal (states i))
    (step : ∀ i, Reached ts states labels (i+1) →
      clock (states (i+1)) = clock (states i) ∨ clock (states (i+1)) = clock (states i) + 1)
    (fair : ts.OmegaExecution states labels →
      ∃ᶠ i in atTop, clock (states (i+1)) = clock (states i) + 1)
    (windows : ts.OmegaExecution states labels →
      ∃ᶠ j in atTop, ∃ cut, scan.Wins row j cut)
    (scheduled : Nat → Prop)
    (tasks : (∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i) →
      ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i ∧ scheduled i)
    (id : Identity)
    (visits : ∀ i, Ready scan clients row (history (clock (states i))) → Prop)
    (ready : ∀ᶠ i in atTop, Reached ts states labels (i+1) → Offered scan row clock states i →
      scheduled i → ∃ v, visits i v ∧ v.id = id) :
    ∃ᶠ i in atTop, Reached ts states labels (i+1) ∧ Offered scan row clock states i ∧ scheduled i ∧
      ∃ v, visits i v ∧ v.id = id ∧ v.Attempt connect := by
  have pinned (j : Nat) : Path after (history j) ∧ (history j).pendingDispatch row.call.key = some (handle row).dispatch := by
    induction j with | zero => rw [initial]; exact ⟨.refl, won.recover.1⟩ | succ j ih => exact ⟨ih.1.trans (order j), preserved j ih.2⟩
  apply ((tasks (recurring ⟨history, (won.recover.2 _ (pinned 0).1).1, order, faithful⟩ clock run enabled step fair windows)).and_eventually ready).mono
  rintro i ⟨⟨reached, offered, started⟩, willing⟩; obtain ⟨v, seen, same⟩ := willing reached offered started
  obtain ⟨path, current⟩ := pinned (clock (states i))
  exact ⟨reached, offered, started, v, seen, same, v.attempt (won.dispatch path opened current v)⟩

/-- A scheduler which restarts every batch at the bottom can complete
arbitrarily many first pages and miss the same second row throughout.
Keeping the first anchor suffices on each of these ordered snapshots. -/
public theorem reset_starves (n : Nat) :
    let held := [1, 2, n+3]
    held.Pairwise (· < ·) ∧ 2 ∈ held ∧
    Hydra.Semantics.KeysetScan.page id 0 1 held = [1] ∧
    Hydra.Semantics.KeysetScan.page id 1 1 held = [2] := by
  simp [Hydra.Semantics.KeysetScan.page, Hydra.Semantics.KeysetScan.pending]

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

private theorem interrupted_bind {action : ExceptT Error IO α} {next : α → ExceptT Error IO β}
    (lost : Interrupted (action >>= next) e why s t) :
    Interrupted action e why s t ∨ ∃ value u, Succeeds action value s u ∧ Interrupted (next value) e why u t := by
  apply Triple.of_ExceptT_error lost
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> [exact .inr ⟨_, _, ‹_›, ‹_›⟩; exact .inl ‹_›]

private theorem interrupted_call {cmd : Command} (lost : Interrupted (call client grant cmd) e why s t) :
    cmd = .complete e ∧ (client.send grant.handle cmd).toIO s = .ok (.error (.unobserved why)) t := by
  apply Triple.of_ok lost; unfold call ExceptT.run ExceptT.mk
  set_option experimental.vcgen true in vcgen <;> (cases ‹Except Failure Reply› <;> simp_all [Hydra.WP.BaseIO.toIO_eq_ok])

private theorem binding_did_not_fail (lost : Interrupted (bind client grant) e why s t) : False := by
  rcases interrupted_bind lost with f | ⟨r, _, _, rest⟩
  · cases (interrupted_call f).1
  · cases r <;> cases (EIO.pure_ok rest).1

private theorem observation_did_not_fail (lost : Interrupted (observe client grant) e why s t) : False := by
  unfold observe at lost
  rcases interrupted_bind lost with f | ⟨r, _, _, rest⟩
  · cases (interrupted_call f).1
  · cases r with
    | observation _ => apply Triple.of_ExceptT_error rest; set_option experimental.vcgen true in vcgen; simp_all
    | _ => cases (EIO.pure_ok rest).1

private theorem interrupted_proposal {seen start} (lost : Interrupted (propose client grant accept seen start) e why s t) :
    ∃ (snapshot : Snapshot) (u : World), seen = some snapshot ∧ snapshot.localReply = some (.ok e) ∧
      accept e s = .ok true u ∧ (client.send grant.handle (.complete e)).toIO u = .ok (.error (.unobserved why)) t := by
  unfold propose at lost; split at lost
  · rename_i _ found
    rcases interrupted_bind lost with f | ⟨approved, u, checked, rest⟩
    · apply Triple.of_ExceptT_error f; set_option experimental.vcgen true in vcgen
    rcases approved with _ | (false | true) <;> try cases (EIO.pure_ok rest).1
    rcases interrupted_bind rest with f | ⟨r, _, _, rest⟩
    · obtain ⟨same, sent⟩ := interrupted_call f; cases same
      cases seen with | none => cases found | some snapshot => exact ⟨snapshot, u, rfl, found, policy checked, sent⟩
    · cases r <;> cases (EIO.pure_ok rest).1
  · cases (EIO.pure_ok lost).1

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

/-- A failure on Complete came after a bound handle and a positive local
observation, with the optional Start dictated by the initial snapshot. -/
public theorem advance_cut (lost : client.advance grant accept s =
    .ok (.error (.command (.complete e) (.unobserved why))) t) :
    ∃ snapshot sendAt, Attempted client grant.handle accept snapshot e why s sendAt t := by
  unfold Client.advance at lost
  rcases interrupted_bind lost with f | ⟨binding, b, started, rest⟩; · exact (binding_did_not_fail f).elim
  split at rest; case isFalse => cases (EIO.pure_ok rest).1
  subst binding
  rcases interrupted_bind rest with f | ⟨first, u, initial, rest⟩; · exact (observation_did_not_fail f).elim
  split at rest
  · rename_i pending; rcases interrupted_bind rest with f | ⟨reply, v, submitted, rest⟩; · cases (interrupted_call f).1
    cases reply with
    | start launch =>
      rcases interrupted_bind rest with f | ⟨_, w, fresh, done⟩; · exact (observation_did_not_fail f).elim
      obtain ⟨snapshot, sendAt, rfl, found, accepted, sent⟩ := interrupted_proposal done
      cases first with | none => contradiction | some prior =>
        simp at pending
        exact ⟨snapshot, sendAt, some launch, b, v, w, found, (read fresh).2, bound started,
          ⟨prior, u, pending, (read initial).2, (read initial).1, call_ok submitted⟩, (read fresh).1, accepted, sent⟩
    | _ => rcases interrupted_bind rest with f | ⟨_, _, f, _⟩ <;> cases (EIO.pure_ok f).1
  · rename_i notPending; obtain ⟨snapshot, sendAt, rfl, found, accepted, sent⟩ := interrupted_proposal rest
    simp at notPending
    exact ⟨snapshot, sendAt, none, b, b, u, found, (read initial).2, bound started, ⟨notPending, rfl⟩, (read initial).1, accepted, sent⟩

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

private theorem ordinary_proposal {worker : Native} {h : DispatchHandle} {result : Authorized.ResolveResult}
    (served : Grpc.ordinaryControl worker ⟨h, .complete e⟩ s = .ok (.completion (.decided result)) t) :
    worker.complete h (classify e) s = .ok (.proposed .succeeded (.ok result)) t ∧
    ∃ readAt bundle sample, worker.observe h s = .ok (some sample) readAt ∧
      sample.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some e := by
  have ⟨outcome, proposed⟩ : ∃ outcome, worker.complete h (classify e) s = .ok (.proposed outcome (.ok result)) t := by
    simp only [Grpc.ordinaryControl, interpret] at served; apply Triple.of_ok served; unfold completionReply
    set_option experimental.vcgen true in vcgen
    all_goals first | (simp_all; done) | (subst_vars; cases ‹Reply.completion _ = Reply.completion _›; exact ⟨_, ‹_›⟩)
  obtain ⟨seen, output, sampleAt, _, observed, _, exactOutput, classified, _⟩ := worker.complete_proposed proposed
  unfold classify at classified; obtain ⟨hCls, _⟩ := EIO.pure_ok classified; split at hCls
  · rename_i attributed; cases hCls; cases output with | error => cases attributed | ok bundle => exact ⟨proposed, sampleAt, bundle, seen, observed, exactOutput, attributed⟩
  · cases hCls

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

/-- The policy-approved ordinary Complete may commit before the caller's
response disappears. Attribute the emitted reply and the protected ledger
transition independently. Every later state that includes the effect
retains that decision. Repeating the agreeing guard changes no state. -/
public theorem approved_commit {listener : Listener} {scope : String} {cut last : Ledger}
    {request : Request BuildIngress.Identity BuildIngress.Build Nat}
    {attempt : Attempt UInt64 DispatchHandle Nat} {work : LaunchDescriptor.Expected}
    {approved : BuildIngress.Identity → BuildIngress.Build → DispatchHandle → Prop}
    (requestLink : Replay.Linked request attempt grant.handle work)
    (allowed : approved request.principal request.intent grant.handle)
    (lost : client.advance grant (pure <| Replay.matchesOutput work ·) s =
      .ok (.error (.command (.complete e) (.unobserved why))) t)
    (active : scope.isEmpty = false)
    (paired : ∀ snapshot sendAt,
      Attempted client grant.handle (pure <| Replay.matchesOutput work ·) snapshot e why s sendAt t →
        Dropped client listener grant.handle scope e why sendAt)
    (comparison : AtCut listener.worker grant.handle cut)
    (kept : Relation.ReflTransGen GrantRecovery.State.Step
      (cut.resolve grant.handle.key grant.handle.dispatch.claimant grant.handle.dispatch.assignment .succeeded).2 last) :
    (∃ snapshot sendAt,
      Attempted client grant.handle (pure <| Replay.matchesOutput work ·) snapshot e why s sendAt t ∧
      request.propose (Replay.reuse approved) attempt (Replay.report snapshot) = some (.succeeded e)) ∧
    (∃ a u b, Permitted listener ⟨grant.handle, .complete e⟩ scope a u ∧
      (∀ old : Protocol.AuthorityCall.Value Agent.Grpc.Request Reply,
        Protocol.AuthorityCall.Answered (fun cmd answer =>
          cmd = ⟨grant.handle, .complete e⟩ ∧ listener.control scope cmd u = .ok answer b)
          ⟨grant.handle, .complete e⟩ old [.completion (.decided .committed)] (.completion (.decided .committed))) ∧
      ∃ readAt bundle sample, listener.worker.observe grant.handle u = .ok (some sample) readAt ∧
        sample.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some e ∧
        listener.worker.complete grant.handle (classify e) u = .ok (.proposed .succeeded (.ok .committed)) b) ∧
    cut.pendingDispatch grant.handle.key = some grant.handle.dispatch ∧
    listener.worker.Report grant.handle .succeeded .committed cut ∧
    last.authority grant.handle.key = .terminal grant.handle.dispatch.assignment .succeeded ∧
    last.resolve grant.handle.key grant.handle.dispatch.claimant grant.handle.dispatch.assignment .succeeded =
      (.alreadyCommitted, last) := by
  obtain ⟨snapshot, sendAt, attempted⟩ := advance_cut lost
  have ⟨_, _, _, _, evidence, _, _, _, _, accept, _⟩ := attempted
  have policy := (requestLink.proposes (approved := approved) snapshot _).mpr ⟨e, evidence, allowed, (EIO.pure_ok accept).1, rfl⟩
  obtain ⟨⟨_, server, call, _, _, a, b, _, _, installed, linked, received⟩⟩ := paired snapshot sendAt attempted
  obtain ⟨u, permitted, served, answered⟩ := linked.control installed active received
  rw [nonobserve (q := ⟨grant.handle, .complete e⟩) (by intro no; cases no)] at served
  obtain ⟨finished, readAt, bundle, sample, sampled, observed, exactEvidence⟩ := ordinary_proposal served
  obtain ⟨authority, uses, reflect⟩ := comparison.guard
  have report : listener.worker.Report grant.handle .succeeded .committed cut := ⟨_, _, _, authority, finished, uses, fun _ => reflect _ _⟩
  obtain ⟨terminal, winnerMatches⟩ := retained report kept
  refine ⟨⟨snapshot, sendAt, attempted, policy⟩, ⟨a, u, b, permitted, answered, readAt, bundle, sample, sampled, observed, exactEvidence, finished⟩,
    comparison.pending, report, terminal, ?_⟩
  unfold winner at winnerMatches; simp [GrantRecovery.State.resolve, terminal, winnerMatches, Authorized.State.resolve]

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

/-- The continuation is the actual checked client at the same activation
as the next visit's store and launch journal. -/
public def continueAt {id : Identity} (ledger : Ledger id) (transport : ScopedTransport)
    (grant : Grant) : IO Unit := do
  finish (← (checkedClient id ledger.verify transport).retire grant)

variable {id : Identity} {ledger : Ledger id} {transport : ScopedTransport}
  {row : RecordedGrant} {before issued cut last : LedgerState}
  {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
  {entry retireAt : World}

/-- If the protected history includes the commit and still exposes a
charged claimed grant, the next visit recovers that grant and executes
retirement from this read. The path to the commit can include a lost
reply. No Start, Observe, or Complete occurs in this continuation. -/
public theorem after_commit (won : Issued row before issued) (earlier : Path issued cut)
    (comparison : CompletionCut.AtCut worker (handle row) cut)
    (kept : Path (cut.resolve row.call.key row.call.request.claimant row.assignment .succeeded).2 last)
    (visit : Visit ledger row last entry retireAt) :
    ∃ grant, grant.handle = handle row ∧
      last.authority row.call.key = .terminal row.assignment .succeeded ∧
      advance ledger transport row.call row.assignment entry = continueAt ledger transport grant retireAt := by
  obtain ⟨_, retained⟩ := won.hidden earlier comparison.pending .succeeded
  obtain ⟨terminal, inactive, _, _⟩ := retained last kept
  obtain ⟨_, _, _, _, _, _, _, _, verified, found, charged, rechecked, parsed, current, journal, classified⟩ := visit.observed
  have path := (earlier.tail (.resolve cut row.call.key row.call.request.claimant row.assignment .succeeded)).trans kept
  rw [last.lookupGrantReceipt_recorded _ _ _ _ (won.recover.2 last path).1] at found
  obtain ⟨grant, same⟩ := exists_grant (handle row)
  have recovered : recover ledger.store.authority row.call _ = .ok (.granted grant) _ := (recover_iff ..).mpr ⟨row.assignment, found, same⟩
  rw [inactive] at current; refine ⟨grant, same, terminal, ?_⟩
  unfold advance advanceWith continueAt
  erw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ recovered]; simp only [same, handle, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]; dsimp only; erw [EIO.bind_of_ok _ rechecked]; rw [parsed]
  erw [EIO.bind_of_ok _ (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩ : IO.ofExcept (Except.ok (ε := String) (_, _)) _ = .ok _ _), EIO.bind_of_ok _ current]
  simp only [reduceCtorEq, ↓reduceIte]; erw [EIO.bind_of_ok _ journal]
  rcases classified with rfl | rfl <;>
  · dsimp only; erw [EIO.bind_of_ok _ (EIO.pure_eq none _)]; dsimp only; erw [EIO.bind_of_ok _ (EIO.pure_eq _ _)]; rfl

open Hydra.Controller.WorkerDispatch (Succeeds call_ok bound pure_ok throw_not)
variable {client : Client} {grant : Grant} {s t : World}

/-- When the checked phase is still stopping, retirement stops at
ConfirmQuiescence. Its return boundary is that command's return boundary. -/
public theorem still_stopping
    (ok : client.retire grant s = .ok (.ok (.unconfirmed (some .stopping))) t) :
    ∃ b r revoked,
      Sent client grant.handle .bind (.binding .bound) s b ∧
      Sent client grant.handle .revoke (.phase (some revoked)) b r ∧
      Sent client grant.handle .confirmQuiescence (.phase (some .stopping)) r t := by
  unfold Client.retire at ok; obtain ⟨binding, b, initiated, afterBind⟩ := ExceptT.bind_ok ok
  split at afterBind; case isFalse => cases (pure_ok afterBind).1
  subst binding; obtain ⟨revoked, r, revoke, afterRevoke⟩ := ExceptT.bind_ok afterBind
  cases revoked <;> try exact (throw_not afterRevoke).elim
  rename_i phase; cases phase; case none => cases (pure_ok afterRevoke).1
  obtain ⟨confirmed, u, confirm, rest⟩ := ExceptT.bind_ok afterRevoke
  cases confirmed <;> try exact (throw_not rest).elim
  rename_i phase; cases phase with | none => cases (pure_ok rest).1 | some phase =>
    cases phase
    case stopping => obtain ⟨_, rfl⟩ := pure_ok rest; exact ⟨b, r, _, bound initiated, call_ok revoke, call_ok confirm⟩
    all_goals first | cases (pure_ok rest).1 |
      (obtain ⟨reply, _, _, run⟩ := ExceptT.bind_ok rest; (cases reply <;> try exact (throw_not run).elim); cases (pure_ok run).1)

end Hydra.Controller.NamedRealizationConsumer.TerminalRetirement
