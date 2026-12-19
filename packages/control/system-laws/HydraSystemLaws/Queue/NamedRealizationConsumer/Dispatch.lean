module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Poll
public import HydraQueueSQLiteLaws.NamedRealizationConsumer.Selected
public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
public import HydraCompletionApi.ReservedGrant
public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Cold
import all HydraWorkerLaws.WorkerDispatch.Grant
import HydraFoundationProof.WP
import all HydraCompletionApi.ReservedGrant
import all HydraCompletionApi.Reservation
import all HydraSystemLaws.Queue.NamedRealizationConsumer.Poll
import all HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import all HydraQueueLaws.WorkerDispatch.Projected
import all HydraQueueSQLite.NamedRealizationConsumer
import all HydraWorker.WorkerDispatch.Grant
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion
import all HydraWorkerLaws.ExecutionAuthority.Report
import all Init.Control.Except
public import HydraWorkerLaws.WorkerDispatch.Grant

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

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_eq {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq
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
  have replay := s.retry_after_comparison limit charge authorized eligible _ _ _ fresh accepted
  refine ⟨⟨by simp [journal, fresh], ?_⟩, ?_, ?_⟩
  · have comparison := congrArg Prod.fst (s.completion.fresh_grant_refines _ _ (placement row) fresh)
    dsimp only at comparison
    simp only [ReservedGrant.State.reserveGrant, fresh, accepted, ↓reduceIte, comparison,
      assigned, Option.elim_some]
    change (s.completion.authority.assign row.call.key row.call.request.expected).1 =
      some row.assignment at assigned
    simp [journal, GrantRecovery.State.grant, GrantRecovery.State.remember, fresh, placement, assigned]
    funext key
    by_cases same : key = (row.call.key, row.call.operation) <;> simp [same]
  · rw [installed]
    simp [placement]
  · rw [replay, ← granted]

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
    simp [granted] at result
    subst a
    have dispatch := before.fresh_grant_dispatch _ _ _ _ won.fresh granted
    rw [won.compared] at dispatch
    refine ⟨dispatch, fun last path => ?_⟩
    have kept := GrantRecovery.State.records_survive_steps path (by simpa [granted] using record :
      after.records (row.call.key, row.call.operation) = some ⟨row.call.request, .granted row.assignment⟩)
    exact ⟨kept, last.replay _ _ _ _ kept⟩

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
  have mem := (inventory row).mpr ⟨range.1, range.2, live, (won.recover.2 _ history).1⟩
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp mem
  have stable' := stable (k / c.size) ((Nat.div_mul_le_self k c.size).trans_lt hk)
  exact ⟨k, hk, eq ▸ stable'.first k hk⟩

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
  entryAt : Token
  /-- Input to the receipt lookup. -/
  readAt : Token
  /-- Input to the charge check. -/
  heldAt : Token
  /-- Local verification after the charge check. -/
  checkedAt : Token
  /-- Input to current dispatch lookup. -/
  dispatchAt : Token
  /-- Client entry for Bind. -/
  bindAt : Token
  /-- Client entry for Observe. -/
  observeAt : Token
  /-- Client entry for Start. -/
  startAt : Token
  /-- Transport entry after the last successful check. -/
  sendAt : Token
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
    (v.client.send (handle row) .start).toIO v.startAt =
      (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt := by
  have via := v.via
  unfold Projected.SQLiteClient at via
  rw [via.2.2]
  dsimp only [checkedClient]
  cases hOut : v.tr.send v.id.scope (handle row) .start v.sendAt with
  | mk res endAt =>
    rw [Hydra.WP.BaseIO.toIO_eq_ok.mpr hOut]
    apply Triple.ok_of
    set_option experimental.vcgen true in vcgen <;> simp_all [v.authorized]

private theorem Ready.failed (v : Ready scan clients row sample)
    {grant : Grant} (same : grant.handle = handle row) {failure : Control.Failure} {t : Token}
    (lost : (v.tr.send v.id.scope (handle row) .start).toIO v.sendAt = .ok (.error failure) t) :
    v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok (.error (.command .start failure)) t := by
  have bound := v.bound
  have pending := v.pending
  have send := v.sent.trans lost
  rw [← same] at bound pending send
  unfold Client.advance
  rw [continue_ok (bind_of_sent bound)]
  simp only [↓reduceIte]
  rw [continue_ok (observe_of_sent pending rfl)]
  simp only [Option.any_some, beq_self_eq_true, ↓reduceIte]
  have failed : (v.client.call grant .start).run v.startAt =
      .ok (.error (.command .start failure)) t := by
    unfold Client.call ExceptT.run
    have lifted : (liftM (v.client.send grant.handle .start) : IO _) v.startAt =
        .ok (.error failure) t := by
      have hSend := Hydra.WP.BaseIO.toIO_eq_ok.mp send
      apply Triple.ok_of
      set_option experimental.vcgen true in vcgen <;> simp_all
    dsimp only [ExceptT.mk]
    rw [EIO.bind_of_ok _ lifted]
    exact eio_pure_eq _ t
  have stop {α β : Type} {x : ExceptT Error IO α} {e : Error}
      (f : α → ExceptT Error IO β) (h : x.run v.startAt = .ok (.error e) t) :
      (x >>= f).run v.startAt = .ok (.error e) t := by
    change (x.run >>= ExceptT.bindCont f) v.startAt = _
    rw [EIO.bind_of_ok _ h]
    exact eio_pure_eq _ t
  exact stop _ failed

private theorem Ready.advanced (v : Ready scan clients row sample)
    {grant : Grant} (same : grant.handle = handle row)
    {result : Hydra.WorkerExecution.StartResult} {u t : Token}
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
    {t : Token} {result : Except Error Progress}
    (progress : v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok result t) :
    (∀ e, result = .error e → v.task release v.entryAt =
      .error (IO.userError "unconfirmed realization worker command") t) ∧
    (∀ r u, result = .ok (.observed (some ⟨.active, none⟩) (some r) none) →
      r ≠ .unavailable → v.ledger.store.authority.dispatch row.call.key t =
        .ok (some (handle row).dispatch) u → v.task release v.entryAt = .ok () u) := by
  have via := v.via
  unfold Projected.SQLiteClient at via
  unfold Replay.matchesOutput at progress
  unfold Ready.task poll advanceWith
  rw [v.picked]
  erw [EIO.bind_of_ok _ v.entry, EIO.bind_of_ok _ receipt]
  simp only [same, handle, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ v.charged]
  dsimp only
  erw [EIO.bind_of_ok _ v.verified]
  rw [v.descriptor]
  have parsed : IO.ofExcept (Except.ok (ε := String) (v.payload, v.work)) v.dispatchAt =
      EST.Out.ok (v.payload, v.work) v.dispatchAt := io_ofExcept_eq _ v.dispatchAt
  erw [EIO.bind_of_ok _ parsed, EIO.bind_of_ok _ v.current]
  simp only [current, handle, ↓reduceIte, ← via.2.2]
  have unit : (pure v.client : IO Client) v.bindAt = EST.Out.ok v.client v.bindAt :=
    eio_pure_eq _ v.bindAt
  erw [EIO.bind_of_ok _ unit, EIO.bind_of_ok _ progress]
  constructor
  · rintro e rfl
    dsimp only
    exact EIO.bind_of_error _ (eio_throw_eq _ t)
  · rintro r u rfl ok read
    dsimp only
    erw [EIO.bind_of_ok _ read]
    simp only [↓reduceIte, Option.isNone_some, Option.bind_some, Option.isSome_none, Bool.or_false]
    split
    · rename_i bad
      exact absurd (Option.some.inj (beq_iff_eq.mp bad)) ok
    · exact eio_pure_eq () u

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
  have lookup := v.lookup
  rw [sample.lookupGrantReceipt_recorded _ _ _ _ (won.recover.2 _ path).1] at lookup
  let grant := WorkerDispatch.observed (handle row)
  have same : grant.handle = handle row := (WorkerDispatch.observed_eq _ _).mp rfl
  have receipt : WorkerDispatch.recover v.ledger.store.authority row.call v.readAt = .ok (.granted grant) v.heldAt :=
    (recover_iff ..).mpr ⟨row.assignment, lookup, same⟩
  have bound := v.bound
  rw [← same] at bound
  obtain ⟨route, member, _, _, claim, via, _⟩ :=
    Projected.sqlite_recovered_send opened v.picked receipt v.via bound
  have verified := v.authorized
  unfold verifySQLite at verified
  obtain ⟨valid, read⟩ := Projected.route_ok verified
  refine ⟨route, member, claim, via, valid, read, via ▸ v.sent, grant, receipt, same, ?_⟩
  intro release
  rw [← via]
  constructor
  · intro cause t lost
    exact (v.task_result same receipt current release (v.failed same lost)).1 _ rfl
  · intro result u t w response ok active check
    exact (v.task_result same receipt current release (v.advanced same response active)).2 _ _ rfl ok check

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
  obtain ⟨_, _, _, via, _, _, _, _, _, _, done⟩ := checked
  obtain ⟨r, u, t, w, start, ok, active, read⟩ := available
  refine ⟨r, u, t, w, v.sent.trans start, ok, active, read, fun release => ?_⟩
  rw [via] at start
  exact (done release).2 _ _ _ _ start ok active read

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
  have history (i : Nat) : Path after (run i) := by
    induction i with
    | zero => rw [initial]
    | succ n ih => exact ih.trans (order n)
  have auth : scan.Authentic row := ⟨run, (won.recover.2 _ (history 0)).1, order, faithful⟩
  have progress : ∃ i v, visits i v ∧ v.Available := by
    by_contra absent
    have always (i : Nat) : (run i).pendingDispatch row.call.key = some (handle row).dispatch := by
      induction i with
      | zero => rw [initial]; exact won.recover.1
      | succ n ih => exact stable n ih (fun h => absent ⟨n, h⟩)
    obtain ⟨start, _, win, service⟩ := fair always
    obtain ⟨d, bound, read, mem⟩ := win.exact_row auth
    exact absent ⟨start+d, service d bound read mem⟩
  obtain ⟨i, v, visited, service⟩ := progress
  obtain ⟨read, mem, same, pending⟩ := attributed i v visited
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
    | some op =>
      simp only [known, issued] at current
      cases entry : sample.records (row.call.key, op) with
      | none => simp [entry] at current
      | some record =>
        simp only [entry, Option.map_some] at current
        split at current
        · exact congrArg some (congrArg GrantRecovery.Dispatch.operation (Option.some.inj current))
        · contradiction
  have record := (won.recover.2 _ path).1
  let next := (sample.resolve row.call.key row.call.request.claimant row.assignment outcome).2
  have effect : (sample.resolve row.call.key row.call.request.claimant row.assignment outcome).1 =
      .committed ∧ next.authority row.call.key = .terminal row.assignment outcome ∧
      next.latest row.call.key = some row.call.operation := by
    simp [next, GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, latest, record,
      issued, handle, Authorized.State.resolve]
  refine ⟨effect.1, ?_⟩
  intro last later
  obtain ⟨terminal, same⟩ := ExecutionAuthority.Worker.Report.keep effect.2.1 later
  obtain ⟨kept, replay⟩ := won.recover.2 last ((path.tail (.resolve _ _ _ _ _)).trans later)
  refine ⟨terminal, by simp [GrantRecovery.State.pendingDispatch, terminal], replay, ?_⟩
  simp [GrantRecovery.State.resolve, GrantRecovery.State.currentRecord, terminal, same,
    effect.2.2, kept, Authorized.State.resolve]

end Hydra.Controller.NamedRealizationConsumer.Dispatch
