module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraCompletionApi.ReservedGrant
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerLaws.SupervisedExecution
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
Start on a backend-neutral named realization route parameterized by
`PreparedRowVisit` and `Projected.VerifiedClient`. Neither a scheduler
checkpoint nor a successful worker reply is required to reconstruct the handle. -/

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

open Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.WP Std.WP

variable {K : Type} {P : PreparedRowVisit K}

/-- Dispatch identity reconstructed entirely from the stored comparison. -/
@[expose] public def handle (P : PreparedRowVisit K) (row : P.Row) : Control.DispatchHandle :=
  ⟨(P.call row).key, ⟨(P.call row).operation, (P.call row).request.claimant,
    P.assignment row, (P.call row).request.descriptor⟩⟩

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

variable {row : P.Row} {before after : State}

/-- The completed comparison in the protected history. -/
public structure Issued (P : PreparedRowVisit K) (row : P.Row) (before after : State) : Prop where
  /-- No earlier comparison used this key and operation. -/
  fresh : before.records ((P.call row).key, (P.call row).operation) = none
  /-- The authoritative comparison installed this assignment. -/
  compared : before.grant (P.call row).key (P.call row).operation (P.call row).request =
    (.recorded (.granted (P.assignment row)), after)

section Reservation

local notation "Slot" => Key × Authorized.Assignment
local notation "Placement" => ReservedGrant.Placement Slot String Unit
local notation "Journal" => GrantRecovery.State UInt64 UInt64 Placement

/-- Project the joint ledger onto exactly the fields the named client reads. -/
@[expose] public def journal (s : Journal) : State :=
  ⟨s.authority, fun k => (s.records k).map fun r =>
    ⟨⟨r.request.claimant, r.request.expected, r.request.descriptor.claim⟩, r.receipt⟩, s.latest⟩

end Reservation

/-- The dispatch already exists at the commit point. Even a replay after
resolution or replacement cannot reinstall it. -/
public theorem Issued.recover (won : Issued P row before after) :
    after.pendingDispatch (P.call row).key = some (handle P row).dispatch ∧
    ∀ last, Path after last →
      last.records ((P.call row).key, (P.call row).operation) =
        some ⟨(P.call row).request, .granted (P.assignment row)⟩ ∧
      last.grant (P.call row).key (P.call row).operation (P.call row).request =
        (.recorded (.granted (P.assignment row)), last) := by
  have issued : Hydra.GrantProposal.Recorded.Issued
      (⟨P.call row, P.assignment row⟩ : Hydra.GrantProposal.Recorded UInt64 UInt64 String)
      before after := ⟨won.fresh, won.compared⟩
  obtain ⟨dispatch, keep⟩ := issued.recover
  exact ⟨dispatch, fun last path =>
    keep last (Relation.ReflTransGen.mono (fun _ _ => Hydra.GrantProposal.Recorded.Step.ofStateStep) after last path)⟩

/-- Backend-neutral cold first-pass scan contract for `Issued.first`. -/
public structure ColdScan (P : PreparedRowVisit K) where
  /-- Lower inclusive request bound. -/
  lo : UInt64
  /-- Upper inclusive request bound. -/
  hi : UInt64
  /-- Batch size. -/
  size : Nat
  /-- Ordered roster of held grant rows. -/
  roster : List P.Row
  /-- Rows observed at window `i`. -/
  windowRows : Nat → Array P.Row
  /-- Stability witness through window `n`. -/
  Stable : Nat → Prop
  /-- First-occurrence guarantee for an in-bounds roster index. -/
  first : ∀ {k : Nat} (hk : k < roster.length),
    Stable (k / size) →
    roster[k] ∈ windowRows (k / size) ∧ ∀ i < k / size, roster[k] ∉ windowRows i

/-- With no saved cursor, exact inventory and a retained slot locate
the *first* task page even after the original grant reply disappeared. -/
public theorem Issued.first (won : Issued P row before after) {last : State} (history : Path after last)
    (c : ColdScan P) (held : Set (Key × Authorized.Assignment))
    (live : ((P.call row).key, P.assignment row) ∈ held)
    (range : c.lo ≤ (P.call row).key.request ∧ (P.call row).key.request ≤ c.hi)
    (inventory : ∀ g, g ∈ c.roster ↔ c.lo ≤ (P.call g).key.request ∧ (P.call g).key.request ≤ c.hi ∧
      ((P.call g).key, P.assignment g) ∈ held ∧ last.records ((P.call g).key, (P.call g).operation) =
        some ⟨(P.call g).request, .granted (P.assignment g)⟩)
    (stable : ∀ n, n * c.size < c.roster.length → c.Stable n) :
    ∃ k < c.roster.length, row ∈ c.windowRows (k / c.size) ∧
      ∀ i < k / c.size, row ∉ c.windowRows i := by
  obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp ((inventory row).mpr ⟨range.1, range.2, live, (won.recover.2 _ history).1⟩)
  exact ⟨k, hk, eq ▸ c.first hk (stable (k / c.size) ((Nat.div_mul_le_self k c.size).trans_lt hk))⟩

variable {scan : P.Scan} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}

/-- Inputs and successful calls up to, but excluding, the Start transport. -/
public structure Ready (P : PreparedRowVisit K) (scan : P.Scan)
    (clients : Std.HashMap UInt64 ScopedTransport) (row : P.Row) (sample : State) extends
    Service.SessionCore P scan clients row where
  /-- Client entry for Start. -/
  startAt : World
  /-- Transport entry after the last successful check. -/
  sendAt : World
  /-- The receipt lookup reflects the sampled history. -/
  lookup : ledger.store.authority.lookupGrantReceipt (P.call row).key (P.call row).operation
    (P.call row).request readAt =
      .ok (sample.lookupGrantReceipt (P.call row).key (P.call row).operation (P.call row).request) heldAt
  /-- The exact dispatch wins while this grant remains charged. -/
  charged : ledger.store.winnerWhileHeld (P.call row).key (handle P row).dispatch heldAt =
    .ok (some (handle P row).dispatch) checkedAt
  /-- The original descriptor yields the expected launch policy. -/
  descriptor : LaunchDescriptor.NamedCapacity.interpret (P.call row).request.descriptor = .ok (payload, work)
  /-- The dispatch read agrees with the sample. -/
  current : ledger.store.authority.dispatch (P.call row).key dispatchAt =
    .ok (sample.pendingDispatch (P.call row).key) bindAt
  /-- Bind returns a bound handle. -/
  bound : Sent client (handle P row) .bind (.binding .bound) bindAt observeAt
  /-- Observe finds permission pending with no local result. -/
  pending : Sent client (handle P row) .observe (.observation (some ⟨.pending, none⟩)) observeAt startAt
  /-- The last local check before invoking the Start transport. -/
  authorized : P.verify scan id startAt = .ok () sendAt

variable {sample : State}

private theorem Ready.sent (v : Ready P scan clients row sample) :
    (v.client.send (handle P row) .start).toIO v.startAt = (v.tr.send v.id.scope (handle P row) .start).toIO v.sendAt := by
  rw [v.via.checked]; dsimp only [checkedClient]
  cases hOut : v.tr.send v.id.scope (handle P row) .start v.sendAt
  rw [Hydra.WP.BaseIO.toIO_eq_ok.mpr hOut]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all [v.authorized]

private theorem Ready.failed (v : Ready P scan clients row sample) {grant : Grant} (same : grant.handle = handle P row)
    {failure : Control.Failure} {t : World} (lost : (v.tr.send v.id.scope (handle P row) .start).toIO v.sendAt = .ok (.error failure) t) :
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

private theorem Ready.advanced (v : Ready P scan clients row sample)
    {grant : Grant} (same : grant.handle = handle P row)
    {result : Hydra.WorkerExecution.StartResult} {u t : World}
    (reply : (v.tr.send v.id.scope (handle P row) .start).toIO v.sendAt = .ok (.ok (.start result)) u)
    (active : Sent v.client (handle P row) .observe (.observation (some ⟨.active, none⟩)) u t) :
    v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok (.ok (.observed (some ⟨.active, none⟩) (some result) none)) t := by
  rw [advance_observed_iff, same]
  exact ⟨rfl, _, _, _, v.bound, ⟨_, _, rfl, rfl, v.pending, v.sent.trans reply⟩, active, rfl, rfl⟩

/-- The actual task on this row, with route selection left intact. -/
@[expose] public def Ready.task (v : Ready P scan clients row sample)
    (release : Control.DispatchHandle → IO Unit) :=
  poll v.ledger (P.verify scan v.id) clients[(P.call row).request.claimant]?
    release (P.call row) (P.assignment row)

private theorem Ready.task_result (v : Ready P scan clients row sample)
    {grant : Grant} (same : grant.handle = handle P row)
    (receipt : recover v.ledger.store.authority (P.call row) v.readAt = .ok (.granted grant) v.heldAt)
    (current : sample.pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (release : Control.DispatchHandle → IO Unit)
    {t : World} {result : Except Error Progress}
    (progress : v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok result t) :
    (∀ e, result = .error e → v.task release v.entryAt =
      .error (IO.userError "unconfirmed realization worker command") t) ∧
    (∀ r u, result = .ok (.observed (some ⟨.active, none⟩) (some r) none) →
      r ≠ .unavailable → v.ledger.store.authority.dispatch (P.call row).key t =
        .ok (some (handle P row).dispatch) u → v.task release v.entryAt = .ok () u) := by
  unfold Replay.matchesOutput at progress; unfold Ready.task poll advanceWith
  rw [v.picked]; erw [EIO.bind_of_ok _ v.verifiedAtEntry, EIO.bind_of_ok _ receipt]; simp only [same, handle, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ v.charged]; dsimp only; erw [EIO.bind_of_ok _ v.verified]; rw [v.descriptor, IO.ofExcept_ok_eq]
  erw [EIO.bind_of_ok _ (EIO.pure_eq _ v.dispatchAt), EIO.bind_of_ok _ v.current]; simp only [current, handle, ↓reduceIte]
  erw [EIO.bind_of_ok _ (EIO.pure_eq _ v.bindAt)]
  have prog := progress; rw [v.via.checked] at prog
  erw [EIO.bind_of_ok _ prog]
  exact ⟨fun _ eq => eq ▸ EIO.bind_throw_eq _ _ t, fun r u eq ok read => by
    subst eq; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all⟩

/-- Dispatch at the controller boundary. -/
public def Ready.Dispatched (v : Ready P scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  ∃ route ∈ P.realizationWorkers (P.scanConfig scan),
    route.claimant = (P.call row).request.claimant ∧ v.tr = connect route ∧
    ReservationScope.valid v.id.scope ∧
    v.via.pinnedRead v.startAt = .ok (v.id.history, some v.id.scope) v.sendAt ∧
    (v.client.send (handle P row) .start).toIO v.startAt =
      ((connect route).send v.id.scope (handle P row) .start).toIO v.sendAt ∧
    ∃ grant, recover v.ledger.store.authority (P.call row) v.readAt = .ok (.granted grant) v.heldAt ∧
      grant.handle = handle P row ∧ ∀ release,
      (∀ cause t, ((connect route).send v.id.scope (handle P row) .start).toIO v.sendAt =
          .ok (.error cause) t →
        v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t) ∧
      (∀ result u t w, ((connect route).send v.id.scope (handle P row) .start).toIO v.sendAt =
          .ok (.ok (.start result)) u → result ≠ .unavailable →
        Sent v.client (handle P row) .observe (.observation (some ⟨.active, none⟩)) u t →
        v.ledger.store.authority.dispatch (P.call row).key t = .ok (some (handle P row).dispatch) w →
        v.task release v.entryAt = .ok () w)

/-- Reconstruct from the grant receipt and the selected row. -/
public theorem Issued.dispatch (won : Issued P row before after)
    (path : Path after sample)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (current : sample.pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (v : Ready P scan clients row sample) : v.Dispatched connect := by
  have lookup := v.lookup
  rw [sample.lookupGrantReceipt_recorded _ _ _ _ (won.recover.2 _ path).1] at lookup
  let grant := WorkerDispatch.observed (handle P row)
  have same : grant.handle = handle P row := (WorkerDispatch.observed_eq _ _).mp rfl
  have receipt : WorkerDispatch.recover v.ledger.store.authority (P.call row) v.readAt = .ok (.granted grant) v.heldAt :=
    (recover_iff ..).mpr ⟨P.assignment row, lookup, same⟩
  have bound := v.bound; rw [← same] at bound
  obtain ⟨route, member, _, _, claim, via, _⟩ :=
    NamedRealizationConsumer.recovered_send opened v.picked receipt v.via bound
  obtain ⟨valid, read⟩ := v.via.route_ok v.authorized
  refine ⟨route, member, claim, via, valid, read, via ▸ v.sent, grant, receipt, same, fun release => ?_⟩
  rw [← via]
  exact ⟨fun _ _ lost => (v.task_result same receipt current release (v.failed same lost)).1 _ rfl,
    fun _ _ _ _ resp ok active check => (v.task_result same receipt current release (v.advanced same resp active)).2 _ _ rfl ok check⟩

private theorem Issued.hidden (won : Issued P row before after) (path : Path after sample)
    (current : sample.pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (outcome : Outcome) :
    let committed := sample.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome
    committed.1 = .committed ∧ ∀ last, Path committed.2 last →
      last.authority (P.call row).key = .terminal (P.assignment row) outcome ∧
      last.pendingDispatch (P.call row).key = none ∧
      last.grant (P.call row).key (P.call row).operation (P.call row).request =
        (.recorded (.granted (P.assignment row)), last) ∧
      last.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome =
        (.alreadyCommitted, last) := by
  have issued := sample.pending_dispatch_authority _ current
  have latest : sample.latest (P.call row).key = some (P.call row).operation := by
    unfold GrantRecovery.State.pendingDispatch GrantRecovery.StateOf.pendingDispatch GrantRecovery.StateOf.currentRecord at current
    cases known : sample.latest (P.call row).key with
    | none => simp [known, issued] at current
    | some op => simp only [known, issued] at current; cases entry : sample.records ((P.call row).key, op) with
      | none => simp [entry] at current | some r => simp only [entry] at current; split at current <;> simp_all [handle]
  have record := (won.recover.2 _ path).1
  let next := (sample.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome).2
  have effect : (sample.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome).1 = .committed ∧
      next.authority (P.call row).key = .terminal (P.assignment row) outcome ∧ next.latest (P.call row).key = some (P.call row).operation := by
    simp [next, GrantRecovery.StateOf.resolve, GrantRecovery.StateOf.currentRecord, latest, record, issued, handle, Authorized.StateOf.resolve]
  refine ⟨effect.1, fun last later => ?_⟩
  obtain ⟨terminal, same⟩ := ExecutionAuthority.Worker.Report.keep effect.2.1 later
  obtain ⟨kept, replay⟩ := won.recover.2 last ((path.tail (.resolve _ _ _ _ _)).trans later)
  exact ⟨terminal, by simp [GrantRecovery.StateOf.pendingDispatch, terminal], replay,
    by simp [GrantRecovery.StateOf.resolve, GrantRecovery.StateOf.currentRecord, terminal, same, effect.2.2, kept, Authorized.StateOf.resolve]⟩

/-- A return from the configured Start transport, including an error. -/
public def Ready.Attempt {sample : State} (v : Ready P scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  v.Dispatched connect ∧
  ∃ answer t, (v.tr.send v.id.scope (handle P row) .start).toIO v.sendAt = .ok answer t ∧
    (v.client.send (handle P row) .start).toIO v.startAt = .ok answer t ∧
    ∀ cause, answer = .error cause → ∀ release,
      v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t

private theorem Ready.attempt {sample : State} (v : Ready P scan clients row sample)
    (sent : v.Dispatched connect) : v.Attempt connect := by
  refine ⟨sent, ?_⟩
  obtain ⟨_, _, _, via, _, _, same, _, _, _, done⟩ := sent; rw [← via] at same done
  let result := v.tr.send v.id.scope (handle P row) .start v.sendAt
  exact ⟨result.val, result.state, Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl,
    same.trans (Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl), fun cause failed release =>
      (done release).1 cause result.state (by rw [← failed]; exact Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl)⟩

end Hydra.Controller.NamedRealizationConsumer.Dispatch

namespace Hydra.Controller.NamedRealizationConsumer.CompletionCut

open Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch
open Hydra.WP Std.WP

local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult
local notation "Native" => ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String

/-- The caller checks the route and loses a committed reply at the adapter boundary. -/
public def hideCommit (verify : BaseIO (Except IO.Error Unit)) (call : Call)
    (scope : String) (handle : DispatchHandle) (output : Evidence) (cause : IO.Error) :
    BaseIO (Except Failure Reply) := do
  if let .error why ← verify then return .error (.unobserved why)
  match ← (ScopedTransport.viaGrpc call).send scope handle (.complete output) with
  | .ok (.completion (.decided .committed)) => return .error (.unobserved cause)
  | other => return other

/-- Interpret the actual resolve invocation as the comparison at this cut. -/
public structure AtCut (worker : Native) (handle : DispatchHandle) (cut : Ledger) : Prop where
  /-- Full dispatch, with its operation and descriptor, at the comparison. -/
  pending : cut.pendingDispatch handle.key = some handle.dispatch
  /-- The resolver used by this worker. -/
  guard : ∃ authority, worker.UsesExecutionAt handle authority ∧
    ∀ a b, authority.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded a =
      .ok .committed b → (cut.resolve handle.key handle.dispatch.claimant handle.dispatch.assignment .succeeded).1 = .committed

end Hydra.Controller.NamedRealizationConsumer.CompletionCut

namespace Hydra.Controller.HeldService

open Cslib Filter Hydra.Completion
open NamedRealizationConsumer NamedRealizationConsumer.Service WorkerDispatch

variable {S L : Type} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}
variable {w : Watch S} {K : Type} [LinearOrder K]

local notation "LedgerState" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

variable {P : PreparedRowVisit K} {scan : P.Scan} {row : P.Row}
  {clients : Std.HashMap UInt64 ScopedTransport} {connect : Route → ScopedTransport}

/-- The realization sweep uses its own request bounds and cursor. -/
public def realizationHit (P : PreparedRowVisit K) (scan : P.Scan) (row : P.Row) (j : Nat) : Prop :=
  P.Read scan j ∧ row ∈ P.rows scan j

omit [LinearOrder K] in
/-- Attribute a productive visit to the selected ordinary worker and its guard. -/
public theorem realization
    (run : Maximal ts states labels)
    (fair : w.Fair (realizationHit P scan row) ts states labels)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (history : Nat → LedgerState)
    (initial : Path GrantRecovery.State.empty (history 0))
    (order : ∀ j, Path (history j) (history (j+1)))
    (auth : P.Authentic scan row)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ cut, P.Wins scan row start cut ∧
        Keeps w.eligible (realizationHit P scan row) start (P.delay scan row start cut))
    (executed : Nat → Visit P scan clients row → Prop)
    (serve : ∀ i, Reached ts states labels (i+1) →
      w.Visit (realizationHit P scan row) (states i) (states (i+1)) →
        ∃ v cut, executed i v ∧ v.AtCut (history (w.next (states i))) cut (history (w.next (states i)+1))) :
    ∃ i, Reached ts states labels (i+1) ∧
      w.Visit (realizationHit P scan row) (states i) (states (i+1)) ∧
      ∃ v cut, executed i v ∧ v.AtCut (history (w.next (states i))) cut (history (w.next (states i)+1)) ∧
        v.Confirmed cut connect ∧
        ∀ last, Path (history (w.next (states i)+1)) last →
          last.authority (P.call row).key = .terminal (P.assignment row) .succeeded ∧
          last.grant (P.call row).key (P.call row).operation (P.call row).request =
            (.recorded (.granted (P.assignment row)), last) := by
  obtain ⟨i, reached, visit⟩ := fair.visit run fun infinite pending => by
    obtain ⟨start, later, cut, wins, keep⟩ := window infinite pending
    obtain ⟨d, le, read, mem⟩ := P.exact_row wins auth
    exact ⟨start, later, _, keep, d, le, read, mem⟩
  have reachable (j : Nat) : Path GrantRecovery.State.empty (history j) := by
    induction j with | zero => exact initial | succ j ih => exact ih.trans (order j)
  obtain ⟨v, cut, scheduled, placed⟩ := serve i reached visit
  exact ⟨i, reached, visit, v, cut, scheduled, placed, v.confirmed placed opened (reachable _)⟩

end Hydra.Controller.HeldService

namespace Hydra.Controller.NamedRealizationConsumer.Dispatch

open Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.WP Std.WP

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

/-- From a fresh authoritative comparison `Issued P row before after`, the
grant receipt and pending dispatch survive across retries and replacements;
a prepared `Ready` task yields a concrete `Dispatched` and `Attempt` exchange
against the configured worker route (including error/lost replies), and any
terminal `resolve` commit becomes permanently irrevocable and idempotent. -/
public theorem Issued.eligibility_correspondence
    {K : Type} {P : PreparedRowVisit K} {scan : P.Scan} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}
    {row : P.Row} {before after sample : State}
    (won : Issued P row before after)
    (path : Path after sample)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (current : sample.pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (v : Ready P scan clients row sample)
    (outcome : Outcome) :
    (after.pendingDispatch (P.call row).key = some (handle P row).dispatch ∧
      sample.records ((P.call row).key, (P.call row).operation) =
        some ⟨(P.call row).request, .granted (P.assignment row)⟩ ∧
      sample.grant (P.call row).key (P.call row).operation (P.call row).request =
        (.recorded (.granted (P.assignment row)), sample)) ∧
    v.Dispatched connect ∧
    v.Attempt connect ∧
    (let committed := sample.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome
     committed.1 = .committed ∧ ∀ last, Path committed.2 last →
       last.authority (P.call row).key = .terminal (P.assignment row) outcome ∧
       last.pendingDispatch (P.call row).key = none ∧
       last.grant (P.call row).key (P.call row).operation (P.call row).request =
         (.recorded (.granted (P.assignment row)), last) ∧
       last.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome =
         (.alreadyCommitted, last)) := by
  have recovered := won.recover
  have disp := won.dispatch path opened current v
  exact ⟨⟨recovered.1, recovered.2 sample path⟩, disp, v.attempt disp, won.hidden path current outcome⟩

/-- Joint dispatch and eventual service refinement on a single ledger history. -/
public theorem joint_transaction_and_eventual_dispatch
    {S L : Type} {K : Type} [LinearOrder K]
    {P : PreparedRowVisit K}
    {ts : Cslib.LTS S L} {states : Cslib.ωSequence S} {labels : Cslib.ωSequence L}
    {w : HeldService.Watch S}
    {scan : P.Scan} {connect : Route → ScopedTransport}
    {clients : Std.HashMap UInt64 ScopedTransport}
    {row : P.Row} {before after sample : State}
    (won : Issued P row before after)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (current : sample.pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (v : Ready P scan clients row sample)
    (outcome : Outcome)
    (run : HeldService.Maximal ts states labels)
    (fair : w.Fair (HeldService.realizationHit P scan row) ts states labels)
    (history : Nat → State)
    (initial : Path GrantRecovery.State.empty (history 0))
    (history_after : history 0 = after)
    (sample_at : ∃ k, sample = history k)
    (order : ∀ j, Path (history j) (history (j + 1)))
    (auth : P.Authentic scan row)
    (window : ts.OmegaExecution states labels → (∀ i, w.pending (states i)) →
      ∃ start ≥ w.next (states 0), ∃ cut, P.Wins scan row start cut ∧
        HeldService.Keeps w.eligible (HeldService.realizationHit P scan row) start
          (P.delay scan row start cut))
    (executed : Nat → Service.Visit P scan clients row → Prop)
    (serve : ∀ i, HeldService.Reached ts states labels (i + 1) →
      w.Visit (HeldService.realizationHit P scan row) (states i) (states (i + 1)) →
        ∃ visit cut, executed i visit ∧
          visit.AtCut (history (w.next (states i))) cut (history (w.next (states i) + 1))) :
    (after.pendingDispatch (P.call row).key = some (handle P row).dispatch ∧
      sample.records ((P.call row).key, (P.call row).operation) =
        some ⟨(P.call row).request, .granted (P.assignment row)⟩ ∧
      sample.grant (P.call row).key (P.call row).operation (P.call row).request =
        (.recorded (.granted (P.assignment row)), sample)) ∧
    v.Dispatched connect ∧
    v.Attempt connect ∧
    (let committed := sample.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome
     committed.1 = .committed ∧ ∀ last, Path committed.2 last →
       last.authority (P.call row).key = .terminal (P.assignment row) outcome ∧
       last.pendingDispatch (P.call row).key = none ∧
       last.grant (P.call row).key (P.call row).operation (P.call row).request =
         (.recorded (.granted (P.assignment row)), last) ∧
       last.resolve (P.call row).key (P.call row).request.claimant (P.assignment row) outcome =
         (.alreadyCommitted, last)) ∧
    ∃ i, HeldService.Reached ts states labels (i + 1) ∧
      w.Visit (HeldService.realizationHit P scan row) (states i) (states (i + 1)) ∧
      ∃ visit cut, executed i visit ∧
        visit.AtCut (history (w.next (states i))) cut (history (w.next (states i) + 1)) ∧
        visit.Confirmed cut connect ∧
        ∀ last, Path (history (w.next (states i) + 1)) last →
          last.authority (P.call row).key = .terminal (P.assignment row) .succeeded ∧
          last.grant (P.call row).key (P.call row).operation (P.call row).request =
            (.recorded (.granted (P.assignment row)), last) := by
  have path : Path after sample := by
    obtain ⟨k, rfl⟩ := sample_at
    rw [← history_after]
    have step : ∀ m, Path (history 0) (history m) := fun m => by
      induction m with
      | zero => exact .refl
      | succ m ih => exact ih.trans (order m)
    exact step k
  refine ⟨⟨won.recover.1, won.recover.2 sample path⟩, won.dispatch path opened current v,
    v.attempt (won.dispatch path opened current v), won.hidden path current outcome, ?_⟩
  exact HeldService.realization run fair opened history initial order auth window executed serve

end Hydra.Controller.NamedRealizationConsumer.Dispatch

/-!
# Controller-worker trace refinement

Compose controller dispatch/retirement traces, paired gRPC listener
invocations, managed quiescence confirmation, and supervised drain receipts
for a single dispatch handle and execution occurrence.
-/

namespace Hydra.Controller.NamedRealizationConsumer.TraceRefinement

open Hydra.Agent
open Hydra.Agent.Control (CompletionReply DispatchHandle Evidence Snapshot)
open Hydra.Agent.ExecutionAuthority (Settlement Worker)
open Hydra.Agent.ExecutionAuthority.Worker (QuietRead confirm_pending_quiescent)
open Hydra.Agent.SupervisedExecution (Binding Executor Fence Join check)
open Hydra.Controller.WorkerDispatch
open Hydra.Controller.WorkerDispatch.Client.NamedControl (Listener Paired Permitted)
open Hydra.WorkerExecution (StartResult)
open Hydra.WP (World)

local notation "Call" => String → String → ByteArray → IO _root_.Grpc.CallResult

/-- An observed controller `advance` that reaches `Start` paired against an
installed gRPC listener attributes the `Bind`, initial `Observe`, and `Start`
exchanges to the exact dispatch handle and serving worker; on `.started` with
a journaled worker it also records acquisition and handoff boundaries. -/
public theorem start_paired_trace
    {client : Client} {grant : Grant} {accept : Evidence → IO Bool}
    {snapshot : Snapshot} {result : StartResult} {completion : Option CompletionReply}
    {s t : World}
    {l : Listener} {server : _root_.Grpc.Server} {call : Call}
    {scope : String} {a b u0 t0 : World}
    (adv : client.advance grant accept s =
      .ok (.ok (.observed (some snapshot) (some result) completion)) t)
    (pair : Paired server call ⟨grant.handle, .start⟩ scope a b u0 t0)
    (installed : l.Installed server) (active : scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send scope grant.handle .start a =
      .mk (.ok (.start result)) b) :
    snapshot.replyFitsPhase = true ∧
    (∃ b0 u v,
      Sent client grant.handle .bind (.binding .bound) s b0 ∧
      CheckedBeforeObservation client grant.handle snapshot (some result) b0 u ∧
      Sent client grant.handle .observe (.observation (some snapshot)) u v ∧
      Proposal client grant.handle accept snapshot completion v t) ∧
    ∃ u1,
      Permitted l ⟨grant.handle, .start⟩ scope u0 u1 ∧
      l.worker.start grant.handle u1 = .ok result t0 ∧
      (result = .started → l.worker.Journaled →
        ∃ acquired submitted,
          l.worker.Acquired grant.handle acquired submitted ∧
          l.worker.Handoff grant.handle u1 acquired submitted t0) :=
  let obs := advance_observed_iff.mp adv
  let srv := pair.start installed active received
  ⟨obs.1, obs.2, srv⟩

/-- A positive controller `retire` yields the ordered `Bind`, `Revoke`,
`ConfirmQuiescence`, and `Settle` sequence; confirming quiescence from a
pending cache entry into the `Settle` exchange entry state `u0` forces a
managed `RetirementRoute` and `QuietRead`, and pairing the `Settle` exchange
attributes settlement to `l.worker.settle`. -/
public theorem retirement_paired_trace
    {client : Client} {grant : Grant} {result : Settlement} {s t : World}
    {l : Listener} {server : _root_.Grpc.Server} {call : Call}
    {scope : String} {a b u0 t0 v0 vRead : World}
    (retired : client.retire grant s = .ok (.ok (.settlement result)) t)
    (confirmOk : l.worker.confirmQuiescence grant.handle v0 = .ok (some .quiescent) u0)
    (pending : l.worker.PendingConfirmation grant.handle v0 vRead)
    (pair : Paired server call ⟨grant.handle, .settle⟩ scope a b u0 t0)
    (installed : l.Installed server) (active : scope.isEmpty = false)
    (received : (ScopedTransport.viaGrpc call).send scope grant.handle .settle a =
      .mk (.ok (.settlement result)) b) :
    (∃ u, GrpcHistory.BeforeSettlement client grant.handle s u ∧
      Sent client grant.handle .settle (.settlement result) u t) ∧
    (∃ launches journal boundary,
      l.worker.RetirementRoute launches journal boundary ∧
      QuietRead grant.handle launches journal boundary vRead) ∧
    ∃ u1, Permitted l ⟨grant.handle, .settle⟩ scope u0 u1 ∧
      l.worker.settle grant.handle u1 = .ok result t0 :=
  ⟨GrpcHistory.retire_sent retired,
   confirm_pending_quiescent confirmOk pending,
   pair.settle installed active received⟩

/-- Supervised quiescence confirmation traces either to a quiescent cache read
or to matching `Executor.Evidence` on the exact binding `⟨executor.managed.identity h, h⟩`
and fence; whenever that supervised fence and join receipt match, the fenced
physical history remains empty at every later settlement cut. -/
public theorem supervised_quiescence_covers_effect
    {Output Decision Physical : Type}
    {executor : Executor UInt64 UInt64 String Output}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Output}
    {h : DispatchHandle} {launches journal} {s t : World}
    (route : worker.RetirementRoute launches journal boundary)
    (identity : boundary.identity h = executor.managed.identity h)
    (supervised : boundary.quiesce = executor.managed.quiesce)
    (confirmed : worker.confirmQuiescence h s = .ok (some .quiescent) t)
    {closed : Fence UInt64 UInt64 String} {joined : Join UInt64 UInt64 String}
    {receipt : Recovery.Quiescence}
    (accepted : check ⟨executor.managed.identity h, h⟩ closed joined = some receipt)
    (history : Nat → Hydra.WorkerRecovery.Inventory Physical)
    {observedAt effect : Nat}
    (fenced : closed.binding = ⟨executor.managed.identity h, h⟩ →
      Hydra.WorkerRecovery.RoutedQuiescence.NoNewOutstanding history Set.univ observedAt)
    (drained : joined.binding = ⟨executor.managed.identity h, h⟩ → joined.fence = closed.reference →
      (history observedAt).outstanding = ∅)
    (later : observedAt ≤ effect) :
    (∃ v phase, worker.ConfirmationRead h s v phase ∧
      (phase = .quiescent ∨ executor.Evidence h launches journal v)) ∧
    (history effect).outstanding = ∅ :=
  ⟨executor.confirmed route identity supervised confirmed,
   Hydra.Agent.SupervisedExecution.checked_quiet_at_effect accepted history fenced drained later⟩

end Hydra.Controller.NamedRealizationConsumer.TraceRefinement
