module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.Service
public import HydraSystemLaws.Queue.DurableQueue.HeldService
public import HydraCompletionApi.ReservedGrant
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.ExecutionAuthority.CompletionSession
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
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

local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

variable {row : P.Row} {before after : State}

/-- The exact proposal and the assignment observed on a held row. -/
@[expose] public def recorded (P : PreparedRowVisit K) (row : P.Row) : Hydra.GrantProposal.Recorded UInt64 UInt64 String :=
  ⟨P.call row, P.assignment row⟩

section Reservation

local notation "Slot" => Key × Authorized.Assignment
local notation "Placement" => ReservedGrant.Placement Slot String Unit
local notation "Journal" => GrantRecovery.State UInt64 UInt64 Placement

/-- Project the joint ledger onto exactly the fields the named client reads. -/
@[expose] public def journal (s : Journal) : State :=
  ⟨s.authority, fun k => (s.records k).map fun r =>
    ⟨⟨r.request.claimant, r.request.expected, r.request.descriptor.claim⟩, r.receipt⟩, s.latest⟩

end Reservation

/-- With no saved cursor, exact inventory and a retained slot locate
the *first* task page even after the original grant reply disappeared. -/
public theorem Issued.first (won : (recorded P row).Issued before after) {last : State} (history : Path after last)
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
    {clients : Std.ExtTreeMap UInt64 ScopedTransport compare}

/-- Inputs and successful calls up to, but excluding, the Start transport. -/
public structure Ready (P : PreparedRowVisit K) (scan : P.Scan)
    (clients : Std.ExtTreeMap UInt64 ScopedTransport compare) (row : P.Row) (sample : State) extends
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
  charged : ledger.store.winnerWhileHeld (P.handle row) heldAt =
    .ok (some (P.handle row).dispatch) checkedAt
  /-- The original descriptor yields the expected launch policy. -/
  descriptor : LaunchDescriptor.NamedCapacity.interpret (P.call row).request.descriptor = .ok (payload, work)
  /-- The dispatch read agrees with the sample. -/
  current : ledger.store.authority.dispatch (P.call row).key dispatchAt =
    .ok (sample.pendingDispatch (P.call row).key) bindAt
  /-- Bind returns a bound handle. -/
  bound : Sent client (P.handle row) .bind (.binding .bound) bindAt observeAt
  /-- Observe finds permission pending with no local result. -/
  pending : Sent client (P.handle row) .observe (.observation (some ⟨.pending, none⟩)) observeAt startAt
  /-- The last local check before invoking the Start transport. -/
  authorized : P.verify scan id startAt = .ok () sendAt

variable {sample : State}

private theorem Ready.sent (v : Ready P scan clients row sample) :
    (v.client.send (P.handle row) .start).toIO v.startAt = (v.tr.send v.id.scope (P.handle row) .start).toIO v.sendAt := by
  rw [v.via.checked]; dsimp only [checkedClient]
  cases hOut : v.tr.send v.id.scope (P.handle row) .start v.sendAt
  rw [Hydra.WP.BaseIO.toIO_eq_ok.mpr hOut]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> simp_all [v.authorized]

private theorem Ready.failed (v : Ready P scan clients row sample) {grant : Grant} (same : grant.handle = P.handle row)
    {failure : Control.Failure} {t : World} (lost : (v.tr.send v.id.scope (P.handle row) .start).toIO v.sendAt = .ok (.error failure) t) :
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
    {grant : Grant} (same : grant.handle = P.handle row)
    {result : Hydra.WorkerExecution.StartResult} {u t : World}
    (reply : (v.tr.send v.id.scope (P.handle row) .start).toIO v.sendAt = .ok (.ok (.start result)) u)
    (active : Sent v.client (P.handle row) .observe (.observation (some ⟨.active, none⟩)) u t) :
    v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
      .ok (.ok (.observed (some ⟨.active, none⟩) (some result) none)) t := by
  rw [advance_observed_iff, same]
  exact ⟨rfl, _, _, _, v.bound, ⟨_, _, rfl, rfl, v.pending, v.sent.trans reply⟩, active, rfl, rfl⟩

/-- The actual task on this row, with route selection left intact. -/
@[expose] public def Ready.task (v : Ready P scan clients row sample)
    (release : Control.DispatchHandle → IO Unit) :=
  poll v.ledger (P.verify scan v.id) clients[(P.call row).request.claimant]?
    release (P.call row) (P.assignment row)

/-- Dispatch at the controller boundary. -/
public def Ready.Dispatched (v : Ready P scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  ∃ route ∈ P.realizationWorkers (P.scanConfig scan),
    route.claimant = (P.call row).request.claimant ∧ v.tr = connect route ∧
    ReservationScope.valid v.id.scope ∧
    v.via.pinnedRead v.startAt = .ok (v.id.history, some v.id.scope) v.sendAt ∧
    (v.client.send (P.handle row) .start).toIO v.startAt =
      ((connect route).send v.id.scope (P.handle row) .start).toIO v.sendAt ∧
    ∃ grant, recover v.ledger.store.authority (P.call row) v.readAt = .ok (.granted grant) v.heldAt ∧
      grant.handle = P.handle row ∧ ∀ release,
      (∀ cause t, ((connect route).send v.id.scope (P.handle row) .start).toIO v.sendAt =
          .ok (.error cause) t →
        v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t) ∧
      (∀ result u t w, ((connect route).send v.id.scope (P.handle row) .start).toIO v.sendAt =
          .ok (.ok (.start result)) u → result ≠ .unavailable →
        Sent v.client (P.handle row) .observe (.observation (some ⟨.active, none⟩)) u t →
        v.ledger.store.authority.dispatch (P.call row).key t = .ok (some (P.handle row).dispatch) w →
        v.task release v.entryAt = .ok () w)

/-- Reconstruct from the grant receipt and the selected row. -/
public theorem Issued.dispatch (won : (recorded P row).Issued before after)
    (path : Path after sample)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (current : sample.pendingDispatch (P.call row).key = some (P.handle row).dispatch)
    (v : Ready P scan clients row sample) : v.Dispatched connect := by
  have lookup := v.lookup
  have stored := (won.recover.2 _ path).1
  dsimp only [recorded] at stored
  rw [sample.lookupGrantReceipt_recorded _ _ _ _ stored] at lookup
  let grant := WorkerDispatch.observed (P.handle row)
  have same : grant.handle = P.handle row := (WorkerDispatch.observed_eq _ _).mp rfl
  have receipt : WorkerDispatch.recover v.ledger.store.authority (P.call row) v.readAt = .ok (.granted grant) v.heldAt :=
    (recover_iff ..).mpr ⟨P.assignment row, lookup, same⟩
  have bound := v.bound; rw [← same] at bound
  obtain ⟨route, member, _, _, claim, via, _⟩ :=
    NamedRealizationConsumer.recovered_send (P.client_keys opened).2 (fun _ => P.client_at opened) v.picked receipt v.via bound
  obtain ⟨valid, read⟩ := v.via.route_ok v.authorized
  refine ⟨route, member, claim, via, valid, read, via ▸ v.sent, grant, receipt, same, fun release => ?_⟩
  unfold Ready.task
  rw [← via, v.picked]
  have dispatch := v.current
  rw [current] at dispatch
  have results {result t} (progress :
      v.client.advance grant (pure <| Replay.matchesOutput v.work ·) v.bindAt = .ok result t) :=
    poll_advanced (assignment := P.assignment row) v.via v.verifiedAtEntry receipt
      (by rw [same]; rfl)
      (by rw [same]; exact v.charged) v.verified (by rw [same]; exact v.descriptor)
      (by rw [same]; exact dispatch) progress release
  refine ⟨fun _ _ lost => (results (v.failed same lost)).1 _ rfl, ?_⟩
  intro r u t w resp ok active check
  rw [(results (v.advanced same resp active)).2 _ _ _ rfl, same]
  erw [EIO.bind_of_ok _ check]
  simp [ok, EIO.pure_eq]

/-- A return from the configured Start transport, including an error. -/
public def Ready.Attempt {sample : State} (v : Ready P scan clients row sample)
    (connect : Route → ScopedTransport) : Prop :=
  v.Dispatched connect ∧
  ∃ answer t, (v.tr.send v.id.scope (P.handle row) .start).toIO v.sendAt = .ok answer t ∧
    (v.client.send (P.handle row) .start).toIO v.startAt = .ok answer t ∧
    ∀ cause, answer = .error cause → ∀ release,
      v.task release v.entryAt = .error (IO.userError "unconfirmed realization worker command") t

private theorem Ready.attempt {sample : State} (v : Ready P scan clients row sample)
    (sent : v.Dispatched connect) : v.Attempt connect := by
  refine ⟨sent, ?_⟩
  obtain ⟨_, _, _, via, _, _, same, _, _, _, done⟩ := sent; rw [← via] at same done
  let result := v.tr.send v.id.scope (P.handle row) .start v.sendAt
  exact ⟨result.val, result.state, Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl,
    same.trans (Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl), fun cause failed release =>
      (done release).1 cause result.state (by rw [← failed]; exact Hydra.WP.BaseIO.toIO_eq_ok.mpr rfl)⟩

/-- The original receipt survives every extension. While the dispatch is still
current, a prepared task yields an attempt against the configured worker route,
including a lost reply. Resolving at that sample would commit irrevocably and
idempotently; this does not assert that the attempt actually resolved. -/
public theorem Issued.eligibility_correspondence
    {K : Type} {P : PreparedRowVisit K} {scan : P.Scan} {connect : Route → ScopedTransport}
    {clients : Std.ExtTreeMap UInt64 ScopedTransport compare}
    {row : P.Row} {before after sample : State}
    (won : (recorded P row).Issued before after)
    (path : Path after sample)
    (opened : P.openClients (P.scanConfig scan) connect = .ok clients)
    (current : sample.pendingDispatch (P.call row).key = some (P.handle row).dispatch)
    (v : Ready P scan clients row sample)
    (outcome : Outcome) :
    (after.pendingDispatch (P.call row).key = some (P.handle row).dispatch ∧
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
  have disp := Issued.dispatch won path opened current v
  refine ⟨⟨recovered.1, recovered.2 sample path⟩, disp, v.attempt disp, ?_⟩
  obtain ⟨commit, done, latest, _, record⟩ := GrantRecovery.State.resolve_pending current outcome
  refine ⟨commit, fun last later => ?_⟩
  obtain ⟨terminal, same, kept⟩ := GrantRecovery.State.terminal_grant later done latest record
  have replay := (recovered.2 last ((path.tail (.resolve _ _ _ _ _)).trans later)).2
  exact ⟨terminal, by simp [GrantRecovery.State.pendingDispatch, terminal], replay,
    by simp [GrantRecovery.State.resolve_terminal terminal same kept, PreparedRowVisit.handle, Hydra.GrantProposal.Call.handle]⟩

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

open Hydra.Semantics.Temporal (Watch Maximal Keeps Reached)

namespace Hydra.Controller.HeldService

open Cslib Filter Hydra.Completion
open NamedRealizationConsumer NamedRealizationConsumer.Service WorkerDispatch

variable {S L : Type} {ts : LTS S L} {states : ωSequence S} {labels : ωSequence L}
variable {w : Watch S} {K : Type} [LinearOrder K]

local notation "LedgerState" => GrantRecovery.State UInt64 UInt64 String Outcome
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

variable {P : PreparedRowVisit K} {scan : P.Scan} {row : P.Row}
  {clients : Std.ExtTreeMap UInt64 ScopedTransport compare} {connect : Route → ScopedTransport}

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
  have reachable (j : Nat) : Path GrantRecovery.State.empty (history j) :=
    initial.trans (path_to_sample order ⟨j, rfl⟩)
  obtain ⟨v, cut, scheduled, placed⟩ := serve i reached visit
  exact ⟨i, reached, visit, v, cut, scheduled, placed, v.confirmed placed opened (reachable _)⟩

end Hydra.Controller.HeldService
