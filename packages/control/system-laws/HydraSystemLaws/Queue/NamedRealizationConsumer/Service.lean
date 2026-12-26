module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.NamedRealizationConsumer.Route
public import HydraQueueLaws.WorkerDispatch.Projected
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraWorkerServer.Grpc
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerServerLaws.Grpc
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Basic
public import Cslib.Foundations.Data.OmegaSequence.InfOcc
public import HydraQueueLaws.DurableQueue.HeldDecision
public import HydraPlacementLaws.Admission.Dispatch
public import Std.Data.HashMap
import all HydraQueueLaws.WorkerDispatch.Projected
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import all HydraQueue.NamedRealizationConsumer.Route
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorker.ReservationScope.Core
import all HydraFoundation.Hex

/-! Backend-neutral named realization consumer session, poll, and service laws
parameterized by `Projected.VerifiedClient` and `PreparedRowVisit`. -/

namespace Hydra.Controller.WorkerDispatch.Projected

open Hydra.Controller.NamedRealizationConsumer (Identity Ledger checkedClient verifyObserved)
open Hydra.Agent
open Hydra.Agent.Control (DispatchHandle Reply)
open Hydra.Protocol.WorkerControl
open Hydra.WP

/-- Backend-neutral verified client projection over a pinned ledger and
activation verifier `verify`. Concrete adapters (SQLite, PostgreSQL, etc.)
instantiate this structure in their own `*-laws` packages. -/
public structure VerifiedClient {id : Identity} (ledger : Ledger id)
    (verify : Identity → IO Unit) (tr : ScopedTransport) (client : Client) where
  /-- Backend-specific pinned scope observation action. -/
  pinnedRead : IO (String × Option String)
  /-- Client wraps `tr` with `verify id` before each send. -/
  checked : client = ⟨fun handle command => do
    if let .error cause ← (verify id).toBaseIO then return .error (.unobserved cause)
    tr.send id.scope handle command⟩
  /-- Every successful `verify id` checks `ReservationScope.valid id.scope`
  and performs `pinnedRead`. -/
  route_ok : ∀ {s t}, verify id s = .ok () t →
    Hydra.Agent.ReservationScope.valid id.scope ∧
    pinnedRead s = .ok (id.history, some id.scope) t

/-- Every command sent through a `VerifiedClient` verifies the pinned scope
immediately before passing the scope token to the transport. -/
public theorem VerifiedClient.observed_scope {id : Identity} {ledger : Ledger id}
    {verify : Identity → IO Unit} {tr : ScopedTransport} {client : Client}
    (via : VerifiedClient ledger verify tr client)
    (h : DispatchHandle) (c : Command) (r : Reply) (s t : World)
    (call : Sent client h c r s t) :
    Hydra.Agent.ReservationScope.valid id.scope ∧
    ∃ u, via.pinnedRead s = .ok (id.history, some id.scope) u ∧
      (tr.send id.scope h c).toIO u = .ok (.ok r) t := by
  rw [via.checked] at call
  unfold Sent at call
  dsimp only at call
  rw [Hydra.WP.BaseIO.toIO_eq_ok, Hydra.WP.BaseIO.bind_eq] at call
  cases hchk : verify id s with
  | error err w =>
    simp [Hydra.WP.EIO.toBaseIO_eq_error.mpr hchk, Hydra.WP.BaseIO.pure_eq] at call
  | ok x u =>
    cases x
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr hchk] at call
    obtain ⟨valid, read⟩ := via.route_ok hchk
    exact ⟨valid, u, read, Hydra.WP.BaseIO.toIO_eq_ok.mpr call⟩

end Hydra.Controller.WorkerDispatch.Projected

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Agent Hydra.Completion WorkerDispatch
open Hydra.WP Std.WP

/-- Backend-neutral prepared held-row visit parameters replacing direct
SQLite `Config`, `Scan`, `Cold`, and `RecordedGrant` dependencies. -/
public structure PreparedRowVisit (K : Type) where
  /-- Backend grant row type. -/
  Row : Type
  /-- Full grant proposal call carried by a row. -/
  call : Row → Hydra.GrantProposal.Call UInt64 UInt64 String
  /-- Winning assignment number carried by a row. -/
  assignment : Row → Authorized.Assignment
  /-- Ordering key string carried by a row. -/
  anchor : Row → String
  /-- Backend configuration carrying realization worker routes. -/
  Config : Type
  /-- Configured worker routes. -/
  realizationWorkers : Config → Array Route
  /-- Open transport clients indexed by claimant. -/
  openClients : Config → (Route → ScopedTransport) → Except String (Std.HashMap UInt64 ScopedTransport)
  /-- Client map key completeness and uniqueness. -/
  client_keys : ∀ {config connect clients},
    openClients config connect = .ok clients →
    ((realizationWorkers config).toList.map Route.claimant).Nodup ∧
    ∀ k, k ∈ clients ↔ k ∈ (realizationWorkers config).map Route.claimant
  /-- Client lookup selects the route's own transport. -/
  client_at : ∀ {config connect clients route},
    openClients config connect = .ok clients →
    route ∈ realizationWorkers config →
    clients[route.claimant]? = some (connect route)
  /-- Backend scan handle. -/
  Scan : Type
  /-- Configuration of the scan. -/
  scanConfig : Scan → Config
  /-- Activation verifier for the scan. -/
  verify : Scan → Identity → IO Unit
  /-- Successful read predicate at scan step `i`. -/
  Read : Scan → Nat → Prop
  /-- Rows returned at scan step `i`. -/
  rows : Scan → Nat → Array Row
  /-- Delay bound for a winning window. -/
  delay : Scan → Row → Nat → Finset K → Nat
  /-- Winning window predicate. -/
  Wins : Scan → Row → Nat → Finset K → Prop
  /-- Ordering key projection on anchors. -/
  key : Scan → String → K
  /-- Matching windows predicate. -/
  Matching : Scan → Row → Nat → Nat → Finset K → Finset K → Prop
  /-- Authentic history witness for a scan and target row. -/
  Authentic : Scan → Row → Prop
  /-- Every winning window over an authentic scan hits the exact row. -/
  exact_row : ∀ {s : Scan} {target : Row} {start : Nat} {cut : Finset K},
    Wins s target start cut → Authentic s target →
    ∃ d ≤ delay s target start cut, Read s (start + d) ∧ target ∈ rows s (start + d)
  /-- Alternating service over recurring matching windows yields recurring contacts. -/
  recurring_pairs : ∀ [LinearOrder K] {s : Scan} {target : Row}
    {connect : Route → ScopedTransport} {clients : Std.HashMap UInt64 ScopedTransport}
    {available : Cslib.ωSequence Bool},
    Authentic s target →
    openClients (scanConfig s) connect = .ok clients →
    (call target).request.claimant ∈ (realizationWorkers (scanConfig s)).map Route.claimant →
    (∀ t, available (t + 1) = !available t) →
    (∃ᶠ i in Filter.atTop, ∃ gap left right, gap % 2 = 1 ∧ Wins s target i left ∧
      Wins s target (i + gap) right ∧ Matching s target i gap left right) →
    ∃ᶠ t in Filter.atTop, Read s t ∧ target ∈ rows s t ∧ available t = true

/-- Match a successful receipt lookup and a separately observed command
on the recovered handle to the route selected by the original claimant,
using backend-neutral `PreparedRowVisit` and `Projected.VerifiedClient`. -/
public theorem recovered_send {K : Type} {P : PreparedRowVisit K}
    {id : Identity} {ledger : Ledger id}
    {verify : Identity → IO Unit} {config : P.Config}
    {connect : Route → ScopedTransport} {clients : Std.HashMap UInt64 ScopedTransport}
    {proposal : Hydra.GrantProposal.Call UInt64 UInt64 String} {grant : Grant}
    {tr : ScopedTransport} {client : Client} {cmd : Hydra.Protocol.WorkerControl.Command}
    {reply : Hydra.Agent.Control.Reply} {a b s t : World}
    (opened : P.openClients config connect = .ok clients)
    (picked : clients[proposal.request.claimant]? = some tr)
    (receipt : recover ledger.store.authority proposal a = .ok (.granted grant) b)
    (via : Projected.VerifiedClient ledger verify tr client)
    (sent : Sent client grant.handle cmd reply s t) :
    ∃ route ∈ P.realizationWorkers config, ∃ assignment u,
      route.claimant = proposal.request.claimant ∧ tr = connect route ∧
      ledger.store.authority.lookupGrantReceipt proposal.key proposal.operation proposal.request a =
        .ok (some (.recorded (.granted assignment))) b ∧
      grant.handle = ⟨proposal.key, ⟨proposal.operation, route.claimant, assignment, proposal.request.descriptor⟩⟩ ∧
      Hydra.Agent.ReservationScope.valid id.scope ∧
      via.pinnedRead s = .ok (id.history, some id.scope) u ∧
      ((connect route).send id.scope grant.handle cmd).toIO u = .ok (.ok reply) t := by
  have present : proposal.request.claimant ∈ clients :=
    Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [picked])
  obtain ⟨route, member, same⟩ := Array.mem_map.mp ((P.client_keys opened).2 _ |>.mp present)
  have exactRoute := P.client_at opened member
  rw [same, picked] at exactRoute
  cases exactRoute
  obtain ⟨assignment, lookup, handle⟩ := (recover_iff _ _ _).mp receipt
  obtain ⟨valid, u, checked, transport⟩ := via.observed_scope _ _ _ _ _ sent
  exact ⟨route, member, assignment, u, same, rfl, lookup, by rw [same, handle], valid, checked, transport⟩

section PollStart

/-- The task body for one row, parameterized over the backend activation verifier `verify`. -/
public def poll {id : Identity} (ledger : Ledger id) (verify : IO Unit)
    (tr : Option ScopedTransport) (release : Hydra.Agent.Control.DispatchHandle → IO Unit)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) :
    IO Unit :=
  advanceWith ledger verify tr (some release) call assignment

private theorem poll_observed {id : Identity} {ledger : Ledger id} {verify : Identity → IO Unit}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String}
    {snapshot : Hydra.Agent.Control.Snapshot} {started decision}
    {a b c d e f g : World}
    (via : Projected.VerifiedClient ledger verify tr client)
    (entry : verify id a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verify id d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (advanced : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some snapshot) started decision)) g)
    (release : Hydra.Agent.Control.DispatchHandle → IO Unit) :
    poll ledger (verify id) (some tr) release call assignment a =
      (ledger.store.authority.dispatch grant.handle.key >>= fun next =>
        if next = some grant.handle.dispatch then
          if started == some .unavailable || snapshot.localReply.isSome then
            throw (IO.userError "realization unavailable or without an accepted decision")
          else pure ()
        else
          client.retire grant >>= fun
          | .ok (.settlement (.settled _)) | .ok (.unconfirmed (some _)) => pure ()
          | _ => throw (IO.userError "unconfirmed realization retirement")) g := by
  unfold Replay.matchesOutput at advanced; unfold poll advanceWith
  erw [EIO.bind_of_ok _ entry, EIO.bind_of_ok _ recovered]; simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]; dsimp only; erw [EIO.bind_of_ok _ verified]; rw [descriptor, IO.ofExcept_ok_eq]
  erw [EIO.bind_of_ok _ (EIO.pure_eq (payload, work) e), EIO.bind_of_ok _ current]; simp only [↓reduceIte]
  erw [EIO.bind_of_ok _ (EIO.pure_eq _ f)]
  have adv := advanced; rw [via.checked] at adv
  erw [EIO.bind_of_ok _ adv]
  refine congrArg (· g) (congrArg (ledger.store.authority.dispatch grant.handle.key >>= ·) (funext fun next => ?_))
  split
  · simp only [Option.isNone_some, Option.bind_some, Bool.or_false]
    split <;> [exact funext fun w => (EIO.bind_throw_eq _ _ w).trans (EIO.throw_eq _ w).symm; rfl]
  · rw [pure_bind, via.checked]; rfl

/-- After the active local reply, a successful return requires a second
dispatch read and a retirement response on the same checked client. -/
public theorem poll_ok_iff {id : Identity} {ledger : Ledger id} {verify : Identity → IO Unit}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {output : Hydra.Agent.Control.Evidence}
    {a b c d e f g t : World}
    (via : Projected.VerifiedClient ledger verify tr client)
    (entry : verify id a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verify id d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (active : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some ⟨.active, some (.ok output)⟩) none (some (.decided .committed)))) g)
    (release : Hydra.Agent.Control.DispatchHandle → IO Unit) :
    poll ledger (verify id) (some tr) release call assignment a = .ok () t ↔
      ∃ next u, ledger.store.authority.dispatch grant.handle.key g = .ok next u ∧
      next ≠ some grant.handle.dispatch ∧
      ((∃ flag, client.retire grant u = .ok (.ok (.settlement (.settled flag))) t) ∨
       (∃ phase, client.retire grant u = .ok (.ok (.unconfirmed (some phase))) t)) := by
  rw [poll_observed via entry recovered same charged verified descriptor current active release, EIO.bind_ok_iff]
  refine exists_congr fun next => exists_congr fun u => and_congr_right fun _ => ?_
  split; · simp_all [EIO.throw_eq]
  · rename_i diff; simp only [diff, ne_eq, not_false_eq_true, true_and]; erw [EIO.bind_eq]
    cases client.retire grant u with
    | error => simp
    | ok result z => rcases result with _ | (_ | r | p) <;> simp [EIO.throw_eq] <;>
        [cases r <;> simp [EIO.throw_eq, EIO.pure_eq]; cases p <;> simp [EIO.throw_eq, EIO.pure_eq]]

/-- A fresh Start with a still-current dispatch and no local reply returns
normally from the row task. -/
public theorem poll_started {id : Identity} {ledger : Ledger id} {verify : Identity → IO Unit}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {snapshot : Hydra.Agent.Control.Snapshot}
    {a b c d e f g t : World}
    (via : Projected.VerifiedClient ledger verify tr client)
    (entry : verify id a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verify id d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (advanced : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some snapshot) (some .started) none)) g)
    (later : ledger.store.authority.dispatch grant.handle.key g = .ok (some grant.handle.dispatch) t)
    (unreported : snapshot.localReply = none)
    (release : Hydra.Agent.Control.DispatchHandle → IO Unit) :
    poll ledger (verify id) (some tr) release call assignment a = .ok () t := by
  rw [poll_observed via entry recovered same charged verified descriptor current advanced release, EIO.bind_of_ok _ later]
  simp [unreported, EIO.pure_eq]

end PollStart
end Hydra.Controller.NamedRealizationConsumer

namespace Hydra.Controller.NamedRealizationConsumer.Service

open Cslib Filter Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.CausalAdmission Hydra.WP

local notation "Native" => Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

variable {K : Type} {P : PreparedRowVisit K} {s : P.Scan} {row : P.Row}
    {clients : Std.HashMap UInt64 ScopedTransport} {connect : Route → ScopedTransport}
    {before after : State}

/-- Reconstruct all dispatch coordinates without narrowing a scheduler index. -/
public def handle (P : PreparedRowVisit K) (row : P.Row) : Control.DispatchHandle :=
  ⟨(P.call row).key, ⟨(P.call row).operation, (P.call row).request.claimant,
    P.assignment row, (P.call row).request.descriptor⟩⟩

/-- Shared controller session, ledger, transport, and verification timestamps
for a held realization row, parametric over a backend-neutral `PreparedRowVisit`
and `Projected.VerifiedClient`. -/
public structure SessionCore (P : PreparedRowVisit K) (s : P.Scan)
    (clients : Std.HashMap UInt64 ScopedTransport) (row : P.Row) where
  /-- Reservation lineage and active route observed by the controller. -/
  id : Identity
  /-- Handles attached to that lineage. -/
  ledger : Ledger id
  /-- The selected worker transport. -/
  tr : ScopedTransport
  /-- The controller client performing the joint check. -/
  client : Client
  /-- Expected work for the selected output. -/
  work : LaunchDescriptor.Expected
  /-- Work descriptor inside the named charge binding. -/
  payload : String
  /-- Task / controller entry before the first verification. -/
  entryAt : World
  /-- Receipt lookup input. -/
  readAt : World
  /-- Input to the charge check. -/
  heldAt : World
  /-- Input to the second local verification. -/
  checkedAt : World
  /-- Current dispatch read input. -/
  dispatchAt : World
  /-- Input to the controller advance / Bind. -/
  bindAt : World
  /-- After Bind, before Observe. -/
  observeAt : World
  /-- The client verifies this ledger and route before each send. -/
  via : Projected.VerifiedClient ledger (P.verify s) tr client
  /-- The claimant selects this transport. -/
  picked : clients[(P.call row).request.claimant]? = some tr
  /-- Verify the activation before looking up the receipt. -/
  verifiedAtEntry : P.verify s id entryAt = .ok () readAt
  /-- Verify the activation after the charge check. -/
  verified : P.verify s id checkedAt = .ok () dispatchAt

/-- Service on an active, already admitted realization. -/
public structure Visit (P : PreparedRowVisit K) (s : P.Scan)
    (clients : Std.HashMap UInt64 ScopedTransport) (row : P.Row)
    extends SessionCore P s clients row where
  /-- Worker serving the completion command. -/
  worker : Native
  /-- Handle recovered from the original proposal. -/
  grant : Grant
  /-- Result echoed by the controller. -/
  output : Control.Evidence
  /-- Guard response, as yet unclassified. -/
  result : Authorized.ResolveResult
  /-- Input to the controller completion command. -/
  sendAt : World
  /-- Controller return from that command. -/
  returned : World
  /-- Independent worker input for Complete. -/
  requestAt : World
  /-- Worker state after observing the bundle. -/
  guardAt : World
  /-- Worker state after guard response. -/
  replied : World
  /-- The store returned a winning comparison. -/
  recovered : recover ledger.store.authority (P.call row) readAt = .ok (.granted grant) heldAt
  /-- The recovered assignment agrees with the held row. -/
  assignment : grant.handle.dispatch.assignment = P.assignment row
  /-- The charged winner read returns that exact dispatch. -/
  charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch heldAt =
    .ok (some grant.handle.dispatch) checkedAt
  /-- Interpret the outer descriptor and expected output. -/
  descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor = .ok (payload, work)
  /-- The dispatcher still offers this assignment. -/
  current : ledger.store.authority.dispatch grant.handle.key dispatchAt = .ok (some grant.handle.dispatch) bindAt
  /-- Bind succeeded on this handle. -/
  bound : Sent client grant.handle .bind (.binding .bound) bindAt observeAt
  /-- The active snapshot carried the local output. -/
  observed : Sent client grant.handle .observe
    (.observation (some ⟨.active, some (.ok output)⟩)) observeAt sendAt
  /-- The named consumer accepts the output fields. -/
  accepted : Replay.matchesOutput work output = true
  /-- The supplied activation and claimant pass the local permit predicate. -/
  permitted : ReservationScope.permitsWorker worker.ledgerIdentity (some id.history)
    (some id.scope) (P.call row).request.claimant grant.handle.dispatch.claimant id.scope = true
  /-- The worker independently finds a result with the same evidence. -/
  echo : ∃ observation bundle, worker.observe grant.handle requestAt = .ok (some observation) guardAt ∧
    observation.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some output
  /-- Guard for this handle. -/
  authority : Execution UInt64 UInt64 String
  /-- This worker uses that guard. -/
  installed : worker.UsesExecutionAt grant.handle authority
  /-- The resolve call returned an answer. -/
  answered : authority.resolve grant.handle.key grant.handle.dispatch.claimant
    grant.handle.dispatch.assignment .succeeded guardAt = .ok result replied
  /-- Match the interpreter's actual response to the checked client command. -/
  paired : ∀ reply, Grpc.ordinaryControl worker ⟨grant.handle, .complete output⟩ requestAt = .ok reply replied →
    Sent client grant.handle (.complete output) reply sendAt returned

/-- Place just the chosen calls in one protected history. -/
public structure Visit.AtCut (v : Visit P s clients row) (before cut after : State) : Prop where
  /-- The lookup matches the initial sample. -/
  reflects : ∀ answer, v.ledger.store.authority.lookupGrantReceipt (P.call row).key (P.call row).operation
    (P.call row).request v.readAt = .ok answer v.heldAt →
    before.lookupGrantReceipt (P.call row).key (P.call row).operation (P.call row).request = answer
  /-- Intervening commands preserve the history. -/
  intervening : Path before cut
  /-- The grant is still current at the guard. -/
  pending : cut.pendingDispatch v.grant.handle.key = some v.grant.handle.dispatch
  /-- The answer reflects resolution at this cut. -/
  guard : (cut.resolve v.grant.handle.key v.grant.handle.dispatch.claimant
    v.grant.handle.dispatch.assignment .succeeded).1 = v.result
  /-- The next sample includes that effect. -/
  later : Path (cut.resolve v.grant.handle.key v.grant.handle.dispatch.claimant
    v.grant.handle.dispatch.assignment .succeeded).2 after

/-- The exact grant, command and answer, including what reached the
selected scoped transport and the ordinary worker interpreter. -/
public def Visit.Confirmed (v : Visit P s clients row) (cut : State)
    (connect : Route → ScopedTransport) : Prop :=
  v.result = .committed ∧ v.grant.handle = handle P row ∧
  v.ledger.store.authority.lookupGrantReceipt (P.call row).key (P.call row).operation (P.call row).request v.readAt =
    .ok (some (.recorded (.granted (P.assignment row)))) v.heldAt ∧
  v.worker.Report (handle P row) .succeeded .committed cut ∧
  Grpc.ordinaryControl v.worker ⟨handle P row, .complete v.output⟩ v.requestAt =
    .ok (.completion (.decided .committed)) v.replied ∧
  v.client.advance v.grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
    .ok (.ok (.observed (some ⟨.active, some (.ok v.output)⟩) none (some (.decided .committed)))) v.returned ∧
  ∃ route ∈ P.realizationWorkers (P.scanConfig s), ∃ u,
    route.claimant = (P.call row).request.claimant ∧ v.tr = connect route ∧
    ReservationScope.valid v.id.scope ∧
    v.via.pinnedRead v.sendAt = .ok (v.id.history, some v.id.scope) u ∧
    ((connect route).send v.id.scope (handle P row) (.complete v.output)).toIO u =
      .ok (.ok (.completion (.decided .committed))) v.returned

/-- Derive the guard receipt from the protected pending dispatch and worker
report. The same reply reaches the client through the scoped callback. -/
public theorem Visit.confirmed {cut : State} (v : Visit P s clients row)
    (atCut : v.AtCut before cut after)
    (opened : P.openClients (P.scanConfig s) connect = .ok clients)
    (reachable : Path GrantRecovery.State.empty before) :
    v.Confirmed cut connect ∧ ∀ last, Path after last →
      last.authority (P.call row).key = .terminal (P.assignment row) .succeeded ∧
      last.grant (P.call row).key (P.call row).operation (P.call row).request =
        (.recorded (.granted (P.assignment row)), last) := by
  obtain ⟨obs, bundle, read, localResult, evidence⟩ := v.echo
  have result := propose read localResult evidence ⟨v.authority, v.installed, v.answered⟩
  have report : v.worker.Report v.grant.handle .succeeded v.result cut := ⟨_, _, _, _, result, v.installed, fun _ _ => atCut.guard⟩
  have commit := ((recovered_report v.recovered atCut.reflects reachable atCut.intervening report).2.1).mpr atCut.pending
  rw [commit] at result report
  have server := Grpc.ordinary_decided result; have sent := v.paired _ server
  have client := active v.bound v.observed v.accepted sent
  obtain ⟨route, mem, a, u, claim, picked, lookup, h, valid, pinned, delivered⟩ :=
    recovered_send opened v.picked v.recovered v.via sent
  obtain rfl : a = P.assignment row := by simpa [h] using v.assignment
  rw [claim] at h; change v.grant.handle = handle P row at h
  refine ⟨⟨commit, h, lookup, h ▸ report, by rwa [← h], client, route, mem, u, claim, picked, valid, pinned, by rwa [← h]⟩, fun last path => ?_⟩
  have kept := terminal report (atCut.later.trans path); rw [h] at kept
  have replay := (recovered_issue v.recovered atCut.reflects reachable).2 last
    (atCut.intervening.trans ((ReflTransGen.single (.resolve _ _ _ _ _)).trans (atCut.later.trans path)))
  exact ⟨kept, by rwa [v.assignment] at replay⟩

variable [LinearOrder K] {run : Nat → State} {available : ωSequence Bool}

/-- Under the given opportunity and service assumptions, one held poll
commits success on the original assignment. -/
public theorem recorded
    (opened : P.openClients (P.scanConfig s) connect = .ok clients)
    (routed : (P.call row).request.claimant ∈ (P.realizationWorkers (P.scanConfig s)).map Route.claimant)
    (visits : Nat → Visit P s clients row → Prop)
    (initial : Path GrantRecovery.State.empty (run 0))
    (order : ∀ i, Path (run i) (run (i+1)))
    (auth : P.Authentic s row)
    (pending : (run 0).pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (attributed : ∀ i v, visits i v → P.Read s i ∧ row ∈ P.rows s i ∧ available i = true ∧
      ∃ cut, v.AtCut (run i) cut (run (i+1)))
    (stable : ∀ i, (run i).pendingDispatch (P.call row).key = some (handle P row).dispatch →
      (¬ ∃ v, visits i v) → (run (i+1)).pendingDispatch (P.call row).key = some (handle P row).dispatch)
    (service : ∀ᶠ i in atTop, (run i).pendingDispatch (P.call row).key = some (handle P row).dispatch →
      P.Read s i → row ∈ P.rows s i → available i = true → ∃ v, visits i v)
    (opportunities : (∀ i, (run i).pendingDispatch (P.call row).key = some (handle P row).dispatch) →
      (∀ t, available (t+1) = !available t) ∧
      (∃ᶠ i in atTop, ∃ gap left right, gap % 2 = 1 ∧ P.Wins s row i left ∧
        P.Wins s row (i+gap) right ∧ P.Matching s row i gap left right)) :
    ∃ i, P.Read s i ∧ row ∈ P.rows s i ∧ available i = true ∧
      ∃ v cut, visits i v ∧ v.AtCut (run i) cut (run (i+1)) ∧ v.Confirmed cut connect ∧
      ∀ j > i, (run j).authority (P.call row).key = .terminal (P.assignment row) .succeeded ∧
        (run j).grant (P.call row).key (P.call row).operation (P.call row).request =
          (.recorded (.granted (P.assignment row)), run j) := by
  have later {i j : Nat} (le : i ≤ j) : Path (run i) (run j) := by
    induction j, le using Nat.le_induction with | base => exact .refl | succ n _ ih => exact ih.trans (order n)
  have progress : ∃ i v, visits i v := by
    by_contra absent
    have always (i : Nat) : (run i).pendingDispatch (P.call row).key = some (handle P row).dispatch := by
      induction i with | zero => exact pending | succ n ih => exact stable n ih (fun visit => absent ⟨n, visit⟩)
    obtain ⟨alt, pairs⟩ := opportunities always
    obtain ⟨i, ⟨read, mem, ready⟩, serve⟩ :=
      ((P.recurring_pairs auth opened routed alt pairs).and_eventually service).exists
    exact absent ⟨i, serve (always i) read mem ready⟩
  obtain ⟨i, v, visit⟩ := progress; obtain ⟨read, mem, ready, cut, placed⟩ := attributed i v visit
  obtain ⟨confirmed, keep⟩ := v.confirmed placed opened (initial.trans (later (Nat.zero_le i)))
  exact ⟨i, read, mem, ready, v, cut, visit, placed, confirmed, fun _ lt => keep _ (later lt)⟩

end Hydra.Controller.NamedRealizationConsumer.Service
