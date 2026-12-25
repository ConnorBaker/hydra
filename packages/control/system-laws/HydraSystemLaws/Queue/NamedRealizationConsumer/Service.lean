module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraQueueSQLiteLaws.NamedRealizationConsumer
public import HydraWorkerServer.Grpc
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerServerLaws.Grpc
public import HydraFoundationProof.WP
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraQueueSQLiteLaws.NamedRealizationConsumer
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import all HydraWorkerRpcLaws.WorkerDispatch.Grpc.NamedControl
import all HydraWorker.ReservationScope.Core
import all HydraFoundation.Hex

namespace Hydra.Controller.NamedRealizationConsumer

section PollStart
open Hydra.Agent Hydra.Completion WorkerDispatch
open Hydra.WP Std.WP

/-- The SQLite task body for one row, with its unused-release callback. -/
public def poll {id : Identity} (ledger : Ledger id) (exe db : System.FilePath)
    (tr : Option ScopedTransport) (release : Control.DispatchHandle → IO Unit)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) :
    IO Unit :=
  advanceWith ledger (verifySQLite id exe db) tr (some release) call assignment

private theorem poll_observed {id : Identity} {ledger : Ledger id} {exe db : System.FilePath}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String}
    {snapshot : Control.Snapshot} {started decision}
    {a b c d e f g : World}
    (via : Projected.SQLiteClient ledger exe db tr client)
    (entry : verifySQLite id exe db a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verifySQLite id exe db d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (advanced : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some snapshot) started decision)) g)
    (release : Control.DispatchHandle → IO Unit) :
    poll ledger exe db (some tr) release call assignment a =
      (ledger.store.authority.dispatch grant.handle.key >>= fun next =>
        if next = some grant.handle.dispatch then
          if started == some .unavailable || snapshot.localReply.isSome then
            throw (IO.userError "realization unavailable or without an accepted decision")
          else pure ()
        else
          client.retire grant >>= fun
          | .ok (.settlement (.settled _)) | .ok (.unconfirmed (some _)) => pure ()
          | _ => throw (IO.userError "unconfirmed realization retirement")) g := by
  unfold Projected.SQLiteClient at via; unfold Replay.matchesOutput at advanced; unfold poll advanceWith
  erw [EIO.bind_of_ok _ entry, EIO.bind_of_ok _ recovered]; simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]; dsimp only; erw [EIO.bind_of_ok _ verified]; rw [descriptor, IO.ofExcept_ok_eq]
  erw [EIO.bind_of_ok _ (EIO.pure_eq (payload, work) e), EIO.bind_of_ok _ current]; simp only [↓reduceIte, ← via.2.2]
  erw [EIO.bind_of_ok _ (EIO.pure_eq client f), EIO.bind_of_ok _ advanced]
  refine congrArg (· g) (congrArg (ledger.store.authority.dispatch grant.handle.key >>= ·) (funext fun next => ?_))
  split
  · simp only [Option.isNone_some, Option.bind_some, Bool.or_false]
    split <;> [exact funext fun w => (EIO.bind_throw_eq _ _ w).trans (EIO.throw_eq _ w).symm; rfl]
  · rw [pure_bind]; rfl

/-- After the active local reply, a successful return requires a second
dispatch read and a retirement response on the same checked client. -/
public theorem poll_ok_iff {id : Identity} {ledger : Ledger id} {exe db : System.FilePath}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {output : Control.Evidence}
    {a b c d e f g t : World}
    (via : Projected.SQLiteClient ledger exe db tr client)
    (entry : verifySQLite id exe db a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verifySQLite id exe db d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (active : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some ⟨.active, some (.ok output)⟩) none (some (.decided .committed)))) g)
    (release : Control.DispatchHandle → IO Unit) :
    poll ledger exe db (some tr) release call assignment a = .ok () t ↔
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
normally from the SQLite row task. Its reads and worker advance use the
state returned by the preceding action. -/
public theorem poll_started {id : Identity} {ledger : Ledger id} {sqlite database : System.FilePath}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {snapshot : Control.Snapshot}
    {a b c d e f g t : World}
    (via : Projected.SQLiteClient ledger sqlite database tr client)
    (entry : verifySQLite id sqlite database a = .ok () b)
    (recovered : recover ledger.store.authority call b = .ok (.granted grant) c)
    (same : grant.handle.dispatch.assignment = assignment)
    (charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch c =
      .ok (some grant.handle.dispatch) d)
    (verified : verifySQLite id sqlite database d = .ok () e)
    (descriptor : LaunchDescriptor.NamedCapacity.interpret grant.handle.dispatch.descriptor =
      .ok (payload, work))
    (current : ledger.store.authority.dispatch grant.handle.key e = .ok (some grant.handle.dispatch) f)
    (advanced : client.advance grant (pure <| Replay.matchesOutput work ·) f =
      .ok (.ok (.observed (some snapshot) (some .started) none)) g)
    (later : ledger.store.authority.dispatch grant.handle.key g = .ok (some grant.handle.dispatch) t)
    (unreported : snapshot.localReply = none)
    (release : Control.DispatchHandle → IO Unit) :
    poll ledger sqlite database (some tr) release call assignment a = .ok () t := by
  rw [poll_observed via entry recovered same charged verified descriptor current advanced release, EIO.bind_of_ok _ later]
  simp [unreported, EIO.pure_eq]

section Start
open WorkerDispatch.Client.NamedControl (Listener Paired)

end Start
end PollStart
end Hydra.Controller.NamedRealizationConsumer

namespace Hydra.Controller.NamedRealizationConsumer.Service

open Cslib Filter Hydra.Agent Hydra.Completion WorkerDispatch Relation
open Hydra.Agent.ExecutionAuthority (Worker)
open Hydra.Completion.ResourceReservedSQLite
open Hydra.CausalAdmission Hydra.WP

local notation "Native" => Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
local notation "State" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => ReflTransGen GrantRecovery.State.Step

variable {K : Type} {s : Scan K} {row : RecordedGrant}
    {clients : Std.HashMap UInt64 ScopedTransport} {connect : Route → ScopedTransport}
    {before after : State}

/-- Reconstruct all dispatch coordinates without narrowing a scheduler index. -/
public def handle (row : RecordedGrant) : Control.DispatchHandle :=
  ⟨row.call.key, ⟨row.call.operation, row.call.request.claimant,
    row.assignment, row.call.request.descriptor⟩⟩

/-- Shared controller session, ledger, transport, and verification timestamps
for a held realization row, parametric over the activation check `verify`. -/
public structure SessionCore (s : Scan K) (clients : Std.HashMap UInt64 ScopedTransport)
    (row : RecordedGrant) (verify : Identity → IO Unit) where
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
  /-- The scan and controller share a reservation lineage. -/
  pin : ledger.store.authority.lineage = some s.pin
  /-- The client uses this path and both pinned handles. -/
  via : Projected.SQLiteClient ledger s.exe s.config.ledger tr client
  /-- The claimant selects this transport. -/
  picked : clients[row.call.request.claimant]? = some tr
  /-- Verify the activation before looking up the receipt. -/
  verifiedAtEntry : verify id entryAt = .ok () readAt
  /-- Verify the activation after the charge check. -/
  verified : verify id checkedAt = .ok () dispatchAt

/-- Service on an active, already admitted realization. The controller and
server have independent IO states. The adapter must attribute these calls
to one visit and place the returned guard in the sampled ledger history. -/
public structure Visit (s : Scan K) (clients : Std.HashMap UInt64 ScopedTransport)
    (row : RecordedGrant) extends
    SessionCore s clients row (fun id => verifySQLite id s.exe s.config.ledger) where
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
  recovered : recover ledger.store.authority row.call readAt = .ok (.granted grant) heldAt
  /-- The recovered assignment agrees with the held row. -/
  assignment : grant.handle.dispatch.assignment = row.assignment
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
    (some id.scope) row.call.request.claimant grant.handle.dispatch.claimant id.scope = true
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

/-- Place just the chosen calls in one protected history. The exact
receipt is interpreted at the read. Other commands can occur up to the
guard, which must still see the same pending dispatch. Include its effect
and any later commands before taking the next sample. -/
public structure Visit.AtCut (v : Visit s clients row) (before cut after : State) : Prop where
  /-- The lookup matches the initial sample. -/
  reflects : ∀ answer, v.ledger.store.authority.lookupGrantReceipt row.call.key row.call.operation
    row.call.request v.readAt = .ok answer v.heldAt →
    before.lookupGrantReceipt row.call.key row.call.operation row.call.request = answer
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
public def Visit.Confirmed (v : Visit s clients row) (cut : State)
    (connect : Route → ScopedTransport) : Prop :=
  v.result = .committed ∧ v.grant.handle = handle row ∧
  v.ledger.store.authority.lookupGrantReceipt row.call.key row.call.operation row.call.request v.readAt =
    .ok (some (.recorded (.granted row.assignment))) v.heldAt ∧
  v.worker.Report (handle row) .succeeded .committed cut ∧
  Grpc.ordinaryControl v.worker ⟨handle row, .complete v.output⟩ v.requestAt =
    .ok (.completion (.decided .committed)) v.replied ∧
  v.client.advance v.grant (pure <| Replay.matchesOutput v.work ·) v.bindAt =
    .ok (.ok (.observed (some ⟨.active, some (.ok v.output)⟩) none (some (.decided .committed)))) v.returned ∧
  ∃ route ∈ s.config.realizationWorkers, ∃ u,
    route.claimant = row.call.request.claimant ∧ v.tr = connect route ∧
    ReservationScope.valid v.id.scope ∧
    Projected.pinnedRead v.id s.exe s.config.ledger v.sendAt = .ok (v.id.history, some v.id.scope) u ∧
    ((connect route).send v.id.scope (handle row) (.complete v.output)).toIO u =
      .ok (.ok (.completion (.decided .committed))) v.returned

/-- Derive the guard receipt from the protected pending dispatch and worker
report. The same reply reaches the client through the scoped callback. -/
public theorem Visit.confirmed {cut : State} (v : Visit s clients row)
    (atCut : v.AtCut before cut after)
    (opened : s.config.clients connect = .ok clients)
    (reachable : Path GrantRecovery.State.empty before) :
    v.Confirmed cut connect ∧ ∀ last, Path after last →
      last.authority row.call.key = .terminal row.assignment .succeeded ∧
      last.grant row.call.key row.call.operation row.call.request = (.recorded (.granted row.assignment), last) := by
  obtain ⟨obs, bundle, read, localResult, evidence⟩ := v.echo
  have result := propose read localResult evidence ⟨v.authority, v.installed, v.answered⟩
  have report : v.worker.Report v.grant.handle .succeeded v.result cut := ⟨_, _, _, _, result, v.installed, fun _ _ => atCut.guard⟩
  have commit := ((recovered_report v.recovered atCut.reflects reachable atCut.intervening report).2.1).mpr atCut.pending
  rw [commit] at result report
  have server := Grpc.ordinary_decided result; have sent := v.paired _ server
  have client := active v.bound v.observed v.accepted sent
  obtain ⟨route, mem, a, u, claim, picked, lookup, h, valid, pinned, delivered⟩ :=
    Projected.sqlite_recovered_send opened v.picked v.recovered v.via sent
  obtain rfl : a = row.assignment := by simpa [h] using v.assignment
  rw [claim] at h; change v.grant.handle = handle row at h
  refine ⟨⟨commit, h, lookup, h ▸ report, by rwa [← h], client, route, mem, u, claim, picked, valid, pinned, by rwa [← h]⟩, fun last path => ?_⟩
  have kept := terminal report (atCut.later.trans path); rw [h] at kept
  have replay := (recovered_issue v.recovered atCut.reflects reachable).2 last
    (atCut.intervening.trans ((ReflTransGen.single (.resolve _ _ _ _ _)).trans (atCut.later.trans path)))
  exact ⟨kept, by rwa [v.assignment] at replay⟩

variable [LinearOrder K] {run : Nat → State} {available : ωSequence Bool}

/-- Under the given opportunity and service assumptions, one held poll
commits success on the original assignment. Later completion samples
retain the receipt and decision regardless of changes to physical holds. -/
public theorem recorded {interpret : String → Option Work} {c : Candidate}
    (opened : s.config.clients connect = .ok clients)
    (routed : row.call.request.claimant ∈ s.config.realizationWorkers.map Route.claimant)
    (selected : row.selection interpret = some c)
    (visits : Nat → Visit s clients row → Prop)
    (initial : Path GrantRecovery.State.empty (run 0))
    (order : ∀ i, Path (run i) (run (i+1)))
    (stored : (run 0).records (row.call.key, row.call.operation) =
      some ⟨row.call.request, .granted row.assignment⟩)
    (faithful : ∀ i, ∀ g ∈ s.rows i, (run i).records (g.call.key, g.call.operation) =
      some ⟨g.call.request, .granted g.assignment⟩)
    (pending : (run 0).pendingDispatch row.call.key = some (handle row).dispatch)
    (attributed : ∀ i v, visits i v → s.Read i ∧ row ∈ s.rows i ∧ available i = true ∧
      ∃ cut, v.AtCut (run i) cut (run (i+1)))
    (stable : ∀ i, (run i).pendingDispatch row.call.key = some (handle row).dispatch →
      (¬ ∃ v, visits i v) → (run (i+1)).pendingDispatch row.call.key = some (handle row).dispatch)
    (service : ∀ᶠ i in atTop, (run i).pendingDispatch row.call.key = some (handle row).dispatch →
      s.Read i → row ∈ s.rows i → available i = true → ∃ v, visits i v)
    (opportunities : (∀ i, (run i).pendingDispatch row.call.key = some (handle row).dispatch) →
      (∀ t, available (t+1) = !available t) ∧
      (∃ᶠ i in atTop, ∃ gap left right, gap % 2 = 1 ∧ s.Wins row i left ∧
        s.Wins row (i+gap) right ∧ s.Matching row i gap left right)) :
    ∃ i, s.Read i ∧ row ∈ s.rows i ∧ available i = true ∧
      ∃ v cut, visits i v ∧ v.AtCut (run i) cut (run (i+1)) ∧ v.Confirmed cut connect ∧
      ∀ j > i, (run j).authority row.call.key = .terminal row.assignment .succeeded ∧
        (run j).grant row.call.key row.call.operation row.call.request =
          (.recorded (.granted row.assignment), run j) := by
  have later {i j : Nat} (le : i ≤ j) : Path (run i) (run j) := by
    induction j, le using Nat.le_induction with | base => exact .refl | succ n _ ih => exact ih.trans (order n)
  have progress : ∃ i v, visits i v := by
    by_contra absent
    have always (i : Nat) : (run i).pendingDispatch row.call.key = some (handle row).dispatch := by
      induction i with | zero => exact pending | succ n ih => exact stable n ih (fun visit => absent ⟨n, visit⟩)
    obtain ⟨alt, pairs⟩ := opportunities always
    obtain ⟨i, ⟨read, mem, contact⟩, serve⟩ :=
      ((Scan.recurring_pairs ⟨run, stored, order, faithful⟩ opened routed selected alt pairs).and_eventually service).exists
    exact absent ⟨i, serve (always i) read mem (Bool.and_eq_true_iff.mp contact).2⟩
  obtain ⟨i, v, visit⟩ := progress; obtain ⟨read, mem, ready, cut, placed⟩ := attributed i v visit
  obtain ⟨confirmed, keep⟩ := v.confirmed placed opened (initial.trans (later (Nat.zero_le i)))
  exact ⟨i, read, mem, ready, v, cut, visit, placed, confirmed, fun _ lt => keep _ (later lt)⟩

end Hydra.Controller.NamedRealizationConsumer.Service
