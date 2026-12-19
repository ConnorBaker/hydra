module

public import HydraQueueSQLiteLaws.DurableQueue.SQLiteHeldProgress.Service
public import HydraQueueNixLaws.NamedRealizationConsumer.Active
public import HydraSystemLaws.Queue.NamedRealizationConsumer.Poll
public import HydraQueueSQLiteLaws.NamedRealizationConsumer.Selected
public import HydraWorkerServer.Grpc
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorkerServerLaws.Grpc
import HydraFoundationProof.WP

namespace Hydra.Controller.NamedRealizationConsumer.Service

open Cslib Filter Hydra.Agent Hydra.Completion WorkerDispatch Relation
open ExecutionAuthority (Worker)
open Hydra.Completion.ResourceReservedSQLite
open Hydra.CausalAdmission

local notation "Token" => ST.Internal.Void IO.RealWorld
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

/-- Service on an active, already admitted realization. The controller and
server have independent IO states. The adapter must attribute these calls
to one visit and place the returned guard in the sampled ledger history. -/
public structure Visit (s : Scan K) (clients : Std.HashMap UInt64 ScopedTransport)
    (row : RecordedGrant) where
  /-- Reservation lineage and active route observed by the controller. -/
  id : Identity
  /-- Handles attached to that lineage. -/
  ledger : Ledger id
  /-- The selected worker transport. -/
  tr : ScopedTransport
  /-- The controller client performing the joint check. -/
  client : Client
  /-- Worker serving the completion command. -/
  worker : Native
  /-- Handle recovered from the original proposal. -/
  grant : Grant
  /-- Result echoed by the controller. -/
  output : Control.Evidence
  /-- Expected work for the selected output. -/
  work : LaunchDescriptor.Expected
  /-- Work descriptor inside the named charge binding. -/
  payload : String
  /-- Guard response, as yet unclassified. -/
  result : Authorized.ResolveResult
  /-- Controller entry after the task is scheduled. -/
  start : Token
  /-- Receipt lookup input. -/
  readAt : Token
  /-- Input to the charge check. -/
  heldAt : Token
  /-- Input to the second local verification. -/
  checkedAt : Token
  /-- Current dispatch read input. -/
  dispatchAt : Token
  /-- Input to the controller advance. -/
  bindAt : Token
  /-- After Bind, before Observe. -/
  observeAt : Token
  /-- Input to the controller completion command. -/
  sendAt : Token
  /-- Controller return from that command. -/
  returned : Token
  /-- Independent worker input for Complete. -/
  requestAt : Token
  /-- Worker state after observing the bundle. -/
  guardAt : Token
  /-- Worker state after guard response. -/
  replied : Token
  /-- The scan and controller share a reservation lineage. -/
  pin : ledger.store.authority.lineage = some s.pin
  /-- The client uses this path and both pinned handles. -/
  via : Projected.SQLiteClient ledger s.exe s.config.ledger tr client
  /-- The claimant selects this transport. -/
  picked : clients[row.call.request.claimant]? = some tr
  /-- Recheck the activation before recovering the grant. -/
  verifiedAtEntry : verifySQLite id s.exe s.config.ledger start = .ok () readAt
  /-- The store returned a winning comparison. -/
  recovered : recover ledger.store.authority row.call readAt = .ok (.granted grant) heldAt
  /-- The recovered assignment agrees with the held row. -/
  assignment : grant.handle.dispatch.assignment = row.assignment
  /-- The charged winner read returns that exact dispatch. -/
  charged : ledger.store.winnerWhileHeld grant.handle.key grant.handle.dispatch heldAt =
    .ok (some grant.handle.dispatch) checkedAt
  /-- Recheck activation before reading current authority. -/
  verified : verifySQLite id s.exe s.config.ledger checkedAt = .ok () dispatchAt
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
  have result := propose read localResult evidence
    (show v.worker.Guard v.grant.handle .succeeded v.result v.guardAt v.replied from
      ⟨v.authority, v.installed, v.answered⟩)
  have report : v.worker.Report v.grant.handle .succeeded v.result cut :=
    ⟨_, _, _, _, result, v.installed, fun _ _ => atCut.guard⟩
  have commit := ((recovered_report v.recovered atCut.reflects reachable atCut.intervening report).2.1).mpr atCut.pending
  rw [commit] at result report
  have server := Grpc.ordinary_decided result
  have sent := v.paired _ server
  have client := active v.bound v.observed v.accepted sent
  obtain ⟨route, mem, a, u, claim, picked, lookup, h, valid, pinned, delivered⟩ :=
    Projected.sqlite_recovered_send opened v.picked v.recovered v.via sent
  have exactAssignment : a = row.assignment := by simpa [h] using v.assignment
  subst a
  rw [claim] at h
  change v.grant.handle = handle row at h
  constructor
  · refine ⟨commit, h, lookup, h ▸ report, ?_, client, route, mem, u, claim, picked, valid, pinned, ?_⟩
    · rwa [← h]
    · rwa [← h]
  · intro last path
    have kept := terminal report (atCut.later.trans path)
    rw [h] at kept
    have replay := (recovered_issue v.recovered atCut.reflects reachable).2 last
      (atCut.intervening.trans ((ReflTransGen.single (.resolve _ _ _ _ _)).trans (atCut.later.trans path)))
    exact ⟨kept, by rwa [v.assignment] at replay⟩

/-- The task through its second dispatch read. A served commit fixes the
client reply. The checked client's subsequent retirement can still return
a known phase without confirming settlement. -/
public theorem Visit.return_iff {cut : State} (v : Visit s clients row)
    (confirmed : v.Confirmed cut connect) (release : Control.DispatchHandle → IO Unit) (t : Token) :
    poll v.ledger s.exe s.config.ledger clients[row.call.request.claimant]? release row.call
      row.assignment v.start = .ok () t ↔
      ∃ next u, v.ledger.store.authority.dispatch row.call.key v.returned = .ok next u ∧
      next ≠ some (handle row).dispatch ∧
      ((∃ flag, v.client.retire v.grant u = .ok (.ok (.settlement (.settled flag))) t) ∨
       (∃ phase, v.client.retire v.grant u = .ok (.ok (.unconfirmed (some phase))) t)) := by
  obtain ⟨_, same, _, _, _, active, _⟩ := confirmed
  have task := poll_ok_iff (t := t) v.via v.verifiedAtEntry v.recovered v.assignment v.charged
    v.verified v.descriptor v.current active release
  rw [v.picked]
  rw [same] at task
  exact task

/-- A still-current second read raises even if the ordinary completion
exchange returned a commit. No correspondence is assumed for this read. -/
public theorem Visit.still_current {cut : State} (v : Visit s clients row)
    (confirmed : v.Confirmed cut connect) (release : Control.DispatchHandle → IO Unit) (u : Token)
    (current : v.ledger.store.authority.dispatch row.call.key v.returned =
      .ok (some (handle row).dispatch) u) :
    ∃ err endAt, poll v.ledger s.exe s.config.ledger clients[row.call.request.claimant]? release
      row.call row.assignment v.start = .error err endAt := by
  cases run : poll v.ledger s.exe s.config.ledger clients[row.call.request.claimant]? release
      row.call row.assignment v.start with
  | error => exact ⟨_, _, rfl⟩
  | ok _ t =>
    obtain ⟨next, _, read, changed, _⟩ := (v.return_iff confirmed release t).mp run
    rw [current] at read
    cases read
    exact (changed rfl).elim

/-- If the second read reflects the sampled successor, the commit has
removed the pending dispatch. The remaining test concerns only the
retirement result. Neither alternative proves a physical release. -/
public theorem Visit.after_commit {cut : State} (v : Visit s clients row)
    (atCut : v.AtCut before cut after)
    (opened : s.config.clients connect = .ok clients)
    (reachable : Path GrantRecovery.State.empty before)
    (release : Control.DispatchHandle → IO Unit) (u t : Token)
    (read : v.ledger.store.authority.dispatch row.call.key v.returned =
      .ok (after.pendingDispatch row.call.key) u) :
    after.pendingDispatch row.call.key = none ∧
    (poll v.ledger s.exe s.config.ledger clients[row.call.request.claimant]? release row.call
      row.assignment v.start = .ok () t ↔
      (∃ flag, v.client.retire v.grant u = .ok (.ok (.settlement (.settled flag))) t) ∨
      (∃ phase, v.client.retire v.grant u = .ok (.ok (.unconfirmed (some phase))) t)) := by
  obtain ⟨confirmed, kept⟩ := v.confirmed atCut opened reachable
  have closed := (kept after .refl).1
  have absent : after.pendingDispatch row.call.key = none := by
    cases pending : after.pendingDispatch row.call.key with
    | none => rfl
    | some d =>
      have openKey := after.pending_dispatch_authority _ pending
      rw [closed] at openKey
      contradiction
  exact ⟨absent, by rw [v.return_iff confirmed]; simp [read, absent]⟩

section
open Hydra.WP Std.WP
private theorem pure_base_eq {α : Type} (x : α) (t : Token) : (pure x : BaseIO α) t = ⟨x, t⟩ := by
  apply Triple.BaseIO_of
  set_option experimental.vcgen true in vcgen
end

/-- A client can claim a commit without changing the pending assignment.
No interpretation of that reply as a served visit can leave the same
dispatch pending in the next sample. -/
public theorem callback_only {grant : Grant} {work : LaunchDescriptor.Expected} {e : Control.Evidence}
    (policy : Replay.matchesOutput work e = true) (t : Token)
    (opened : s.config.clients connect = .ok clients)
    (reachable : Path GrantRecovery.State.empty before)
    (pending : before.pendingDispatch row.call.key = some (handle row).dispatch)
    (same : grant.handle = handle row) :
    (∃ client : Client, client.advance grant (pure <| Replay.matchesOutput work ·) t =
      .ok (.ok (.observed (some ⟨.active, some (.ok e)⟩) none (some (.decided .committed)))) t) ∧
    ¬ ∃ (v : Visit s clients row) (cut : State), v.grant = grant ∧ v.AtCut before cut before := by
  let client : Client := ⟨fun h command => pure <| .ok <|
    if h = handle row then match command with
      | .bind => .binding .bound
      | .observe => .observation (some ⟨.active, some (.ok e)⟩)
      | .complete _ => .completion (.decided .committed)
      | _ => .observation none
    else .observation none⟩
  constructor
  · refine ⟨client, active (u := t) (v := t) ?_ ?_ policy ?_⟩ <;> rw [same] <;>
      simp only [Sent, client, Hydra.WP.BaseIO.toIO_eq_ok, ite_true] <;>
      exact pure_base_eq _ t
  · rintro ⟨v, cut, _, placed⟩
    have closed := ((v.confirmed placed opened reachable).2 before .refl).1
    have openKey := before.pending_dispatch_authority _ pending
    rw [closed] at openKey
    contradiction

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
    induction j, le using Nat.le_induction with
    | base => exact .refl
    | succ n _ ih => exact ih.trans (order n)
  have progress : ∃ i v, visits i v := by
    by_contra absent
    have always (i : Nat) : (run i).pendingDispatch row.call.key = some (handle row).dispatch := by
      induction i with
      | zero => exact pending
      | succ n ih => exact stable n ih (fun visit => absent ⟨n, visit⟩)
    obtain ⟨alt, pairs⟩ := opportunities always
    have authentic : s.Authentic row := ⟨run, stored, order, faithful⟩
    have hits := Scan.recurring_pairs authentic opened routed selected alt pairs
    obtain ⟨i, ⟨read, mem, contact⟩, serve⟩ := (hits.and_eventually service).exists
    have ready : available i = true := (Bool.and_eq_true_iff.mp contact).2
    exact absent ⟨i, serve (always i) read mem ready⟩
  obtain ⟨i, v, visit⟩ := progress
  obtain ⟨read, mem, ready, cut, placed⟩ := attributed i v visit
  obtain ⟨confirmed, keep⟩ := v.confirmed placed opened (initial.trans (later (Nat.zero_le i)))
  exact ⟨i, read, mem, ready, v, cut, visit, placed, confirmed, fun _ lt => keep _ (later lt)⟩

end Hydra.Controller.NamedRealizationConsumer.Service
