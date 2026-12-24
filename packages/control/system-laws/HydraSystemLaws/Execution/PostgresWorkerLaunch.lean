module

public import HydraQueuePostgresLaws.NamedRealizationConsumer

/-!
# PostgreSQL worker launch refinement

Compose PostgreSQL decision/grant/claim/replay/settlement proofs over one
shared pinned pool and world trace, and managed realization consumer start
followed by settlement on the same job and world state.
-/

namespace Hydra.Execution.PostgresWorkerLaunch

open Hydra.Agent
open Hydra.Agent.Recovery (ExecutionIdentity ManagedJournal)
open Hydra.Completion
open Hydra.Completion.ResourceReservedPostgres
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Hydra.WP (World)

/-- Over one pinned PostgreSQL pool (`Launch.attachWith limits pin tx`), one
decision `call`, one dispatch `d := ⟨call.operation, call.request.claimant, a,
call.request.descriptor⟩`, and one threaded world sequence
`s0 → t0 → t1 → t2 → t3`:
1. a consistent decision read with a granted receipt ties to either the
   current call (charged) or an older comparison,
2. a fresh launch claim requires the exact `"acquired"` SQL reply,
3. a completion replay requires `"already-committed"`, and
4. a positive release requires the single-row guarded settlement reply. -/
public theorem grant_claim_replay_settlement
    {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
    {poolName : String} {limits : Array ResourceReservation.Limit}
    {call : Decision.Call} {mode : Mode} {view : Decision.View}
    {a : Nat} {s0 t0 t1 t2 t3 : World}
    {j : ManagedJournal UInt64 UInt64 String}
    {id : ExecutionIdentity} {value : ByteArray}
    (readOk : Decision.read tx pin poolName limits call mode s0 = .ok view t0)
    (receipt : view.receipt = some (.recorded (.granted a)))
    (exposed : (Launch.attachWith limits pin tx).journal.managed = some j)
    (claimOk : j.claim call.key
      ⟨call.operation, call.request.claimant, a, call.request.descriptor⟩ id t0 = .ok .acquired t1)
    (replayOk : (Launch.attachWith limits pin tx).store.resolve
      call.key call.request.claimant a (.succeeded value) t1 = .ok .alreadyCommitted t2)
    (releaseOk : (Launch.attachWith limits pin tx).store.release
      call.key a t2 = .ok true t3) :
    let pool := Launch.attachWith limits pin tx
    let d : GrantRecovery.Dispatch UInt64 UInt64 String :=
      ⟨call.operation, call.request.claimant, a, call.request.descriptor⟩
    (∃ g, view.winner = some g ∧ view.entry.assignment = some g.row.assignment ∧
      ((g.row.call = call ∧ a = g.row.assignment ∧ view.charged = some g.held) ∨
       (g.row.call.operation ≠ call.operation ∧ a < g.row.assignment ∧ view.charged.isSome))) ∧
    Launch.ClaimReply pool call.key d id t0 t1 ∧
    Launch.ReplayReply pool call.key call.request.claimant a value t1 t2 ∧
    Launch.SettlementReply pool call.key a t2 t3 :=
  ⟨Decision.granted (Decision.read_consistent readOk) receipt,
   Launch.acquired exposed claimOk,
   Launch.replay replayOk,
   Launch.released releaseOk⟩

/-- Along one threaded execution `a0 → b0 → b1` on a single PostgreSQL
managed-consumer job `j`, a positive `Start` reply requires a fresh `recheck`
immediately prior to the scoped transport send, and subsequent `settle`
starting from `b0` requires destination closure, receipt/quiescence/release,
guarded source resolution, terminal readback, source release, and an uncharged
terminal final observation. -/
public theorem managed_start_and_settlement
    {j : Execution.Job}
    {grant : Hydra.Controller.WorkerDispatch.Grant}
    {tr : Hydra.Controller.WorkerDispatch.ScopedTransport}
    {reply : Control.Reply} {a0 b0 b1 : World}
    {policy : Execution.Policy}
    {result : Execution.Closed}
    (started : Execution.Started j grant tr reply a0 b0)
    (settled : Execution.settle j policy b0 = .ok result b1) :
    (∃ u, Hydra.Controller.NamedRealizationConsumer.Postgres.recheck
        j.source j.writer j.config j.target j.pool j.call j.item grant a0 = .ok () u ∧
      (tr.send j.target.token grant.handle .start).toIO u = .ok (.ok reply) b0) ∧
    ∃ u before v, ∃ store : ResourceReservation.Store,
    ∃ w answer x terminal y released z after,
      Execution.closed j policy b0 = .ok result u ∧
      Execution.original j u = .ok before v ∧
      Execution.Opened j store v w ∧
      store.authority.resolve j.call.key j.target.claimant 0 .succeeded w = .ok answer x ∧
      (answer = .committed ∨ answer = .alreadyCommitted) ∧
      Execution.original j x = .ok terminal y ∧
      terminal.entry = .terminal 0 .succeeded ∧
      store.authority.release j.call.key 0 y = .ok released z ∧
      Execution.original j z = .ok after b1 ∧
      after.entry = .terminal 0 .succeeded ∧ after.charged = some false :=
  ⟨Execution.started started, Execution.settled settled⟩

end Hydra.Execution.PostgresWorkerLaunch
