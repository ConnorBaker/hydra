module

public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraCompletionPostgresLaws.Promotion
public import HydraWorkerLaws.TerminationEvidence

/-!
# PostgreSQL worker launch refinement

Compose PostgreSQL decision/grant/claim/replay/settlement proofs, managed
realization consumer start and settlement traces, standby promotion read
coverage, held-page prefix consistency, and typed termination evidence laws.
-/

namespace Hydra.Execution.PostgresWorkerLaunch

open Hydra.Agent
open Hydra.Agent.Recovery (ExecutionIdentity ManagedJournal)
open Hydra.Completion
open Hydra.Completion.ResourceReservedPostgres
open Hydra.Completion.Postgres.Promotion (ReadCut Plan)
open Hydra.Completion.Promotion (Position)
open Hydra.Controller.NamedRealizationConsumer.Postgres
open Hydra.WP (World)

/-- A consistent PostgreSQL decision read with a granted receipt ties to
either the current call (charged) or an older comparison; a fresh launch
claim requires the exact `"acquired"` SQL reply, a completion replay requires
`"already-committed"`, and a positive release requires the single-row
guarded settlement reply. -/
public theorem grant_claim_replay_settlement
    {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
    {poolName : String} {limits : Array ResourceReservation.Limit}
    {call : Decision.Call} {mode : Mode} {view : Decision.View}
    {a : Nat} {s0 t0 : World}
    (readOk : Decision.read tx pin poolName limits call mode s0 = .ok view t0)
    (receipt : view.receipt = some (.recorded (.granted a)))
    {pool : Launch.Pool} {j : ManagedJournal UInt64 UInt64 String}
    {key : Key} {d : GrantRecovery.Dispatch UInt64 UInt64 String}
    {id : ExecutionIdentity} {s1 t1 s2 t2 s3 t3 : World}
    {claimant : UInt64} {assignment : Authorized.Assignment} {value : ByteArray}
    (exposed : pool.journal.managed = some j)
    (claimOk : j.claim key d id s1 = .ok .acquired t1)
    (replayOk : pool.store.resolve key claimant assignment (.succeeded value) s2 =
      .ok .alreadyCommitted t2)
    (releaseOk : pool.store.release key assignment s3 = .ok true t3) :
    (∃ g, view.winner = some g ∧ view.entry.assignment = some g.row.assignment ∧
      ((g.row.call = call ∧ a = g.row.assignment ∧ view.charged = some g.held) ∨
       (g.row.call.operation ≠ call.operation ∧ a < g.row.assignment ∧ view.charged.isSome))) ∧
    Launch.ClaimReply pool key d id s1 t1 ∧
    Launch.ReplayReply pool key claimant assignment value s2 t2 ∧
    Launch.SettlementReply pool key assignment s3 t3 :=
  ⟨Decision.granted (Decision.read_consistent readOk) receipt,
   Launch.acquired exposed claimOk,
   Launch.replay replayOk,
   Launch.released releaseOk⟩

/-- A positive PostgreSQL managed-consumer `Start` reply requires a fresh
`recheck` immediately prior to the scoped transport send, and a positive
`settle` requires destination closure, receipt/quiescence/release, guarded
source resolution, terminal readback, source release, and an uncharged
terminal final observation. -/
public theorem managed_start_and_settlement
    {j : Execution.Job}
    {grant : Hydra.Controller.WorkerDispatch.Grant}
    {tr : Hydra.Controller.WorkerDispatch.ScopedTransport}
    {reply : Control.Reply} {a0 b0 : World}
    {policy : Execution.Policy}
    {result : Execution.Closed}
    {a1 b1 : World}
    (started : Execution.Started j grant tr reply a0 b0)
    (settled : Execution.settle j policy a1 = .ok result b1) :
    (∃ u, Hydra.Controller.NamedRealizationConsumer.Postgres.recheck
        j.source j.writer j.config j.target j.pool j.call j.item grant a0 = .ok () u ∧
      (tr.send j.target.token grant.handle .start).toIO u = .ok (.ok reply) b0) ∧
    ∃ u before v, ∃ store : ResourceReservation.Store,
    ∃ w answer x terminal y released z after,
      Execution.closed j policy a1 = .ok result u ∧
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

/-- Across writer promotion, a captured writer read released on a standby
binds the admitted scalar value to a standby replay position covering its
insertion bound, and two adjacent held-page reads over a common ordered
inventory return its exact combined prefix without skips or duplicates. -/
public theorem writer_promotion_protects_read
    {cut : ReadCut} {plan : Plan} {statement : String}
    {s t u v : World} {applied : Position} {value : String}
    {writerPin : Option Hydra.Completion.Postgres.Gate.WriterPin}
    {standbyDirectory : Option String}
    (captured : plan.captureRead statement writerPin standbyDirectory s = .ok cut t)
    (released : cut.release u = .ok (some (applied, value)) v)
    {tx : Hydra.Sql.Postgres.Transaction} {pin : LedgerLineage}
    {poolName : String} {limits : Array ResourceReservation.Limit}
    {lo hi : UInt64} {mode : Mode} {n m : Nat}
    {ps pt pu pv : World}
    {rows rest : List HeldPage.Row} {cursor : HeldPage.Cursor}
    {next : Option HeldPage.Cursor}
    {held : HeldPage.Row → Bool} {grants : List HeldPage.Row}
    (ordered : HeldPage.Ordered grants)
    (first : HeldPage.read tx pin poolName limits lo hi none n mode ps = .ok (rows, some cursor) pt)
    (second : HeldPage.read tx pin poolName limits lo hi (some cursor) m mode pu = .ok (rest, next) pv)
    (prefix₁ : HeldPage.Reflects tx (HeldPage.window pin poolName limits lo hi mode) none n ps pt held grants)
    (prefix₂ : HeldPage.Reflects tx (HeldPage.window pin poolName limits lo hi mode) (some cursor) m pu pv held grants) :
    (cut.Admitted plan statement s t value writerPin standbyDirectory ∧
      applied.Covers cut.required ∧ cut.Replayed u v applied value) ∧
    rows ++ rest = (HeldPage.inventory (HeldPage.window pin poolName limits lo hi mode) held grants).take (n + m) :=
  ⟨ReadCut.protected_read captured released,
   HeldPage.pages ordered first second prefix₁ prefix₂⟩

/-- Automatic replacement termination evidence is uniquely determined by its
rendered wire representation, binds the exact expected `WorkerInstance`, and
rejects empty, timeout, health-check, readiness, liveness, and unreachable
tokens before mutating PostgreSQL launch state. -/
public theorem termination_evidence_guards_replacement
    {expected : WorkerInstance} {raw : String} {ev : TerminationEvidence}
    (parsed : TerminationEvidence.parseFor expected raw = .ok ev)
    {a b : TerminationEvidence} (same : a.render = b.render) :
    ev.boundActor = expected ∧ a = b ∧
    ((∃ err, TerminationEvidence.parse "" = .error err) ∧
     (∃ err, TerminationEvidence.parse "timeout" = .error err) ∧
     (∃ err, TerminationEvidence.parse "timeout:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "healthcheck:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "health-check:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "unreachable:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "probe-failed:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "heartbeat-timeout:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "liveness:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "readiness:worker-1" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:timeout" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:healthcheck" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:unreachable" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:aws:i-1:worker-1:TIMEOUT" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:timeout:i-1:worker-1:sigkill" = .error err) ∧
     (∃ err, TerminationEvidence.parse "host-terminated:aws:unreachable:worker-1:sigkill" = .error err)) :=
  ⟨TerminationEvidence.parseFor_boundActor parsed,
   TerminationEvidence.render_injective same,
   TerminationEvidence.parse_rejects_nonTermination⟩

end Hydra.Execution.PostgresWorkerLaunch
