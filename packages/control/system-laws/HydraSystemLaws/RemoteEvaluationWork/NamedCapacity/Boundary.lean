module

public import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
public import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
public import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
public import HydraQueuePostgresLaws.NamedEvaluationConsumer

/-!
# Managed evaluator execution boundary

Establishes continuity across reservation holds, protected SQLite/PostgreSQL
journals, and detached managed capture owners:
- competing detached owners serialize on one protected journal history so at
  most one starts the backend (`Detached.Authority.two_owners`);
- any sealed capture links back to its winning fresh begin and acknowledged
  terminal (`Detached.Authority.seal_acknowledged`);
- PostgreSQL retry turnover preserves the exact charged demand vector and
  paired citation (`Postgres.Retry.transferred`);
- overlapping attempts retain both charges within capacity, and releasing a
  settled predecessor restores pre-replacement load (`Overlap.charged`,
  `Overlap.released`).
-/

namespace Hydra.Controller.RemoteEvaluationWork.NamedCapacity

open Hydra.Evaluator
open Hydra.Capacity (load withinCapacity)
open Hydra.Completion.ResourceReservation (Store)
open Hydra.Protocol.EvaluationRecovery (Plan)
open Hydra.WP

/-- Continuity of reservation holds, protected journal history, detached
capture owners, and PostgreSQL retry turnover across failure and replacement:
1. two competing detached owners serialize on one retained history so at least
   one halts at replay or conflict before launching the backend;
2. any sealed capture traces to a fresh winning begin and an acknowledged
   terminal on the same protected handle;
3. a PostgreSQL retry turnover checks the original abstaining enrollment,
   rechecks it at turnover time, and transfers the exact charge with a paired
   citation;
4. overlapping predecessor and replacement holds stay within capacity, and
   releasing the settled predecessor removes only the original charge. -/
public theorem execution_boundary_refinement
    -- (1) Competing detached owners on one protected SQLite journal
    {auth : ManagedIets.Detached.Authority} {jid : JournalAuthority.Id}
    {file file' wire wire' : String} {attempt got got' : Journal.Attempt}
    {profile : Profiles.Profile} {exe : String} {op : ByteArray}
    {result result' : Profiles.CaptureResult}
    {ds dt du dv : World}
    (left : auth.Supplied jid file wire attempt profile exe op ds)
    (right : auth.Supplied jid file' wire' attempt profile exe op du)
    (done : ManagedIets.Detached.execute file ds = .ok (got, result) dt)
    (done' : ManagedIets.Detached.execute file' du = .ok (got', result') dv)
    -- (2) Sealed outcome acknowledgment on the winning owner
    {n : Nat} {outcome : Except Iets.RunError Unit}
    {sf st : World} {sfile swire : String} {sgot : Journal.Attempt}
    (sealedIn : auth.Supplied jid sfile swire attempt profile exe op sf)
    (sealedOut : ManagedIets.Detached.execute sfile sf = .ok (sgot, .ok (.sealed n outcome)) st)
    -- (3) PostgreSQL retry turnover
    {ε : Type} {pgId : JournalAuthority.Id}
    {srcTx writerTx : Hydra.Sql.Postgres.Transaction}
    {pgCfg : Hydra.Controller.DurableQueue.PostgresAdmission.Identity.Config}
    {pgRoute : Protected ε pgId}
    {pgDecode pgQuiescent pgIntent pgAuthorize pgAssignment} {ps pt : World}
    (turnover : Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.run
      srcTx writerTx pgCfg pgRoute pgDecode pgQuiescent pgIntent pgAuthorize ps =
      .ok (.transferred pgAssignment) pt)
    -- (4) Overlapping reservation charges & predecessor-only release
    {plan : Plan} {store curStore : Store} {poolPin : String × String}
    {beforeSet bothSet remainingSet : Finset Restart.Grpc.Slot}
    {limit : String → Nat} {charge : Restart.Grpc.Slot → String → Nat}
    {rs rt : World}
    (overlap : Restart.Grpc.Overlap plan store poolPin beforeSet bothSet limit charge)
    (reopened : Restart.Grpc.scope curStore = some poolPin)
    (reflects : Restart.Grpc.ReflectsRelease curStore bothSet remainingSet rs rt)
    (released : curStore.authority.release plan.previous.key plan.predecessor rs = .ok true rt) :
    -- (1) Single winning begin among competing owners
    (got = attempt ∧ got' = attempt ∧ ∃ x h y x' h' y',
      SQLiteJournal.openProtected auth.sqlite auth.database jid x = .ok h y ∧
      SQLiteJournal.openProtected auth.sqlite auth.database jid x' = .ok h' y' ∧
      let src := Profiles.journalBinding (profile.binding exe) (some op)
      ∀ (log : List ByteArray) (i j : Nat), i ≠ j →
        log[i]? = some src → log[j]? = some src →
        auth.ReplyAt jid attempt src y (log.take i) →
        auth.ReplyAt jid attempt src y' (log.take j) →
        let answer : Profiles.CaptureResult :=
          if log.head? == some src then .ok .existing else .error .beginConflict
        (result = answer ∧ ManagedIets.Detached.Stopped wire (h.store.begin attempt src) y dt) ∨
        (result' = answer ∧ ManagedIets.Detached.Stopped wire' (h'.store.begin attempt src) y' dv)) ∧
    -- (2) Sealed capture linked to winning begin and acknowledged terminal
    (sgot = attempt ∧ ∃ x handle y z,
      SQLiteJournal.openProtected auth.sqlite auth.database jid x = .ok handle y ∧
      handle.store.begin attempt (Profiles.journalBinding (profile.binding exe) (some op))
        (IO.mkRef (none : Option (Task (Except IO.Error Unit))) y).state = .ok .created z ∧
      ManagedIets.Detached.Acknowledged handle.store attempt
        (Profiles.journalBinding (profile.binding exe) (some op)) n outcome) ∧
    -- (3) PostgreSQL turnover with rechecked enrollment & paired citation
    (pgAssignment = pgIntent.assignment.succ ∧
      ∃ item u, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.predecessor
        srcTx writerTx pgCfg pgIntent ps = .ok item u) ∧
    -- (4) Both holds within capacity & predecessor-only release
    ((plan.previous.key, plan.predecessor) ∈ bothSet ∧
      (plan.previous.key, plan.predecessor + 1) ∈ bothSet ∧
      withinCapacity limit charge bothSet ∧
      Restart.Grpc.scope curStore = Restart.Grpc.scope store ∧
      remainingSet = bothSet.erase (plan.previous.key, plan.predecessor) ∧
      (plan.previous.key, plan.predecessor + 1) ∈ remainingSet ∧
      ∀ r, load charge remainingSet r = load charge beforeSet r) := by
  have htwo := ManagedIets.Detached.Authority.two_owners left right done done'
  have hseal := ManagedIets.Detached.Authority.seal_acknowledged sealedIn sealedOut
  have hpg := Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred turnover
  have hchg := overlap.charged
  have hrel := overlap.released reopened reflects released
  refine ⟨htwo, hseal, ⟨hpg.1, ?_⟩,
    ⟨hchg.1, hchg.2.1, hchg.2.2.1, hrel.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2⟩⟩
  obtain ⟨item, _, _, _, u, _, _, _, _, _, _, hpred, _⟩ := hpg.2
  exact ⟨item, u, hpred⟩

end Hydra.Controller.RemoteEvaluationWork.NamedCapacity
