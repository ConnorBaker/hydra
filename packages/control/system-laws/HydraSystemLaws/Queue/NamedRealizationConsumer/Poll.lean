module

public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
public import HydraFoundationProof.WP

namespace Hydra.Controller.NamedRealizationConsumer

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
  unfold Projected.SQLiteClient at via
  unfold Replay.matchesOutput at advanced
  unfold poll advanceWith
  erw [EIO.bind_of_ok _ entry]
  dsimp only
  erw [EIO.bind_of_ok _ recovered]
  dsimp only
  simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]
  dsimp only
  erw [EIO.bind_of_ok _ verified]
  rw [descriptor, IO.ofExcept_ok_eq]
  erw [EIO.bind_of_ok _ (EIO.pure_eq (payload, work) e), EIO.bind_of_ok _ current]
  simp only [↓reduceIte, ← via.2.2]
  erw [EIO.bind_of_ok _ (EIO.pure_eq client f), EIO.bind_of_ok _ advanced]
  dsimp only
  refine congrArg (· g) (congrArg (ledger.store.authority.dispatch grant.handle.key >>= ·) (funext fun next => ?_))
  split
  · simp only [Option.isNone_some, Option.bind_some, Bool.or_false]
    split
    · funext w
      exact (EIO.bind_throw_eq _ _ w).trans (EIO.throw_eq _ w).symm
    · rfl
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
  split
  · simp_all [EIO.throw_eq]
  · rename_i diff
    simp only [diff, ne_eq, not_false_eq_true, true_and]
    erw [EIO.bind_eq]
    cases client.retire grant u with
    | error => simp
    | ok result z =>
      rcases result with _ | (_ | r | p) <;> simp [EIO.throw_eq]
      · cases r <;> simp [EIO.throw_eq, EIO.pure_eq]
      · cases p <;> simp [EIO.throw_eq, EIO.pure_eq]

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
  rw [poll_observed via entry recovered same charged verified descriptor current advanced release,
    EIO.bind_of_ok _ later]
  simp [unreported, EIO.pure_eq]

end Hydra.Controller.NamedRealizationConsumer
