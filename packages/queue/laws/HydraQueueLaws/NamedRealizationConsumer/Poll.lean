module

public import HydraQueueLaws.NamedRealizationConsumer.Replay
public import HydraQueueLaws.NamedRealizationConsumer.SQLiteProjection
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueueLaws.NamedRealizationConsumer.SQLiteProjection
import all HydraQueueLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Agent Hydra.Completion WorkerDispatch

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The SQLite task body for one row, with its unused-release callback. -/
public def poll {id : Identity} (ledger : Ledger id) (exe db : System.FilePath)
    (tr : Option ScopedTransport) (release : Control.DispatchHandle → IO Unit)
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String) (assignment : Authorized.Assignment) :
    IO Unit :=
  advanceWith ledger (verifySQLite id exe db) tr (some release) call assignment

/-- After the active local reply, a successful return requires a second
dispatch read and a retirement response on the same checked client. -/
public theorem poll_ok_iff {id : Identity} {ledger : Ledger id} {exe db : System.FilePath}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String}
    {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {output : Control.Evidence}
    {a b c d e f g t : Token}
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
  unfold Projected.SQLiteClient at via
  unfold Replay.matchesOutput at active
  unfold poll advanceWith
  erw [Hydra.EST.bind_apply, entry]
  dsimp only
  erw [Hydra.EST.bind_apply, recovered]
  dsimp only
  simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_apply, charged]
  dsimp only
  erw [Hydra.EST.bind_apply, verified]
  dsimp only
  rw [descriptor]
  have parsed : IO.ofExcept (Except.ok (ε := String) (payload, work)) e = EST.Out.ok (payload, work) e := rfl
  erw [Hydra.EST.bind_apply, parsed]
  dsimp only
  erw [Hydra.EST.bind_apply, current]
  simp only [↓reduceIte, ← via.2.2]
  erw [Hydra.EST.bind_apply]
  have unit (i : Token) : (pure client : IO Client) i = EST.Out.ok client i := rfl
  erw [unit f]
  dsimp only
  erw [Hydra.EST.bind_apply, active]
  dsimp only
  erw [Hydra.EST.bind_ok]
  apply exists_congr
  intro next
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  split
  · rename_i eq
    simp [eq]
    intro impossible
    cases impossible
  · rename_i diff
    simp only [diff, ne_eq, not_false_eq_true, true_and]
    erw [Hydra.EST.bind_apply, unit u]
    dsimp only
    erw [Hydra.EST.bind_apply]
    cases client.retire grant u with
    | error => simp
    | ok result z =>
      have fail : (throw (IO.userError "unconfirmed realization retirement") : IO Unit) z =
          EST.Out.error (IO.userError "unconfirmed realization retirement") z := rfl
      have done : (pure () : IO Unit) z = EST.Out.ok () z := rfl
      cases result with
      | error => simp [fail]
      | ok result =>
        cases result with
        | unbound => simp [fail]
        | settlement r => cases r <;> simp [fail, done]
        | unconfirmed phase => cases phase <;> simp [fail, done]

/-- A fresh Start with a still-current dispatch and no local reply returns
normally from the SQLite row task. Its reads and worker advance use the
state returned by the preceding action. -/
public theorem poll_started {id : Identity} {ledger : Ledger id} {sqlite database : System.FilePath}
    {tr : ScopedTransport} {client : Client} {grant : Grant}
    {call : Hydra.GrantProposal.Call UInt64 UInt64 String} {assignment : Authorized.Assignment}
    {work : LaunchDescriptor.Expected} {payload : String} {snapshot : Control.Snapshot}
    {a b c d e f g t : Token}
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
  unfold Projected.SQLiteClient at via
  unfold Replay.matchesOutput at advanced
  unfold poll advanceWith
  erw [Hydra.EST.bind_apply, entry]
  dsimp only
  erw [Hydra.EST.bind_apply, recovered]
  dsimp only
  simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [Hydra.EST.bind_apply, charged]
  dsimp only
  erw [Hydra.EST.bind_apply, verified]
  dsimp only
  rw [descriptor]
  have parsed : IO.ofExcept (Except.ok (ε := String) (payload, work)) e =
      EST.Out.ok (payload, work) e := rfl
  erw [Hydra.EST.bind_apply, parsed]
  dsimp only
  erw [Hydra.EST.bind_apply, current]
  simp only [↓reduceIte, ← via.2.2]
  erw [Hydra.EST.bind_apply]
  have built : (pure client : IO Client) f = EST.Out.ok client f := rfl
  erw [built]
  dsimp only
  erw [Hydra.EST.bind_apply, advanced]
  dsimp only
  erw [Hydra.EST.bind_apply, later]
  simp [unreported]
  rfl

end Hydra.Controller.NamedRealizationConsumer
