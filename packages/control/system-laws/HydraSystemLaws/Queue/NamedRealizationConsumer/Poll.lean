module

public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraQueueSQLiteLaws.NamedRealizationConsumer.SQLiteProjection
import all HydraQueueNixLaws.NamedRealizationConsumer.Replay
import all HydraQueue.NamedRealizationConsumer
import HydraFoundationProof.WP

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Agent Hydra.Completion WorkerDispatch
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok_iff {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    set_option experimental.vcgen true in vcgen
    subst_vars
    apply Exists.intro; apply Exists.intro; constructor <;> assumption
  · rintro ⟨a, u, hx, hf⟩
    exact (EIO.bind_of_ok f hx).trans hf

private theorem eio_bind_eq {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : Token) :
    (x >>= f) s = match x s with | .ok v u => f v u | .error e u => .error e u := by
  cases h : x s with
  | ok v u => exact EIO.bind_of_ok f h
  | error e u => exact EIO.bind_of_error f h

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_eq {ε α : Type} (e : ε) (s : Token) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq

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
  erw [EIO.bind_of_ok _ entry]
  dsimp only
  erw [EIO.bind_of_ok _ recovered]
  dsimp only
  simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]
  dsimp only
  erw [EIO.bind_of_ok _ verified]
  rw [descriptor]
  have parsed : IO.ofExcept (Except.ok (ε := String) (payload, work)) e = EST.Out.ok (payload, work) e :=
    io_ofExcept_eq _ e
  erw [EIO.bind_of_ok _ parsed]
  dsimp only
  erw [EIO.bind_of_ok _ current]
  simp only [↓reduceIte, ← via.2.2]
  erw [EIO.bind_of_ok _ (eio_pure_eq client f)]
  erw [EIO.bind_of_ok _ active]
  dsimp only
  erw [eio_bind_ok_iff]
  apply exists_congr
  intro next
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  split
  · rename_i eq
    simp only [eq, ne_eq, not_true_eq_false, false_and, iff_false]
    intro impossible
    simp only [Option.isNone_some, Option.bind_some, Option.isSome_some, Bool.or_true, ↓reduceIte] at impossible
    obtain ⟨_, _, bad, _⟩ := eio_bind_ok_iff.mp impossible
    exact (eio_throw_ok bad).elim
  · rename_i diff
    simp only [diff, ne_eq, not_false_eq_true, true_and]
    erw [EIO.bind_of_ok _ (eio_pure_eq client u)]
    erw [eio_bind_eq]
    cases client.retire grant u with
    | error => simp
    | ok result z =>
      have fail : (throw (IO.userError "unconfirmed realization retirement") : IO Unit) z =
          EST.Out.error (IO.userError "unconfirmed realization retirement") z := eio_throw_eq _ z
      have done : (pure () : IO Unit) z = EST.Out.ok () z := eio_pure_eq () z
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
  erw [EIO.bind_of_ok _ entry]
  dsimp only
  erw [EIO.bind_of_ok _ recovered]
  dsimp only
  simp only [same, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]
  dsimp only
  erw [EIO.bind_of_ok _ verified]
  rw [descriptor]
  have parsed : IO.ofExcept (Except.ok (ε := String) (payload, work)) e =
      EST.Out.ok (payload, work) e := io_ofExcept_eq _ e
  erw [EIO.bind_of_ok _ parsed]
  dsimp only
  erw [EIO.bind_of_ok _ current]
  simp only [↓reduceIte, ← via.2.2]
  erw [EIO.bind_of_ok _ (eio_pure_eq client f)]
  erw [EIO.bind_of_ok _ advanced]
  dsimp only
  erw [EIO.bind_of_ok _ later]
  simp only [↓reduceIte, Option.isNone_some, Option.bind_some, unreported,
    Option.isSome_none, Bool.or_false]
  split
  · rename_i bad
    exfalso
    revert bad
    decide
  · exact eio_pure_eq () t

end Hydra.Controller.NamedRealizationConsumer
