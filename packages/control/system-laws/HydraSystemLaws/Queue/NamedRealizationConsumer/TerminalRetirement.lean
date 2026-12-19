module

public import HydraSystemLaws.Queue.NamedRealizationConsumer.CompletionCut
public import HydraSystemLaws.Queue.NamedRealizationConsumer.Dispatch
public import HydraWorkerLaws.WorkerDispatch.Retirement
public import HydraWorkerLaws.WorkerDispatch.Grant
import HydraFoundationProof.WP
import all HydraQueue.NamedRealizationConsumer
import all HydraWorkerLaws.WorkerDispatch.Observation
import all HydraWorker.WorkerDispatch

/-! Select retirement when a held grant has no current dispatch after
protected completion. -/

namespace Hydra.Controller.NamedRealizationConsumer.TerminalRetirement

open Hydra.Agent Hydra.Agent.Control Hydra.Completion Hydra.Controller.WorkerDispatch
open Dispatch (Issued handle)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.NamedRealizationConsumer (advanceWith checkedClient)
open Hydra.Controller.WorkerDispatch (exists_grant)
open Hydra.WP Std.WP

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem eio_pure_eq {ε α : Type} (a : α) (s : World) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : World) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq
local notation "LedgerState" => GrantRecovery.State UInt64 UInt64 String
local notation "Path" => Relation.ReflTransGen GrantRecovery.State.Step

/-- The next visit reads the original receipt and charge, then samples the
current dispatch and the launch journal. The two logical reads reflect
one protected history cut. -/
public structure Visit {id : Identity} (ledger : Ledger id) (row : RecordedGrant)
    (last : LedgerState) (entry retireAt : World) : Prop where
  /-- Entry checks, exact reads and a consumed launch journal record. -/
  observed : ∃ readAt heldAt checkedAt dispatchAt journalAt launch work recorded,
    ledger.verify entry = .ok () readAt ∧
    ledger.store.authority.lookupGrantReceipt row.call.key row.call.operation row.call.request readAt =
      .ok (last.lookupGrantReceipt row.call.key row.call.operation row.call.request) heldAt ∧
    ledger.store.winnerWhileHeld row.call.key (handle row).dispatch heldAt =
      .ok (some (handle row).dispatch) checkedAt ∧
    ledger.verify checkedAt = .ok () dispatchAt ∧
    LaunchDescriptor.NamedCapacity.interpret row.call.request.descriptor = .ok (launch, work) ∧
    ledger.store.authority.dispatch row.call.key dispatchAt =
      .ok (last.pendingDispatch row.call.key) journalAt ∧
    ledger.journal.read row.call.key (handle row).dispatch journalAt = .ok recorded retireAt ∧
    (recorded = .claimed ∨ recorded = .retiredClaimed)

/-- The outer consumer keeps an observed settlement or still-present
phase. Release is a separate worker and authority effect. -/
public def finish : Except Error Retirement → IO Unit
  | .ok (.settlement (.settled _)) | .ok (.unconfirmed (some _)) => pure ()
  | _ => throw (IO.userError "unconfirmed realization retirement")

/-- The continuation is the actual checked client at the same activation
as the next visit's store and launch journal. -/
public def continueAt {id : Identity} (ledger : Ledger id) (transport : ScopedTransport)
    (grant : Grant) : IO Unit := do
  finish (← (checkedClient id ledger.verify transport).retire grant)

variable {id : Identity} {ledger : Ledger id} {transport : ScopedTransport}
  {row : RecordedGrant} {before issued cut last : LedgerState}
  {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle}
  {entry retireAt : World}

/-- If the protected history includes the commit and still exposes a
charged claimed grant, the next visit recovers that grant and executes
retirement from this read. The path to the commit can include a lost
reply. No Start, Observe, or Complete occurs in this continuation. -/
public theorem after_commit (won : Issued row before issued) (earlier : Path issued cut)
    (comparison : CompletionCut.AtCut worker (handle row) cut)
    (kept : Path (cut.resolve row.call.key row.call.request.claimant row.assignment .succeeded).2 last)
    (visit : Visit ledger row last entry retireAt) :
    ∃ grant, grant.handle = handle row ∧
      last.authority row.call.key = .terminal row.assignment .succeeded ∧
      advance ledger transport row.call row.assignment entry = continueAt ledger transport grant retireAt := by
  obtain ⟨_, retained⟩ := won.hidden earlier comparison.pending .succeeded
  obtain ⟨terminal, inactive, _, _⟩ := retained last kept
  obtain ⟨readAt, heldAt, checkedAt, dispatchAt, journalAt, launch, work, recorded,
    verified, found, charged, rechecked, parsed, current, journal, classified⟩ := visit.observed
  have path := (earlier.tail (.resolve cut row.call.key row.call.request.claimant row.assignment .succeeded)).trans kept
  have stored := (won.recover.2 last path).1
  rw [last.lookupGrantReceipt_recorded _ _ _ _ stored] at found
  obtain ⟨grant, same⟩ := exists_grant (handle row)
  have recovered : recover ledger.store.authority row.call readAt = .ok (.granted grant) heldAt :=
    (recover_iff ..).mpr ⟨row.assignment, found, same⟩
  rw [inactive] at current
  refine ⟨grant, same, terminal, ?_⟩
  unfold advance advanceWith continueAt
  erw [EIO.bind_of_ok _ verified, EIO.bind_of_ok _ recovered]
  simp only [same, handle, beq_self_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ charged]
  dsimp only
  erw [EIO.bind_of_ok _ rechecked]
  rw [parsed]
  have parse : IO.ofExcept (Except.ok (ε := String) (launch, work)) dispatchAt =
      EST.Out.ok (launch, work) dispatchAt := io_ofExcept_eq _ dispatchAt
  erw [EIO.bind_of_ok _ parse, EIO.bind_of_ok _ current]
  simp only [reduceCtorEq, ↓reduceIte]
  erw [EIO.bind_of_ok _ journal]
  rcases classified with rfl | rfl <;>
  · dsimp only
    erw [EIO.bind_of_ok _ (eio_pure_eq none _)]
    dsimp only
    erw [EIO.bind_of_ok _ (eio_pure_eq (checkedClient id ledger.verify transport) _)]
    rfl

open Hydra.Controller.WorkerDispatch (Succeeds call_ok bound pure_ok throw_not)

variable {client : Client} {grant : Grant} {s t : World}

/-- When the checked phase is still stopping, retirement stops at
ConfirmQuiescence. Its return boundary is that command's return boundary. -/
public theorem still_stopping
    (ok : client.retire grant s = .ok (.ok (.unconfirmed (some .stopping))) t) :
    ∃ b r revoked,
      Sent client grant.handle .bind (.binding .bound) s b ∧
      Sent client grant.handle .revoke (.phase (some revoked)) b r ∧
      Sent client grant.handle .confirmQuiescence (.phase (some .stopping)) r t := by
  unfold Client.retire at ok
  obtain ⟨binding, b, initiated, afterBind⟩ := ExceptT.bind_ok ok
  split at afterBind
  case isFalse =>
    obtain ⟨eq, _⟩ := pure_ok afterBind
    cases eq
  subst binding
  obtain ⟨revoked, r, revoke, afterRevoke⟩ := ExceptT.bind_ok afterBind
  cases revoked <;> try exact (throw_not afterRevoke).elim
  rename_i phase
  cases phase
  case none =>
    obtain ⟨eq, _⟩ := pure_ok afterRevoke
    cases eq
  obtain ⟨confirmed, u, confirm, rest⟩ := ExceptT.bind_ok afterRevoke
  cases confirmed <;> try exact (throw_not rest).elim
  rename_i phase
  cases phase with
  | none =>
    obtain ⟨eq, _⟩ := pure_ok rest
    cases eq
  | some phase =>
    cases phase
    case stopping =>
      obtain ⟨_, rfl⟩ := pure_ok rest
      exact ⟨b, r, _, bound initiated, call_ok revoke, call_ok confirm⟩
    all_goals
      first
      | obtain ⟨eq, _⟩ := pure_ok rest
        cases eq
      | obtain ⟨reply, _, _, run⟩ := ExceptT.bind_ok rest
        cases reply <;> try exact (throw_not run).elim
        obtain ⟨eq, _⟩ := pure_ok run
        cases eq

end Hydra.Controller.NamedRealizationConsumer.TerminalRetirement
