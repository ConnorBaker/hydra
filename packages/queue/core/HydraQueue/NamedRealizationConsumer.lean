module

public import HydraWorker.WorkerDispatch
public import HydraCompletionApi.ResourceReservation.Json
public import HydraWorker.ReservationScope.Core
public import HydraWorkerRecovery.Recovery.Core
public import HydraWorkerRecovery.ReservationIdentity
import HydraWorker.LaunchDescriptor.NamedCapacity

/-! Drive original named realization grants through the worker that owns
their claimant. A charged row supplies a wake, the exact comparison supplies
a handle, and only the worker can consume the launch. A provider that
can recheck an unused retirement may settle that exact hold locally. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.Completion
open Hydra.Agent

/-- The durable reservation origin and the separate worker routing token
observed together. A physical address may change without changing either. -/
public abbrev Identity := ReservationIdentity

/-- The origin retained by an already opened reservation or launch handle. -/
public def origin (lineage : Option LedgerLineage) : Option (String × String) :=
  lineage.map fun pin => (pin.domain, pin.identity)

/-- The consumer cannot combine a store and a launch journal from different
reservation histories. The observation checks the current worker activation
at the same time as the current reservation history. -/
public structure Ledger (id : Identity) where
  store : ResourceReservation.Store
  journal : Recovery.Journal UInt64 UInt64 String
  observe : IO (String × Option String)
  reservation : origin store.authority.lineage = some (id.domain, id.history)
  launches : origin journal.lineage = some (id.domain, id.history)

/-- A consumer ledger witnesses matching reservation and launch histories.
This says nothing about the trustworthiness of the storage adapter. -/
public theorem Ledger.same_origin {id : Identity} (ledger : Ledger id) :
    origin ledger.store.authority.lineage = origin ledger.journal.lineage :=
  ledger.reservation.trans ledger.launches.symm

private def verifyObserved (id : Identity) (observe : IO (String × Option String)) : IO Unit := do
  unless (← observe) == (id.history, some id.scope) && ReservationScope.valid id.scope do
    throw (IO.userError "named worker reservation lineage or scope changed")

/-- Recheck both origin-bound handles and the active route. The adapter
must also guard each local effect in its own transaction. -/
public def Ledger.verify {id : Identity} (ledger : Ledger id) : IO Unit := do
  ledger.store.authority.lineage.forM (·.verify)
  ledger.journal.lineage.forM (·.verify)
  verifyObserved id ledger.observe

/-- Bind an observed identity to both local handles before accepting work. -/
public def attach (id : Identity) (store : ResourceReservation.Store)
    (journal : Recovery.Journal UInt64 UInt64 String)
    (observe : IO (String × Option String)) : IO (Ledger id) := do
  if h : origin store.authority.lineage = some (id.domain, id.history) ∧
      origin journal.lineage = some (id.domain, id.history) then
    let ledger : Ledger id := ⟨store, journal, observe, h.1, h.2⟩
    ledger.verify
    return ledger
  throw (IO.userError "named grant and worker journal require the same pinned reservation lineage")

-- The controller supplies the checked scope afresh for every command.
-- No client already closed over a different scope enters the consumer.
private def checkedClient (id : Identity) (verify : IO Unit)
    (transport : WorkerDispatch.ScopedTransport) : WorkerDispatch.Client where
  send handle command := do
    if let .error cause ← verify.toBaseIO then return .error (.unobserved cause)
    transport.send id.scope handle command

private def Ledger.client {id : Identity} (ledger : Ledger id)
    (transport : WorkerDispatch.ScopedTransport) : WorkerDispatch.Client :=
  checkedClient id ledger.verify transport

private def agrees (work : LaunchDescriptor.Expected) (evidence : Control.Evidence) : Bool :=
  evidence.derivationPath == work.derivationPath && evidence.outputName == work.outputName &&
    work.outputPath.all (· == evidence.outputPath)

-- The generic entry point below checks each handle separately. Only the
-- SQLite adapter that opens both handles together can use a joint check.
private def advanceWith {id : Identity} (ledger : Ledger id) (verify : IO Unit)
    (transport : Option WorkerDispatch.ScopedTransport)
    (settleUnused : Option (Control.DispatchHandle → IO Unit))
    (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (assignment : Authorized.Assignment) : IO Unit := do
  verify
  let store := ledger.store.authority
  let journal := ledger.journal
  let client : IO WorkerDispatch.Client := do
    let some route := transport | throw (IO.userError "no route for this realization claimant")
    return checkedClient id verify route
  let .granted grant ← WorkerDispatch.recover store call
    | throw (IO.userError "missing exact realization receipt")
  let handle := grant.handle
  unless handle.dispatch.assignment == assignment do
    throw (IO.userError "realization assignment changed")
  let some _ ← ledger.store.winnerWhileHeld handle.key handle.dispatch
    | throw (IO.userError "realization no longer holds its exact resource charges")
  verify
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret handle.dispatch.descriptor)
  if (← store.dispatch handle.key) = some handle.dispatch then
    let .ok progress ← (← client).advance grant (pure <| agrees work ·)
      | throw (IO.userError "unconfirmed realization worker command")
    match progress with
    | .unbound _ => throw (IO.userError "worker could not recover realization binding")
    | .observed snapshot started _ =>
      if (← store.dispatch handle.key) = some handle.dispatch then
        if started == some .unavailable || snapshot.isNone ||
            (snapshot.bind (·.localReply)).isSome then
          throw (IO.userError "realization unavailable or without an accepted decision")
        return
  else
    -- A restart may see the tombstone from an earlier interrupted visit.
    -- Only the adapter can confirm that evidence at the release itself.
    let settle ← match ← journal.read handle.key handle.dispatch with
    | .retiredUnused => pure settleUnused
    | .unrecorded => do
      verify
      match ← journal.retire handle.key handle.dispatch with
      | .unused => pure settleUnused
      | .claimed => pure none
      | .unavailable => throw (IO.userError "could not confirm retirement of the original named grant")
    | .claimed | .retiredClaimed | .unknown => pure none
    if let some release := settle then return ← release handle
  match ← (← client).retire grant with
  | .ok (.settlement (.settled _)) | .ok (.unconfirmed (some _)) => pure ()
  | _ => throw (IO.userError "unconfirmed realization retirement")

/-- Recover the full outer descriptor by exact receipt. Start only a current
dispatch. A lost completion reply can leave a terminal hold for this same
sweep to retire on a later visit. A stale unclaimed grant can first acquire
a durable unused tombstone, allowing the worker to recover its binding. -/
public def advance {id : Identity} (ledger : Ledger id)
    (transport : WorkerDispatch.ScopedTransport) (call : Hydra.GrantProposal.Call UInt64 UInt64 String)
    (assignment : Authorized.Assignment) : IO Unit :=
  advanceWith ledger ledger.verify (some transport) none call assignment

end Hydra.Controller.NamedRealizationConsumer
