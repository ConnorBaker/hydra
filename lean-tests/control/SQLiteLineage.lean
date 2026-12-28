import HydraEvaluation.IetsInventoryProfile
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraTestSupport.Assertions

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.TestSupport (reject)

private def rejected (action : IO α) : IO Unit :=
  reject action "a stale handle accepted a different ledger at the same path"

private def descriptor : IO String :=
  IO.ofExcept (ResourceReservation.Binding.encode ⟨"same work", #[⟨"cpu", 1⟩]⟩)

private def key : Key := ⟨10, 1⟩

private def seed (store : ReservedStore UInt64 UInt64 String D R) : IO Unit := do
  store.reserve key
  let .grant (.recorded (.granted 0)) ← store.grant key 20 ⟨1, none, ← descriptor⟩
    | throw (IO.userError "fixture did not obtain an identical dispatch")

private def checkStale (store : ReservedStore UInt64 UInt64 String D R) (decision : D) : IO Unit := do
  let some pin := store.lineage | throw (IO.userError "missing SQLite ledger identity")
  rejected pin.verify
  rejected (store.reserve ⟨11, 1⟩)
  rejected (store.grant key 21 ⟨1, some 0, ← descriptor⟩)
  rejected (store.lookupGrantReceipt key 20 ⟨1, none, ← descriptor⟩)
  rejected (store.dispatch key)
  rejected store.discover
  rejected (store.authority key)
  rejected (store.resolve key 1 0 decision)
  rejected (store.read key)
  rejected (store.release key 0)
  rejected store.held

private def checkStores (sqlite dir : System.FilePath) : IO Unit := do
  let a := dir / "first.sqlite"
  let b := dir / "second.sqlite"
  let scalar := fun db => ReservedSQLite.Retirement.openStore sqlite db "pool" 3
  let evidence := fun db => ReservedSQLite.openEvidenceStore sqlite db "pool" 3
  let scopedPool := fun db => ReservedSQLite.openScopedStore sqlite db "pool" 3 "separate"
  let named := fun db => ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 3⟩]
  for db in [a, b] do
    seed (← scalar db).pool
    seed (← evidence db)
    seed (← scopedPool db)
    seed (← named db).authority
  let unit ← scalar a
  let joint ← evidence a
  let other ← scopedPool a
  let vector ← named a
  let some dispatch ← vector.authority.dispatch key | throw (IO.userError "missing named grant")
  let saved := dir / "saved.sqlite"
  IO.FS.rename a saved
  IO.FS.rename b a
  for store in [unit.pool, other, vector.authority] do checkStale store .succeeded
  checkStale joint (.succeeded "receipt".toUTF8)
  rejected vector.capacity
  rejected (vector.winnerWhileHeld ⟨key, dispatch⟩)
  let call : GrantCall := ⟨key, 22, ⟨1, some 0, ← descriptor⟩⟩
  rejected (unit.observe call)
  rejected (unit.retire call true)
  rejected (unit.submit call)
  IO.FS.rename a b
  IO.FS.rename saved a
  for store in [unit.pool, other, vector.authority, (← scalar b).pool, (← scopedPool b), (← named b).authority] do
    unless (← store.dispatch key) == some dispatch && (← store.held) == #[(key, 0)] do
      throw (IO.userError "the failed operations changed the retained dispatch or hold")
  for store in [joint, ← evidence b] do
    unless (← store.dispatch key) == some dispatch do
      throw (IO.userError "the stale evidenced handle affected another history")

  -- Loss of one installed identity cannot be repaired by guessing a new
  -- identity at the same path. The other namespaces remain independent.
  discard <| SQLiteHistory.query sqlite a "DELETE FROM hydra_reserved_lineage;"
  rejected unit.pool.held
  rejected (scalar a)
  unless (← vector.authority.dispatch key) == some dispatch do
    throw (IO.userError "losing a scalar identity invalidated an independent named history")

private def charged (sqlite database : System.FilePath) (id : JournalAuthority.Id) (token : UInt8) :
    IO (ResourceReservation.Store × GrantCall × Descriptor) := do
  let store ← ResourceReservedSQLite.openStore sqlite database "pool" #[⟨"cpu", 1⟩]
  let profile : Profiles.Profile := ⟨"pinned", "fixture", #[], none⟩
  let work ← IO.ofExcept (Descriptor.create ⟨42, 7⟩ id.val profile.key
    (profile.binding "/bin/iets") ⟨Array.replicate 32 token⟩)
  let binding ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
  let call : GrantCall := ⟨key, token.toUInt64, ⟨4, none, binding⟩⟩
  store.authority.reserve key
  let .grant (.recorded (.granted 0)) ← store.authority.grant key call.operation call.request
    | throw (IO.userError "missing evaluator grant")
  return (store, call, work)

-- Observe the first producer's seal. During quiescence confirmation replace
-- the ledger with one whose assignment and claimant coincide but whose live
-- producer, operation, source, journal authority and input token differ.
private def checkSettlement (sqlite dir : System.FilePath) : IO Unit := do
  let db := dir / "ledger"
  let replacement := dir / "replacement"
  let saved := dir / "saved"
  let first ← JournalAuthority.SQLite.provision sqlite (dir / "journal")
  let second ← JournalAuthority.SQLite.provision sqlite (dir / "other")
  let (store, call, work) ← charged sqlite db first 11
  let (_, live, peer) ← charged sqlite replacement second 12
  let a ← SQLiteJournal.openProtected sqlite (dir / "journal") first
  let b ← SQLiteJournal.openProtected sqlite (dir / "other") second
  let .created ← a.store.begin work.attempt work.source | throw (IO.userError "first begin failed")
  let .created ← b.store.begin peer.attempt peer.source | throw (IO.userError "second begin failed")
  let .sealed ← a.store.seal work.attempt ⟨0, IetsJournal.encodeTerminal .completed⟩
    | throw (IO.userError "first seal failed")
  let route : Protected Unit first := {
    claimant := 4
    start := fun _ _ _ => throw (IO.userError "unexpected start")
    prelaunch := fun _ => throw (IO.userError "unexpected prelaunch")
    reader := ← SQLiteJournal.openReader sqlite (dir / "journal") first }
  rejected (NamedCapacity.settleSuperseded executionDecoder store (.bound route) call 0 fun proof => do
    unless proof.call = call do throw (IO.userError "wrong seal")
    IO.FS.rename db saved
    IO.FS.rename replacement db
    return true)
  let current ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 1⟩]
  let some (.recorded (.granted 0)) ← current.authority.lookupGrantReceipt key live.operation live.request
    | throw (IO.userError "fixture did not reach the replacement ledger")
  let .pending ← current.authority.read key | throw (IO.userError "another producer's seal resolved live work")
  unless (← current.authority.held) == #[(key, 0)] do throw (IO.userError "live work lost its charge")
  let .page page ← b.store.reader.readPage peer.attempt 0 1 | throw (IO.userError "missing live producer")
  unless page.terminal.isNone do throw (IO.userError "another producer sealed the live journal")
  IO.FS.rename db replacement
  IO.FS.rename saved db
  let .ok (.settled _ .committed true) ← NamedCapacity.settleSuperseded executionDecoder store (.bound route) call 0
      (fun proof => pure (decide (proof.call = call)))
    | throw (IO.userError "restoring the original ledger did not recover settlement")

def main (args : List String) : IO Unit := do
  let [sqlite, directory] := args | throw (IO.userError "expected SQLITE DIRECTORY")
  IO.FS.createDirAll directory
  let root ← IO.FS.realPath directory
  checkStores sqlite root
  checkSettlement sqlite root
  IO.println "SQLite reservations and evaluator settlement rejected replacement ledgers"
