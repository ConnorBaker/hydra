import HydraWorkerRecoverySQLite.Recovery
import HydraNixExecution.NixExecutionBoundary
import HydraNixExecution.LaunchDescriptor
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History

/-! Exercise the real named journal, protected occurrence records and Nix
failure reader. The fixture supplies retained command records in place of
a system manager and cuts logical resolution before and after commit. -/

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Completion
open Lean (Json toJson)

private def require (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def record (output : String) (exitCode : Nat)
    (expectedPath := "/nix/store/expected") (origin := "local") : String :=
  (Json.mkObj [
    ("version", toJson 1), ("exitCode", toJson exitCode),
    ("work", Json.mkObj [
      ("originStore", toJson origin), ("targetStore", toJson "local"),
      ("storeDir", toJson "/nix/store"), ("derivationPath", toJson "/nix/store/selected.drv"),
      ("output", toJson output), ("expectedPath", toJson expectedPath)])]).compress

private def exercise (sqlite db : System.FilePath) (terminal : Bool)
    (retained : Option String) (valid : Bool) (priorRevoke := false) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite db "build" #[⟨"cpu", 1⟩]
  let launches ← Recovery.openNamedSQLite sqlite db
  let directory := db.addExtension "boundary"
  let boundary ← ExecutionBoundary.Boundary.openNew directory
  let key : Key := ⟨9223372036854775808, 0⟩
  let work ← IO.ofExcept (LaunchDescriptor.encode {
    profile := "builder", derivationPath := "/nix/store/selected.drv", outputName := "out"
    outputPath := some "/nix/store/expected", storeDir := some "/nix/store"
    originStore := some "local", targetStore := some "local" })
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work, #[⟨"cpu", 1⟩]⟩)
  store.authority.reserve key
  let .grant (.recorded (.granted 0)) ← store.authority.grant key 7 ⟨2, none, descriptor⟩
    | throw (IO.userError "missing original grant")
  let some dispatch ← store.authority.dispatch key | throw (IO.userError "missing dispatch")
  let handle : Control.DispatchHandle := ⟨key, dispatch⟩
  let selection : NixSelection := ⟨⟨sqlite, "local"⟩, ⟨sqlite, "local"⟩, "/nix/store",
    ⟨"/nix/store/selected.drv", #[("out", some "/nix/store/expected")]⟩, "out"⟩
  let adapter := fun path => NixExecutionBoundary.openExecution
    ⟨directory, sqlite, sqlite, sqlite, .sqliteNamed sqlite path⟩ fun encoded => do
      let (inner, _) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret encoded)
      let some matched := LaunchDescriptor.resolve (fun _ => some selection) inner
        | throw (IO.userError "different selected work")
      return matched
  let execution ← adapter db
  let worker ← openManagedWorker store.authority launches { execution with
    execute := fun _ _ => throw (IO.userError "local executor reply unavailable") }
  let worker := if terminal then worker.withTerminalJoinedFailure 2 else worker
  let .bound ← worker.bind handle | throw (IO.userError "bind")
  let .started ← worker.start handle | throw (IO.userError "start")
  let mut failed := false
  for _ in [:500] do
    let some observation ← worker.observe handle | throw (IO.userError "missing observation")
    if let some (.error _) := observation.reply then
      failed := true
      break
    IO.sleep 5
  require failed "missing local action error"
  let check (expected : String) : IO Unit := do
    let state ← SQLiteHistory.query sqlite db "
      SELECT state, slot_held FROM hydra_resource_reserved_requests
        JOIN hydra_resource_reserved_grants USING(request_id, generation);"
    require (state == expected) s!"expected {expected}, got {state}"
  let (_, #[(_, .ok .busy)]) ← worker.reconcileManagedPage none 1
    | throw (IO.userError "local reply classified as a joined failure")
  check "pending|1"
  let some () ← boundary.runRetaining ⟨key, dispatch⟩ (pure ((), retained))
    | throw (IO.userError "could not retain fixture record")
  if !terminal || !valid then
    if valid then
      let (_, #[(_, .ok (.settled true))]) ← worker.reconcileManagedPage none 1
        | throw (IO.userError "default policy did not retire a joined failure")
      check "pending|0"
    else
      -- A nonmatching record leaves the same current claim available
      -- for another inspection, even after a cold worker takes over.
      for _ in [:2] do
        let cold ← openManagedWorker store.authority launches (← adapter db)
        let (some cursor, #[(seen, .ok .busy)]) ←
          (cold.withTerminalJoinedFailure 2).reconcileManagedPage none 1
          | throw (IO.userError "expected a busy page for inconclusive evidence")
        require (seen == handle && cursor.key == key && cursor.assignment == dispatch.assignment)
          "the pending assignment changed"
        check "pending|1"
    return
  if !priorRevoke then
    -- The same grant and even the same physical claim can be recorded in
    -- another history. Neither the executor nor a cold worker may use it.
    let other := db.addExtension "other"
    let peer ← ResourceReservedSQLite.openStore sqlite other "build" #[⟨"cpu", 1⟩]
    let journal ← Recovery.openNamedSQLite sqlite other
    peer.authority.reserve key
    let .grant (.recorded (.granted 0)) ← peer.authority.grant key 7 ⟨2, none, descriptor⟩
      | throw (IO.userError "missing peer grant")
    let some managed := journal.managed | throw (IO.userError "missing peer launch authority")
    let .acquired ← managed.claim key dispatch (execution.identity handle)
      | throw (IO.userError "missing peer claim")
    let otherExecution ← adapter other
    let .error failure ← (openManagedWorker peer.authority journal otherExecution).toBaseIO
      | throw (IO.userError "new ledger reused a completed execution")
    unless failure.toString.contains "execution boundary belongs to another ledger" do throw failure
    let some recover := otherExecution.recoverJoinedFailure | throw (IO.userError "missing replay")
    require (!(← (recover (otherExecution.identity handle) handle).toBaseIO).isOk)
      "unbound adapter recovered another ledger’s failure"
    let .pending ← peer.authority.read key | throw (IO.userError "peer decision changed")
    require ((← peer.authority.held).contains (key, 0)) "peer charge released"
    let origin := launches.lineage.map fun l => (l.domain, l.identity)
    let reader : NixExecutionBoundary.LaunchLedger := .sqliteNamed sqlite db
    let .some _ ← reader.readClaim handle origin | throw (IO.userError "missing original claim")
    let swapped : NixExecutionBoundary.LaunchLedger := .sqliteNamed sqlite other
    require (!(← (swapped.readClaim handle origin).toBaseIO).isOk) "detached claim crossed ledgers"
    require ((← swapped.readClaim handle (journal.lineage.map fun l => (l.domain, l.identity))).isSome)
      "comparison ledger did not contain the matching claim"
    let marker := directory / "ledger.json"
    let retainedMarker ← IO.FS.readBinFile marker
    IO.FS.removeFile marker
    require (!(← (execution.quiesce (execution.identity handle) handle).toBaseIO).isOk)
      "live worker reused a result after losing its ledger binding"
    require (!(← (openManagedWorker peer.authority journal (← adapter other)).toBaseIO).isOk)
      "a fresh worker adopted unowned completed work"
    IO.FS.writeBinFile marker retainedMarker
    discard <| openManagedWorker store.authority launches (← adapter db)
  let calls ← IO.mkRef (0 : Nat)
  let cut : ReservedStore := { store.authority with
    resolve := fun k claimant assignment decision => do
      require (k == key && claimant == 2 && assignment == 0 && decision == .failed)
        "wrong occurrence or decision"
      calls.modify (· + 1)
      if (← calls.get) == 1 then throw (IO.userError "cut before commit")
      let .committed ← store.authority.resolve k claimant assignment decision
        | throw (IO.userError "failure did not commit")
      throw (IO.userError "cut after commit") }
  let allowQuiet ← IO.mkRef priorRevoke
  let reopen (claimant : UInt64) : IO (Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle) := do
    let current ← openManagedWorker cut launches { execution with
      quiesce := fun identity exact => do
        unless ← allowQuiet.get do return none
        execution.quiesce identity exact }
    return current.withTerminalJoinedFailure claimant
  let wrong ← reopen 3
  let (_, #[(_, .ok .unknown)]) ← wrong.reconcileManagedPage none 1
    | throw (IO.userError "another claimant processed the failure")
  require ((← calls.get) == 0) "unauthorized resolution"
  if priorRevoke then
    -- An independent retirement cannot lose the decision's wake.
    discard <| worker.revoke handle
    let some .quiescent ← worker.confirmQuiescence handle | throw (IO.userError "join missing")
    let .busy ← worker.settle handle | throw (IO.userError "premature settlement")
    check "pending|1"
  for expected in ["pending|1", "failed|1"] do
    let current ← reopen 2
    let (_, #[(_, .error _)]) ← current.reconcileManagedPage none 1
      | throw (IO.userError "missing uncertain decision")
    check expected
  unless priorRevoke do
    -- Even a terminal decision cannot settle without confirmed quiescence.
    let waiting ← reopen 2
    let (_, #[(_, .ok .busy)]) ← waiting.reconcileManagedPage none 1
      | throw (IO.userError "settled without whole-attempt evidence")
    check "failed|1"
    allowQuiet.set true
  let current ← reopen 2
  let (_, #[(_, .ok (.settled true))]) ← current.reconcileManagedPage none 1
    | throw (IO.userError "cold recovery did not settle the exact failure")
  require ((← calls.get) == 2) "repeated a committed decision"
  check "failed|0"
  -- Fencing a never-consumed grant needs no command result.
  let next : Key := ⟨key.request + 1, 0⟩
  store.authority.reserve next
  let .grant (.recorded (.granted 0)) ← store.authority.grant next 8 ⟨2, none, descriptor⟩
    | throw (IO.userError "charge was not reusable")
  let some nextDispatch ← store.authority.dispatch next | throw (IO.userError "next dispatch")
  let unused : Control.DispatchHandle := ⟨next, nextDispatch⟩
  let .bound ← current.bind unused | throw (IO.userError "unused bind")
  let some .quiescent ← current.revoke unused | throw (IO.userError "unused revoke")
  let .settled true ← current.settle unused | throw (IO.userError "unused hold remained charged")

def main (args : List String) : IO Unit := do
  let [sqlite, path] := args | throw (IO.userError "expected SQLITE DATABASE")
  let db := System.FilePath.mk path
  exercise sqlite db true (some (record "out" 1)) true
  exercise sqlite (db.addExtension "revoked") true (some (record "out" 1)) true true
  exercise sqlite (db.addExtension "default") false (some (record "out" 1)) true
  exercise sqlite (db.addExtension "wrong") true (some (record "dev" 1)) false
  exercise sqlite (db.addExtension "path") true (some (record "out" 1 "/nix/store/other")) false
  exercise sqlite (db.addExtension "origin") true (some (record "out" 1 (origin := "daemon"))) false
  exercise sqlite (db.addExtension "overflow") true (some (record "out" UInt32.size)) false
  exercise sqlite (db.addExtension "zero") true (some (record "out" 0)) false
  exercise sqlite (db.addExtension "missing") true none false
  IO.println "Named managed decisions require exact retained joined failure and explicit policy"
