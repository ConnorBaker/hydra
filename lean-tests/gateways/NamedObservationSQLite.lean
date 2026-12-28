import HydraWorker.WorkerDispatch
import HydraWorkerServer.Grpc
import HydraNixExecutionRecovery.Boundary
import HydraWorkerServer.NamedObservationSQLite
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved
import HydraWorkerServerLaws.Grpc
import HydraTestSupport.Assertions

/-! Reopen the actual named ledger after recording the same output on
different generations. Exercise loss, retirement and contradictory receipts. -/

open Hydra.Agent Hydra.Completion
open Hydra.Agent.NamedObservationSQLite
open Hydra.Store.Realization (Activity)
open Hydra.TestSupport (reject)

private def refused (what : String) (action : IO α) : IO Unit :=
  reject action s!"accepted {what}"

private def evidence : Control.Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/output"⟩

private def exercise (sqlite db : System.FilePath) : IO Unit := do
  let openPool := ResourceReservedSQLite.openStore sqlite db "test" #[⟨"cpu", 8⟩]
  let pool := (← openPool).authority
  let some lineage := pool.lineage | throw (IO.userError "missing lineage")
  let journal ← Recovery.openNamedSQLite sqlite db (some lineage)
  ReservationScope.openNamedSQLite sqlite db
  let scope ← ReservationScope.readNamedSQLite sqlite db
  let other := if scope.startsWith "a" then "b" else "a"
  let foreignScope := other ++ (scope.drop 1).toString
  refused "foreign startup scope" (prepare sqlite db lineage foreignScope)
  prepare sqlite db lineage scope
  let put := write sqlite db lineage scope
  let get := read sqlite db lineage scope
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"demo", #[⟨"cpu", 1⟩]⟩)
  let claimed := fun (generation : UInt64) => do
    let key : Key := ⟨9223372036854775808, generation⟩
    pool.reserve key
    let .grant (.recorded (.granted 0)) ← pool.grant key 17 ⟨19, none, descriptor⟩
      | throw (IO.userError "missing original grant")
    let some dispatch ← pool.dispatch key | throw (IO.userError "missing dispatch")
    let h : Control.DispatchHandle := ⟨key, dispatch⟩
    refused "unclaimed dispatch" (put h evidence none)
    let .acquired ← journal.claim ⟨key, dispatch⟩ | throw (IO.userError "claim refused")
    return h
  let success := fun (h : Control.DispatchHandle) => do
    let .committed ← pool.resolve h.key 19 0 .succeeded | throw (IO.userError "commit")
  let h ← claimed 0
  let row : Activity := { kind := .build, subject := "demo", closed := true }
  let rows := #[row, { row with closed := false }, row]
  let some encoded := NamedObservation.encode scope h evidence (some rows)
    | throw (IO.userError "could not encode observation")
  let replay := NamedObservation.readUsing (fun _ _ => pure (some encoded))
  refused "replayed bytes from another scope" (replay foreignScope h)
  refused "replayed bytes from another claimant" (replay scope { h with dispatch.claimant := 20 })
  let failedLookup := NamedObservation.readUsing (fun _ _ => throw (IO.userError "lookup failed"))
  let .error error ← (failedLookup scope h).toBaseIO | throw (IO.userError "ignored lookup failure")
  unless error.toString == "lookup failed" do throw error
  refused "other scope" (write sqlite db lineage foreignScope h evidence (some rows))
  refused "changed descriptor" (put { h with dispatch.descriptor := "other" } evidence none)
  put h evidence (some rows)
  put h evidence (some rows)
  refused "changed result" (put h { evidence with outputPath := "/nix/store/other" } (some rows))
  refused "lost trace" (put h evidence none)
  refused "pending decision" (get h)
  success h
  let .claimed ← journal.retire h | throw (IO.userError "retire")
  unless ← pool.release h.key 0 do throw (IO.userError "release")
  let some reopened := (← openPool).authority.lineage | throw (IO.userError "restart")
  let some (stored, some events) ← read sqlite db reopened scope h | throw (IO.userError "missing trace")
  unless stored = evidence ∧ events.map (·.closed) = #[true, false, true] do
    throw (IO.userError "lost evidence, order or repetition")
  refused "changed claimant" (get { h with dispatch.claimant := 20 })
  let empty ← claimed 1
  put empty evidence (some #[])
  success empty
  let some (_, some #[]) ← get empty | throw (IO.userError "lost observed empty trace")
  let omitted ← claimed 2
  put omitted evidence (some (Array.replicate 4097 row))
  success omitted
  let some (_, none) ← get omitted | throw (IO.userError "oversized trace lost the result")
  let missed ← claimed 3
  success missed
  let .none ← get missed | throw (IO.userError "invented result")
  refused "late first write" (put missed evidence none)
  let failed ← claimed 4
  put failed evidence none
  let .committed ← pool.resolve failed.key 19 0 .failed | throw (IO.userError "failed decision")
  refused "failed decision" (get failed)
  discard <| SQLiteHistory.query sqlite db
    "UPDATE hydra_resource_worker_observations SET reply = X'01' WHERE generation = '0';"
  refused "malformed reply" (get h)
  discard <| SQLiteHistory.query sqlite db "DROP TABLE hydra_resource_worker_observations;"
  refused "missing observation table" (get missed)

-- A fresh worker can recover the result of the exact retired winner.
-- The fixture writes protected terminal reports. No Nix tool may execute.
private def managed (sqlite directory : System.FilePath) : IO Unit := do
  let db := directory / "managed.sqlite"
  let pool := (← ResourceReservedSQLite.openStore sqlite db "managed" #[⟨"cpu", 2⟩]).authority
  let some lineage := pool.lineage | throw (IO.userError "missing lineage")
  ReservationScope.openNamedSQLite sqlite db
  let scope ← ReservationScope.readNamedSQLite sqlite db
  let journal ← Recovery.openNamedSQLite sqlite db (some lineage)
  let some claims := journal.managed | throw (IO.userError "missing managed launch authority")
  let boundary ← ExecutionBoundary.Boundary.openNew (directory / "managed")
  boundary.pinLedger pool.lineage
  let key : Key := ⟨1, 0⟩
  pool.reserve key
  let inner ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"builder", evidence.derivationPath, "out", some evidence.outputPath, some "/nix/store",
      some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", 1⟩]⟩)
  let report := Lean.Json.mkObj [
    ("protectedOutput", .bool true),
    ("work", .mkObj [("originStore", .str "local"), ("targetStore", .str "local"),
      ("storeDir", .str "/nix/store"), ("derivationPath", .str evidence.derivationPath),
      ("output", .str "out"), ("expectedPath", .str evidence.outputPath)]),
    ("derivation", .str r#"{"version":4,"derivations":{"demo.drv":{"version":4,"system":"fixture","outputs":{"out":{"path":"output"}},"inputs":{"drvs":{},"srcs":[]}}}}"#),
    ("report", .str r#"[{"drvPath":"/nix/store/demo.drv","outputs":{"out":"/nix/store/output"}}]"#)]
  let issue (op : UInt64) expected : IO Control.DispatchHandle := do
    let .grant (.recorded (.granted _)) ← pool.grant key op ⟨19, expected, descriptor⟩
      | throw (IO.userError "missing grant")
    let some dispatch ← pool.dispatch key | throw (IO.userError "missing dispatch")
    let binding : Hydra.Agent.Control.DispatchHandle := ⟨key, dispatch⟩
    let .acquired ← claims.claim ⟨key, dispatch⟩ (boundary.identity binding)
      | throw (IO.userError "claim refused")
    let some () ← boundary.runRetaining binding (pure ((), some report.compress))
      | throw (IO.userError "missing terminal report")
    return ⟨key, dispatch⟩
  let quiet (h : Control.DispatchHandle) := do
    let .claimed ← journal.retire ⟨key, h.dispatch⟩ | throw (IO.userError "missing retirement")
    let some proof ← boundary.retire ⟨key, h.dispatch⟩ | throw (IO.userError "not joined")
    unless ← claims.recordQuiet ⟨key, h.dispatch⟩ proof do throw (IO.userError "missing evidence")
  let old ← issue 7 none
  let won ← issue 8 (some old.dispatch.assignment)
  quiet old
  unless ← pool.release key old.dispatch.assignment do throw (IO.userError "old hold")
  let .committed ← pool.resolve key 19 won.dispatch.assignment .succeeded
    | throw (IO.userError "missing success")
  let unused := directory / "must-not-execute"
  let client : Hydra.Store.Nix.Client := ⟨unused, "local"⟩
  let reopenWith (source : Recovery.Journal UInt64 UInt64 String) := do
    let adapter ← NixExecutionBoundary.openExecution
      ⟨directory / "managed", unused, unused, unused, .sqliteNamed sqlite db⟩
      (fun encoded => do
        unless encoded == descriptor do throw (IO.userError "wrong descriptor")
        return ⟨client, client, "/nix/store",
          ⟨evidence.derivationPath, #[("out", some evidence.outputPath)]⟩, "out"⟩) true
    ExecutionAuthority.openManagedWorker pool source adapter
  let reopen := reopenWith journal
  let winner := ResourceReservedSQLite.successfulDispatch sqlite db lineage
  let miss := fun worker pin h => do
    let .observation none ← Grpc.managedControl worker winner pin ⟨h, .observe⟩
      | throw (IO.userError "unexpected historical result")
  let hit := fun worker => do
    let .observation (some ⟨.quiescent, some (.ok ev)⟩) ←
      Grpc.managedControl worker winner scope ⟨won, .observe⟩
      | throw (IO.userError "lost retired result")
    unless ev = evidence do throw (IO.userError "changed result")
    unless (← worker.observe won).isNone do throw (IO.userError "installed live binding")
    let .unknown ← worker.settle won | throw (IO.userError "observer authorized settlement")
  let worker ← reopen
  miss worker scope won
  -- Binding before retirement preserves a different ordinary cache phase.
  let bound ← reopen
  let .bound ← bound.bind won | throw (IO.userError "missing active binding")
  quiet won
  let noLookup := fun _ _ => throw (IO.userError "live hit consulted historical winner")
  let .observation (some ⟨.active, some (.ok active)⟩) ←
    Grpc.managedControl bound noLookup scope ⟨won, .observe⟩
    | throw (IO.userError "lost ordinary active observation")
  unless active = evidence do throw (IO.userError "changed active evidence")
  hit worker
  unless ← pool.release key won.dispatch.assignment do throw (IO.userError "reader took hold")
  let replacement ← reopen
  hit replacement
  -- Alter one returned permission without modifying the SQLite history.
  let changeRead (atRead : Nat) (change : Recovery.ManagedPermission → Recovery.ManagedPermission)
      (expectHit : Bool) := do
    let reads ← IO.mkRef (0 : Nat)
    let altered := { claims with read := fun h => do
      unless h == ⟨key, won.dispatch⟩ do throw (IO.userError "wrong claim target")
      let some p ← claims.read h | throw (IO.userError "lost retired claim")
      unless p.quiescence.isSome do throw (IO.userError "lost retained reference")
      let n ← reads.modifyGet fun n => (n + 1, n + 1)
      return some (if n == atRead then change p else p) }
    let fresh ← reopenWith { journal with managed := some altered }
    if expectHit then hit fresh else miss fresh scope won
    unless (← reads.get) == atRead do throw (IO.userError "unexpected claim read count")
  changeRead 1 (fun p => { p with quiescence := none }) false
  changeRead 2 (fun p => { p with quiescence := none }) true
  changeRead 2 (fun p => { p with identity.boundary := "other" }) false
  miss replacement scope old
  miss replacement scope { won with dispatch.operation := 7 }
  miss replacement scope { won with dispatch.descriptor := "other" }
  let other := (if scope.startsWith "a" then "b" else "a") ++ (scope.drop 1).toString
  miss replacement other won
  miss replacement "" won
  let .bound ← replacement.bind won | throw (IO.userError "could not recover live binding")
  let .observation (some ⟨.quiescent, some (.ok ev)⟩) ←
    Grpc.managedControl replacement noLookup scope ⟨won, .observe⟩
    | throw (IO.userError "lost live hit")
  unless ev = evidence do throw (IO.userError "changed live hit")

  -- Admit without publishing a join yet. The terminal decision does not
  -- allow a charge to disappear before the exact receipt and release.
  let next := { key with generation := key.generation + 1 }
  pool.reserve next
  let .grant (.recorded (.granted 0)) ← pool.grant next 9 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing retirement grant")
  let some grant ← Hydra.Controller.WorkerDispatch.current pool next
    | throw (IO.userError "missing retirement dispatch")
  let dispatch := grant.handle.dispatch
  let binding : Hydra.Agent.Control.DispatchHandle := ⟨next, dispatch⟩
  let identity := boundary.identity binding
  let .acquired ← claims.claim ⟨next, dispatch⟩ identity | throw (IO.userError "claim refused")
  let retiring := (← reopen).withTerminalJoinedFailure 19
  let controller : Hydra.Controller.WorkerDispatch.Client := {
    send := fun h cmd => do
      let reply ← (Grpc.managedControl retiring noLookup scope ⟨h, cmd⟩).toBaseIO
      return reply.mapError Control.Failure.unobserved }
  let check := fun quiet held => do
    let .retiredClaimed ← journal.read ⟨next, dispatch⟩ | throw (IO.userError "claim still open")
    let some permission ← claims.read ⟨next, dispatch⟩ | throw (IO.userError "missing managed claim")
    unless permission.identity == identity && permission.quiescence == quiet &&
        (← pool.held).contains (next, dispatch.assignment) == held do
      throw (IO.userError "wrong retirement cut")
  let wait := do
    let .ok (.unconfirmed (some .active)) ← controller.retire grant
      | throw (IO.userError "confirmed without durable quiescence")
    check none true
  let some () ← boundary.runRetaining binding (do
      let .committed ← pool.resolve next 19 dispatch.assignment .succeeded
        | throw (IO.userError "missing terminal decision")
      wait
      return ((), some report.compress))
    | throw (IO.userError "missing joined report")
  let execute := fun statement => discard <| SQLiteHistory.query sqlite db statement
  execute "CREATE TRIGGER defer_quiet BEFORE UPDATE OF quiet_evidence
    ON hydra_resource_worker_executions BEGIN SELECT RAISE(IGNORE); END;"
  wait
  execute "DROP TRIGGER defer_quiet;
    CREATE TRIGGER defer_release BEFORE UPDATE OF slot_held
    ON hydra_resource_reserved_grants BEGIN SELECT RAISE(IGNORE); END;"
  let .error (.command .settle (.unobserved _)) ← controller.retire grant
    | throw (IO.userError "acknowledged suppressed settlement")
  let joined := some "whole-action-joined"
  check joined true
  execute "DROP TRIGGER defer_release;"
  for fresh in [true, false] do
    let .ok (.settlement (.settled released)) ← controller.retire grant
      | throw (IO.userError "unconfirmed settlement")
    unless released == fresh do throw (IO.userError "wrong release receipt")
    check joined false
  let .refused ← claims.claim ⟨next, dispatch⟩ identity | throw (IO.userError "reopened a launch")

  -- Fence a consumed permission before admission, then try the delayed handoff.
  let late := { next with generation := next.generation + 1 }
  pool.reserve late
  let .grant (.recorded (.granted 0)) ← pool.grant late 10 ⟨19, none, descriptor⟩
    | throw (IO.userError "missing delayed grant")
  let some grant ← Hydra.Controller.WorkerDispatch.current pool late
    | throw (IO.userError "missing delayed dispatch")
  let binding : Hydra.Agent.Control.DispatchHandle := ⟨late, grant.handle.dispatch⟩
  let .acquired ← claims.claim ⟨late, grant.handle.dispatch⟩ (boundary.identity binding)
    | throw (IO.userError "delayed claim refused")
  let .committed ← pool.resolve late 19 0 .failed | throw (IO.userError "missing decision")
  let .ok (.settlement (.settled true)) ← controller.retire grant
    | throw (IO.userError "missing prevention settlement")
  let some claim ← claims.read ⟨late, grant.handle.dispatch⟩ | throw (IO.userError "lost claim")
  unless claim.identity == boundary.identity binding &&
      claim.quiescence == some "prevented-before-launch" && (← pool.held).isEmpty do
    throw (IO.userError "missing prevention evidence")
  let .none ← boundary.run binding (pure ()) | throw (IO.userError "admitted after prevention")

def main (args : List String) : IO Unit := do
  let [sqlite, directory] := args | throw (IO.userError "expected SQLITE DIRECTORY")
  exercise sqlite (System.FilePath.mk directory / "history.sqlite")
  managed sqlite directory
  IO.println "Named observation history preserved exact successes and refused conflicting writes."
