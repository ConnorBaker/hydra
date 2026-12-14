import HydraWorkerServer.NamedObservationSQLite
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletion.ResourceReservedSQLite

/-! Reopen the actual named ledger after recording the same output on
different generations. Exercise loss, retirement and contradictory receipts. -/

open Hydra.Agent Hydra.Completion
open Hydra.Agent.NamedObservationSQLite
open Hydra.Store.Realization (Activity)

private def refused (what : String) (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError s!"accepted {what}")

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
    let .acquired ← journal.claim key dispatch | throw (IO.userError "claim refused")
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
  let .claimed ← journal.retire h.key h.dispatch | throw (IO.userError "retire")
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

def main (args : List String) : IO Unit := do
  let [sqlite, directory] := args | throw (IO.userError "expected SQLITE DIRECTORY")
  exercise sqlite (System.FilePath.mk directory / "history.sqlite")
  IO.println "Named observation history preserved exact successes and refused conflicting writes."
