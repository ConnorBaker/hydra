import HydraAdmissionSQLite.SharedRealization
import HydraExecutionLaws.SharedAdmission
import HydraCompletionSQLite.Reserved
import HydraWorkerRecoverySQLite.Recovery
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Store
import HydraWeb.Jobsets.SharedResult
import HydraWeb.Jobsets.SQLiteMode

open Hydra.Completion
open Hydra.Controller.SharedRealization

private structure Fixture where
  lean : String
  file : String
  sqlite : System.FilePath
  directory : System.FilePath

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def Fixture.pool (fixture : Fixture) : IO Pool :=
  openSQLite fixture.sqlite (fixture.directory / "gateway.sqlite") "realization" 1

private def Fixture.launch (fixture : Fixture) (mode : String) :
    IO (IO.Process.Child {stdin := .null}) :=
  IO.Process.spawn {
    cmd := fixture.lean
    stdin := .null
    args := #["--run", fixture.file, mode, fixture.lean, fixture.file,
      fixture.sqlite.toString, fixture.directory.toString]
  }

private def Fixture.waitFor (fixture : Fixture) (marker : String) : IO Unit := do
  for _ in [:300] do
    if ← (fixture.directory / marker).pathExists then return
    IO.sleep 20
  throw (IO.userError s!"timed out waiting for {marker}")

private def Fixture.check (fixture : Fixture) (mode : String) : IO Unit := do
  let child ← fixture.launch mode
  expect ((← child.wait) == 0) s!"{mode} failed in a separate controller process"

private def Fixture.exercise (fixture : Fixture) : IO Unit := do
  discard <| fixture.pool
  let first ← fixture.launch "hold"
  try
    fixture.waitFor "acquired"
    fixture.check "compete"
  finally
    IO.FS.writeFile (fixture.directory / "finish") "finish"
  expect ((← first.wait) == 0) "original owner could not settle the successful call"
  fixture.check "after-release"
  fixture.check "lose-observation"
  fixture.check "after-restart"
  fixture.check "exact-history"

private def first : Key := ⟨0, 0⟩
private def second : Key := ⟨1, 0⟩
private def third : Key := ⟨2, 0⟩
private def fourth : Key := ⟨3, 0⟩

-- Supply two possible closed groups for one real lease. The pool knows
-- the execution grant, but cannot identify the subscriber's owner.
private def withdrawal (lease : Hydra.Web.Jobsets.SharedResult.Lease) (descriptor : String) :
    IO Unit := do
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨first, 0, ⟨0, none, descriptor⟩⟩
  let observed := (lease.key, lease.dispatch)
  let earlier : Hydra.SharedAdmission.Subscriber Bool Nat := ⟨second, false, 7⟩
  let later : Key := ⟨second.request, second.generation + 1⟩
  for owner in [false, true] do
    let member : Hydra.SharedAdmission.Subscriber Bool Nat := ⟨later, owner, 7⟩
    let some group := Hydra.SharedAdmission.Ledger.register call [(earlier, call), (member, call)]
      | throw (IO.userError "failed to register the closed group")
    expect (observed == group.binding) "the lease did not match the original grant"
    let retry := (group.withdraw second false).withdraw second false
    let receipts := [(second, 7), (later, 8)]
    expect (retry.interrupt receipts observed true .active == .active)
      "a retry or a receipt for another generation removed a live sibling"
    let current := retry.withdraw later false
    let test := current.interrupt receipts observed true
    if owner then
      expect (test .pending == .pending && test .active == .active)
        "another owner or occurrence withdrew the live reason"
      expect (current.interrupt [(later, 7)] observed true .active == .stopping)
        "the accepted occurrence did not discharge its own reason"
    else
      expect (test .pending == .quiescent && test .active == .stopping)
        "withdrawal confused a pending permission with active use"
      expect (current.interrupt [] observed false .active == .active)
        "withdrawal supplied interruption permission"
      let other := (lease.key, {lease.dispatch with assignment := lease.dispatch.assignment + 1})
      expect (current.interrupt [] other true .active == .active)
        "a different assignment borrowed the original interruption"

private def Fixture.exactHistory (fixture : Fixture) : IO Unit := do
  let database := fixture.directory / "evidence.sqlite"
  let drv := "/nix/store/selected.drv"
  let path := "/nix/store/actual"
  let tools : Hydra.Web.Jobsets.Tools := ⟨"unused", "/unused", "/unused", "evaluator", "/nix/store"⟩
  let work : Hydra.Web.Jobsets.Admission := ⟨⟨1, "jobs.nix", #[]⟩, ⟨["job"], "out"⟩,
    ⟨drv, #[("out", none)]⟩⟩
  let graph : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[("selected.drv", ⟨"fixture", #[("out", .deferred)], #[], #[]⟩)]⟩
  let built ← IO.ofExcept <| Hydra.Store.Realization.observeBuild
    ⟨tools.nixStore, "actual worker store"⟩ tools.storeDir graph drv
    r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/actual"}}]"#
  let runtime := { tools.runtime with dispatch := fun _ _ => pure (.ok built), workerName := fun _ => some "original worker" }
  let .ok observed ← runtime.observeBundle work | throw (IO.userError "fixture output was not checked")
  let description := Hydra.Web.Jobsets.Publication.describe tools.store 7 work
  let pool ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let .acquired lease ← pool.acquire first description.encode | throw (IO.userError "could not acquire observed grant")
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite database "direct evidence" 1
  let held := #[(first, lease.dispatch.assignment)]
  expect ((← authority.held) == held) "the original reservation was missing"
  withdrawal lease description.encode
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover pool first description) &&
    (← authority.held) == held) "withdrawal supplied terminal evidence or released the hold"
  let admin := fun (statement : String) => discard <| IO.Process.run {
    cmd := fixture.sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", database.toString, statement] }
  -- The call finished. Its terminal write commits before the release transaction.
  admin "CREATE TRIGGER suppress BEFORE UPDATE OF slot_held ON hydra_reserved_evidenced_grants
         WHEN OLD.slot_held = 1 AND NEW.slot_held = 0 BEGIN SELECT RAISE(IGNORE); END;"
  let .error _ ← (Hydra.Web.Jobsets.SharedResult.complete lease tools.store 7 work observed).toBaseIO
    | throw (IO.userError "a suppressed release acknowledged completion")
  let interrupted ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let (.terminal .succeeded, some _) ← Hydra.Web.Jobsets.SharedResult.observe interrupted first description
    | throw (IO.userError "suppression erased the historical result")
  let .error _ ← (Hydra.Web.Jobsets.SharedResult.recover interrupted first description).toBaseIO
    | throw (IO.userError "a suppressed release acknowledged recovery")
  expect ((← authority.held) == held) "the failed release changed the exact charge"
  let .full ← interrupted.acquire fourth "unrelated"
    | throw (IO.userError "another operation consumed the unreleased slot")
  admin "DROP TRIGGER suppress;"
  let reopened ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let (.terminal .succeeded, some result) ← Hydra.Web.Jobsets.SharedResult.observe reopened first description
    | throw (IO.userError "the exact historical result was not observed")
  expect (result.path == path && result.worker == some "original worker") "the recovered result lost historical identity"
  expect (← Hydra.Web.Jobsets.SharedResult.recover reopened first description) "the terminal receipt could not settle replay"
  expect ((← authority.held).isEmpty && !(← authority.release first lease.dispatch.assignment))
    "a recovered release left a charge or repeated a fresh change"
  expect (← Hydra.Web.Jobsets.SharedResult.recover reopened first description)
    "an already released dispatch could not replay"
  let (_, wrong) ← Hydra.Web.Jobsets.SharedResult.observe reopened first { description with ordinal := 8 }
  expect wrong.isNone "a different report ordinal recovered the grant's observation"
  let .terminal (.succeeded bytes) ← reopened.read first | throw (IO.userError "missing original evidence")
  -- A replacement has the same pool name, grant and assignment. The old
  -- handle must recheck its lineage inside the settlement transaction.
  let rivalFile := fixture.directory / "rival.sqlite"
  let rival ← openEvidenceSQLite fixture.sqlite rivalFile "direct evidence" 1
  let .acquired rivalLease ← rival.acquire first description.encode
    | throw (IO.userError "the independent ledger did not issue a grant")
  expect (rivalLease.dispatch == lease.dispatch) "the rival dispatch must match exactly"
  let original := fixture.directory / "original.sqlite"
  IO.FS.rename database original
  IO.FS.rename rivalFile database
  try
    let .error _ ← (authority.release first lease.dispatch.assignment).toBaseIO
      | throw (IO.userError "a stale handle released the replacement ledger's charge")
  finally
    IO.FS.rename database rivalFile
    IO.FS.rename original database
  let otherStore ← ReservedSQLite.openEvidenceStore fixture.sqlite rivalFile "direct evidence" 1
  expect ((← otherStore.held) == held) "the replacement ledger lost its independent hold"
  let (.pending, none) ← Hydra.Web.Jobsets.SharedResult.observe rival first description
    | throw (IO.userError "a matching dispatch inherited the original receipt")
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover rival first description))
    "a competing history recovered without its own terminal decision"
  -- The low-level decision writer can copy bytes under a coincident grant.
  -- The receipt itself does not authenticate the ledger that produced it.
  let .committed ← otherStore.resolve first 0 rivalLease.dispatch.assignment (.succeeded bytes)
    | throw (IO.userError "could not inject the copied receipt through the low-level port")
  let (.terminal .succeeded, some copied) ← Hydra.Web.Jobsets.SharedResult.observe rival first description
    | throw (IO.userError "expected the same binding under the independent history")
  expect (copied.path == result.path && copied.worker == result.worker)
    "a coincident binding failed to reproduce the historical display"
  let next : Key := ⟨first.request, first.generation + 1⟩
  let .acquired other ← reopened.acquire next description.encode | throw (IO.userError "could not acquire next generation")
  expect (!(← authority.release first lease.dispatch.assignment) &&
    (← authority.held) == #[(next, other.dispatch.assignment)])
    "replaying the prior settlement changed the new generation"
  expect (← other.complete (.succeeded bytes)) "fixture could not substitute an original receipt using the low-level port"
  let (status, foreign) ← Hydra.Web.Jobsets.SharedResult.observe reopened next description
  expect (status == .terminal .succeeded && foreign.isNone) "another generation acquired the original path and worker"
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover reopened next description)) "a foreign receipt justified release"

  let legacy := fixture.directory / "legacy-shared.sqlite"
  discard <| Hydra.Controller.SQLiteJobsetRunRegistry.openRegistry fixture.sqlite legacy
  discard <| Hydra.Controller.SQLiteRealizationRegistration.openRegistration fixture.sqlite legacy 0 20
  discard <| Hydra.Completion.SQLite.openGuardedStore fixture.sqlite legacy
  let mode := Hydra.Web.Jobsets.SQLiteMode.bind fixture.sqlite legacy
  mode .shared
  let .error _ ← (mode (.sharedResult (Hydra.Web.Jobsets.SharedResult.binding tools))).toBaseIO
    | throw (IO.userError "an old status-only registry accepted reinterpretation")
  mode .shared

-- The SQLite wrapper replaces the database after pool setup and before
-- launch activation. Both histories have the same pool name and quota.
private def replaced (sqlite wrapper directory : System.FilePath) (evidence : Bool) : IO Unit := do
  let live := directory / "live"
  let other := directory / "replacement"
  if evidence then
    discard <| ReservedSQLite.openEvidenceStore sqlite other "fixture" 1
    let .error _ ← (openEvidenceSQLite wrapper live "fixture" 1).toBaseIO
      | throw (IO.userError "the evidence pool accepted a different launch ledger")
  else
    discard <| ReservedSQLite.openStore sqlite other "fixture" 1
    let .error _ ← (openSQLite wrapper live "fixture" 1).toBaseIO
      | throw (IO.userError "the status pool accepted a different launch ledger")
  expect ((← (directory / "original").pathExists) && !(← other.pathExists))
    "the SQLite fixture missed the database replacement"
  let enabled := if evidence then Hydra.Agent.Recovery.isEvidenceEnabledSQLite
    else Hydra.Agent.Recovery.isEnabledSQLite
  expect (!(← enabled sqlite live)) "the replacement ledger activated launch tracking"

def main (args : List String) : IO Unit := do
  if let ["replace", kind, sqlite, wrapper, directory] := args then
    match kind with
    | "status" => return ← replaced sqlite wrapper directory false
    | "evidence" => return ← replaced sqlite wrapper directory true
    | _ => throw (IO.userError "expected status or evidence")
  let [mode, lean, file, sqlite, directory] := args
    | throw (IO.userError "expected mode, pinned Lean, this file, pinned SQLite, and a scratch directory")
  let fixture : Fixture := ⟨lean, file, sqlite, directory⟩
  if mode == "exercise" then return ← fixture.exercise
  if mode == "exact-history" then return ← fixture.exactHistory
  let pool ← fixture.pool
  match mode with
  | "hold" =>
    let .acquired lease ← pool.acquire first "first admitted realization"
      | throw (IO.userError "first worker did not get the slot")
    IO.FS.writeFile (fixture.directory / "acquired") "acquired"
    fixture.waitFor "finish"
    expect (← lease.complete .succeeded) "first worker did not settle"
  | "compete" =>
    let .alreadyAccounted ← pool.acquire first "first admitted realization"
      | throw (IO.userError "replaying a granted operation returned a second launch permit")
    let .error _ ← (pool.acquire first "different retained work").toBaseIO
      | throw (IO.userError "the same operation accepted a different grant description")
    let .full ← pool.acquire second "second admitted realization"
      | throw (IO.userError "two independent controllers acquired the one quota slot")
    let .error _ ← (openSQLite fixture.sqlite (fixture.directory / "gateway.sqlite") "realization" 2).toBaseIO
      | throw (IO.userError "another controller increased the configured quota")
  | "after-release" =>
    expect ((← pool.read first) == .terminal .succeeded) "cold read lost the guarded decision"
    let .alreadyAccounted ← pool.acquire first "first admitted realization"
      | throw (IO.userError "completed work acquired another launch permission")
    let .acquired lease ← pool.acquire second "second admitted realization"
      | throw (IO.userError "a settled call did not release capacity to another controller")
    expect (← lease.complete .succeeded) "second worker did not settle"
  | "lose-observation" =>
    let .acquired _ ← pool.acquire third "unconfirmed realization request"
      | throw (IO.userError "the simulated uncertain request did not obtain capacity")
  | "after-restart" =>
    let .alreadyAccounted ← pool.acquire third "unconfirmed realization request"
      | throw (IO.userError "restarting repeated the uncertain realization's launch permit")
    expect ((← pool.read third) == .pending) "no terminal decision was observed"
    let .full ← pool.acquire fourth "other realization"
      | throw (IO.userError "restarting released the uncertain realization's capacity")
  | _ => throw (IO.userError "unknown shared realization fixture mode")
