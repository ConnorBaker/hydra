import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Pins
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraCompletionSQLite.Reserved
import Lean.Data.Json
import HydraTestSupport.Assertions

open Hydra.Completion Hydra.Controller
open Lean (Json toJson)
open Hydra.TestSupport (expect)

private def enrollment (descriptor : String) : ByteArray :=
  (Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "evaluate"), ("worker", toJson "evaluator"), ("operation", toJson "1"),
    ("claimant", toJson "1"), ("descriptor", toJson descriptor)]])]).compress.toUTF8

private def seed (sqlite source : System.FilePath) (label : String) : IO Key := do
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let .accepted run ← registry.ensure "ci".toUTF8 label.toUTF8 ByteArray.empty (enrollment label)
    | throw (IO.userError "the fixture could not register work")
  return ⟨run.attempt.invocation, run.attempt.number⟩

private structure Fixture where
  scheduler : String
  sqlite : System.FilePath
  directory : System.FilePath

private def Fixture.run (fixture : Fixture) (source ledger : System.FilePath) : IO IO.Process.Output := do
  let fields := Json.mkObj [
    ("sqlite", toJson fixture.sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("pool", toJson "identity-fixture"), ("slots", toJson (2 : Nat)),
    ("evaluationScopes", toJson #["ci"])]
  let file := fixture.directory / "config.json"
  IO.FS.writeFile file fields.compress
  IO.Process.output { cmd := fixture.scheduler, args := #["reconcile", file.toString, "--once"] }

private def expectRefusal (result : IO.Process.Output) (reason : String) : IO Unit :=
  expect (result.exitCode != 0 && result.stdout.isEmpty && result.stderr.contains reason)
    s!"Expected refusal containing {reason}. Received {result.stderr}"

private def Fixture.check (fixture : Fixture) : IO Unit := do
  let ledger := fixture.directory / "ledger.sqlite"
  let source := fixture.directory / "registrations.sqlite"
  let alternate := fixture.directory / "alternate.sqlite"
  let original := fixture.directory / "original.sqlite"
  let key ← seed fixture.sqlite source "original registration"
  let unrelated ← seed fixture.sqlite alternate "different registration"
  expect (key == unrelated) "independent registries did not allocate the same request key"
  let admitted ← fixture.run source ledger
  expect (admitted.exitCode == 0 && !admitted.stdout.isEmpty) s!"initial admission failed: {admitted.stderr}"
  expectRefusal (← fixture.run alternate ledger) "a different registration authority"
  IO.FS.rename source original
  IO.FS.rename alternate source
  expectRefusal (← fixture.run source ledger) "a different registration authority"
  let reopened ← fixture.run original ledger
  expect (reopened.exitCode == 0 && reopened.stdout.isEmpty && reopened.stderr.isEmpty)
    s!"the original registration authority could not reopen after a move: {reopened.stderr}"
  let authority ← ReservedSQLite.openStore fixture.sqlite ledger "identity-fixture" 2
  let some dispatch ← authority.dispatch key | throw (IO.userError "the original dispatch is missing")
  expect ((← authority.held).size == 1 && dispatch.descriptor == "original registration")
    "the alternate registration changed the original grant or charged a second slot"

  let oldRequests := fixture.directory / "unbound-requests.sqlite"
  let old ← ReservedSQLite.openStore fixture.sqlite oldRequests "identity-fixture" 2
  old.reserve key
  expectRefusal (← fixture.run original oldRequests) "a used scheduler ledger has no bound registration authority"

  let oldProposals := fixture.directory / "unbound-proposals.sqlite"
  let journal ← SQLiteGrantProposalJournal.openJournal fixture.sqlite oldProposals "identity-fixture"
  let .pending ← journal.prepare ⟨key, 1, ⟨1, none, "original registration"⟩⟩
    | throw (IO.userError "the fixture did not retain the unbound preparation")
  expectRefusal (← fixture.run original oldProposals) "a used scheduler ledger has no bound registration authority"

-- Start the unit scheduler on an empty, unpinned source. The first route
-- read occurs after opening both histories and taking the empty inventory.
-- Publish the first registration only then, as a headless writer can do.
private def Fixture.runningUnit (fixture : Fixture) (activate : Bool) : IO Unit := do
  let path := fun name => fixture.directory / s!"{activate}-{name}.sqlite"
  let config : DurableQueue.Config := {
    sqlite := some fixture.sqlite, registrations := path "source", ledger := path "unit"
    pool := "unit", mode := .unit 1, evaluationScopes := #["ci"], interval := some 10 }
  let named := { config with ledger := path "named", mode := .named #[⟨"jobs", 1⟩], withdrawals := none }
  discard <| DurableQueue.run named true
  let pin ← DurableQueue.Pins.read named
  let reads ← IO.mkRef 0
  let routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    reads.modify (· + 1)
    return fun _ => true
  let runner ← IO.asTask (DurableQueue.run config false (routes := routes))
  let awaitReads := fun (count : Nat) => do
    for _ in [:1000] do
      if (← reads.get) >= count then return ()
      if ← IO.hasFinished runner then break
      IO.sleep 10
    throw (IO.userError "unit scheduler did not reach a later routing observation")
  let key ← try
    awaitReads 1
    if activate then DurableQueue.SQLiteIdentity.pin fixture.sqlite config.registrations pin.scope
    let key ← seed fixture.sqlite config.registrations "unit work"
    -- Allow an in-flight empty inventory, selection, authorization and the
    -- next planning read. No wall-clock delay stands in for those reads.
    awaitReads ((← reads.get) + 4)
    pure key
  finally
    IO.cancel runner
    discard <| IO.ofExcept runner.get
  let authority ← ReservedSQLite.openStore fixture.sqlite config.ledger config.pool 1
  let journal ← SQLiteGrantProposalJournal.openJournal fixture.sqlite config.ledger config.pool
  if activate then
    expect (← authority.held).isEmpty "an already running unit scheduler ignored a new named pin"
    let .unprepared ← journal.lookup key 1 | throw (IO.userError "prepared work across a named pin")
  else
    expect (← authority.dispatch key).isSome "an unpinned unit scheduler did not admit new work"

-- Change a protected history between planning and submission. All paths,
-- request numbers and offers stay fixed.
private def Fixture.runningNamed (fixture : Fixture) (label : String)
    (change : Option (Bool × String)) : IO Unit := do
  let path := fun name => fixture.directory / s!"{label}-{name}.sqlite"
  let sqlite := fixture.sqlite
  let source := path "registrations"
  let ledger := path "ledger"
  let config : DurableQueue.Config := {
    sqlite := some sqlite, registrations := source, ledger, pool := "named"
    mode := .named #[⟨"jobs", 1⟩], evaluationScopes := #["ci"] }
  discard <| DurableQueue.run config true
  let pin ← DurableQueue.Pins.read config
  DurableQueue.SQLiteIdentity.pin sqlite source pin.scope
  let registry ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let data := Json.mkObj [("placements", toJson #[Json.mkObj [
    ("id", toJson "evaluate"), ("worker", toJson "evaluator"), ("operation", toJson "1"),
    ("claimant", toJson "1"), ("descriptor", toJson "original"),
    ("demand", toJson #[Json.mkObj [("name", toJson "jobs"), ("units", toJson 1)]])]])]
  let .accepted run ← registry.ensure "ci".toUTF8 "trigger".toUTF8 ByteArray.empty data.compress.toUTF8
    | throw (IO.userError "missing named registration")
  let key : Key := ⟨run.attempt.invocation, run.attempt.number⟩
  let reads ← IO.mkRef 0
  let routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    reads.modify (· + 1)
    if (← reads.get) == 2 then
      if let some (onSource, sql) := change then
        let file := if onSource then source else ledger
        let retained := path "retained"
        IO.FS.rename file retained
        IO.FS.writeBinFile file (← IO.FS.readBinFile retained)
        discard <| Hydra.Sql.SQLite.query sqlite file sql
    return fun _ => true
  let result ← (DurableQueue.run config true (routes := routes)).toBaseIO
  expect ((← reads.get) >= 2) "missing submission authorization"
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger config.pool
  if change.isSome then
    expect (!result.isOk) "scheduler ignored a different registration or ledger history"
    let .unprepared ← journal.lookup key 1 | throw (IO.userError "prepared across a changed binding")
    let count ← Hydra.Sql.SQLite.query sqlite ledger "SELECT count(*) FROM hydra_resource_reserved_requests;"
    expect (count == "0") "reserved a request after replacement"
  else
    expect result.isOk "an unchanged binding was refused"
    let .settled _ (.granted 0) ← journal.lookup key 1 | throw (IO.userError "missing named assignment")

-- A valid page is not an independent enrollment observation. Inject a
-- provider fault between page capture and authorization while preserving
-- the authority pins and generation. A live point check sees the change.
private def Fixture.paged (fixture : Fixture) (change : Bool) : IO Unit := do
  let path := fun name => fixture.directory / s!"page-{change}-{name}.sqlite"
  let source := path "runs"
  let sqlite := fixture.sqlite
  let key ← seed sqlite source "first"
  let config : DurableQueue.Config := {
    sqlite := some sqlite, registrations := source, ledger := path "ledger", pool := "paged"
    mode := .unit 1, evaluationScopes := #["ci"], registrationPageSize := some 1 }
  let injected ← IO.mkRef false
  let reads ← IO.mkRef 0
  let routes : IO (LiveAdmission.Routes UInt64 UInt64 String) := do
    reads.modify (· + 1)
    if change && (← reads.get) == 2 then
      let data := Hydra.Sql.SQLite.sqlBlob (enrollment "replacement")
      let updated ← Hydra.Sql.SQLite.query sqlite source s!"UPDATE hydra_jobset_runs SET binding={data}; SELECT changes();"
      injected.set (updated == "1")
    return fun _ => true
  discard <| DurableQueue.run config true (routes := routes)
  expect ((← reads.get) ≥ 2) "page never reached authorization"
  expect ((← injected.get) == change) "missing page fault injection"
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite config.ledger config.pool
  let store ← ReservedSQLite.openStore sqlite config.ledger config.pool 1
  if change then
    let .unprepared ← journal.lookup key 1 | throw (IO.userError "prepared an offer from a stale page")
    let .unknown ← store.authority key | throw (IO.userError "reserved an offer from a stale page")
    expect (← store.held).isEmpty "granted an offer from a stale page"
  else
    let .settled call (.granted 0) ← journal.lookup key 1 | throw (IO.userError "missing page receipt")
    expect (call = ⟨key, 1, ⟨1, none, "first"⟩⟩) "settled another call"
    let some dispatch ← store.dispatch key | throw (IO.userError "missed a current page")
    expect (dispatch = ⟨1, 1, 0, "first"⟩) "granted another dispatch"
    expect ((← store.held) = #[(key, 0)]) "wrong page hold"

def main (args : List String) : IO Unit := do
  let [scheduler, sqlite, directory] := args
    | throw (IO.userError "expected the pinned scheduler and SQLite executables and an isolated directory")
  let fixture : Fixture := ⟨scheduler, sqlite, directory⟩
  fixture.check
  fixture.paged false
  fixture.paged true
  fixture.runningUnit false
  fixture.runningUnit true
  fixture.runningNamed "original" none
  fixture.runningNamed "other-source" (some (true,
    "UPDATE hydra_queue_registration_identity SET evaluation=randomblob(32);"))
  fixture.runningNamed "other-roles" (some (false,
    "UPDATE hydra_queue_registration_binding SET realization=randomblob(32);"))
  fixture.runningNamed "other-ledger" (some (false,
    "UPDATE hydra_resource_reserved_lineage SET identity=randomblob(32);"))
  fixture.runningNamed "other-route" (some (false,
    "UPDATE hydra_resource_worker_scope SET identity=randomblob(32);"))
  fixture.runningNamed "lost-pin" (some (true, "DELETE FROM hydra_queue_ledger_pin;"))
