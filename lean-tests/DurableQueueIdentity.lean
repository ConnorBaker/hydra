import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Pins
import HydraQueueSQLite.DurableQueue.Identity
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraCompletionSQLite.Reserved
import Lean.Data.Json

open Hydra.Completion Hydra.Controller
open Lean (Json toJson)

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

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
    pool := "unit", slots := 1, evaluationScopes := #["ci"], interval := some 10 }
  let named := { config with ledger := path "named", slots := 0, resourceLimits := some #[⟨"jobs", 1⟩] }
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

def main (args : List String) : IO Unit := do
  let [scheduler, sqlite, directory] := args
    | throw (IO.userError "expected the pinned scheduler and SQLite executables and an isolated directory")
  let fixture : Fixture := ⟨scheduler, sqlite, directory⟩
  fixture.check
  fixture.runningUnit false
  fixture.runningUnit true
