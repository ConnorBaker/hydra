import HydraEvaluationShardSQLite.Delegation
import HydraEvaluationShardSQLite.Replacement
import HydraEvaluationShardSQLite.IetsCoverage
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Reserved
import HydraEvaluationSQLite.Journal

open Hydra.Controller Hydra.Controller.ShardAuthority Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry)

private abbrev JournalStore := Journal.Store ByteArray ByteArray ByteArray

private def parentAttempt : Journal.Attempt := ⟨621, 0⟩

private def input : ParallelEvaluation.Input := {
  invocation := Materialize.parentId parentAttempt
  source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-input/jobs.nix"
  snapshot := "immutable source".toUTF8
  context := "pinned context and fixed partition".toUTF8
  executable := "/nix/store/example-iets/bin/iets"
  operation := some (ByteArray.mk (Array.replicate 32 7))
}

private def original : Replacement.Offer := ⟨"first", "initial-origin", "configured-first"⟩
private def successor : Replacement.Offer := ⟨"second", "successor-origin", "configured-second"⟩
private def shard : SQLite.Obligation := ⟨"0", "one fixed chunk"⟩

private def positive := r#"{"attrPath":["stable"],"drvPath":"fixed.drv","outputs":{"out":null}}"#
private def delayed := r#"{"attrPath":["late"],"drvPath":"late.drv","outputs":{"out":null}}"#

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private structure Cut where
  read : IO.Promise Unit
  wrongSource : Bool
  resume : IO.Promise Unit

private def selector : Materialize.Select :=
  fun path _ => if path == ["stable"] then #["out"] else #[]

private def endpoint (journal : JournalStore) (identity : JournalBinding.Identity) (cut : Option Cut) :
    ParallelEvaluation.Calls String := {
  openJournal := fun request binding => do
    let source := Profiles.journalBinding binding input.operation
    unless request.attempt == identity.producerAttempt && some source == identity.source do
      return .error "unexpected producer binding"
    match ← journal.begin request.attempt source with
    | .created => return .ok (.admission .admitted)
    | .replayed => return .ok (.admission .existing)
    | .conflict => return .error "occupied producer attempt"
  reader := ⟨fun attempt start limit => do
    let observation ← journal.reader.readPage attempt start limit
    if let some cut := cut then
      if start == 1 then
        cut.read.resolve ()
        discard (IO.wait cut.resume.result?)
        if cut.wrongSource then
          if let .page page := observation then
            return .page { page with source := "wrong".toUTF8 }
    return observation⟩
}

private def openController (sqlite directory : System.FilePath) (cut : Option Cut := none)
    (online : Bool := true) : IO (IetsRun.Service String × JournalStore × JournalStore) := do
  let geometry ← IO.ofExcept (ShardPlanner.geometry 1 1 1)
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[["stable"]])
  let first ← SQLiteJournal.openJournal sqlite (directory / "first.sqlite")
  let second ← SQLiteJournal.openJournal sqlite (directory / "second.sqlite")
  let database := directory / "authority.sqlite"
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite database 100 200
  let service ← IetsRun.openSQLite sqlite database {
    parentAttempt
    input
    root := manifest.root "request"
    geometry
    initialScopes := some #[shard]
    chunkFor := fun obligation => if obligation == shard then geometry.chunks[0]? else none
    connect := fun identity =>
      if !online then throw (IO.userError "fixture evaluator unavailable")
      else if identity.authority == original.authority then pure (some (endpoint first identity cut))
      else if identity.authority == successor.authority then pure (some (endpoint second identity none))
      else pure none
    select := selector
    settle := fun _ obligation assignment covered evidence next =>
      pure (obligation == shard && covered == shard.scope && evidence == assignment.worker && next.isEmpty)
    complete := manifest.complete
    certify := fun observation => pure (manifest.certify observation)
    parallelism := 1
    pageReports := 1
    replayReports := 16
  } registrations
  return (service, first, second)

private def originFor (service : IetsRun.Service String) (offer : Replacement.Offer) (expected : Nat) :
    IO ParallelEvaluation.Attribution := do
  let some chunk := service.config.geometry.chunks[0]? | throw (IO.userError "empty fixture partition")
  let some attempt := Replacement.attempt parentAttempt chunk expected
    | throw (IO.userError "fixture attempt allocation failed")
  return ParallelEvaluation.attributionFor input chunk attempt offer.profile offer.authority offer.originStore

private def event (origin : ParallelEvaluation.Attribution) (ordinal : Nat) (record : String) :
    IO ParallelEvaluation.Event := do
  let .ok report := Iets.parseLine record | throw (IO.userError "invalid fixture report")
  return ⟨origin, ordinal, report, record⟩

private def materialize (service : IetsRun.Service String) (assignment : SQLite.Assignment)
    (value : ParallelEvaluation.Event) : IO (Except Materialize.Failure Materialize.Observation) :=
  Materialize.accept service.authority service.realizations selector parentAttempt input
    service.config.root shard.id assignment value

private def newPrefix (journal : JournalStore) (origin : ParallelEvaluation.Attribution) : IO Unit := do
  require ((← journal.begin origin.attempt origin.binding) == .created) "reused a producer attempt"
  require ((← journal.append origin.attempt 0 positive.toUTF8) == .appended) "did not record the producer report"

private def poll : Remote.Polling := { maxIdlePolls := 0, wait := pure () }

private def quota (sqlite directory : System.FilePath) : IO Hydra.Completion.ReservedStore :=
  Hydra.Completion.ReservedSQLite.openStore sqlite (directory / "producers.sqlite") "producer slots" 2

private def keyFor (producer : Journal.Attempt) : Hydra.Completion.Key :=
  ⟨producer.invocation, producer.number⟩

private def reserveProducer (store : Hydra.Completion.ReservedStore) (producer : Journal.Attempt) :
    IO Hydra.Completion.Authorized.Assignment := do
  store.reserve (keyFor producer)
  let .grant (.recorded (.granted assignment)) ← store.grant (keyFor producer) 0 ⟨0, none, "evaluate"⟩
    | throw (IO.userError "producer did not acquire its own slot")
  return assignment

private def seed (sqlite directory : System.FilePath) : IO Unit := do
  let (service, first, _) ← openController sqlite directory
  let .recorded (.assigned assigned) ← Replacement.claim service "initial" shard.id 0 original
    | throw (IO.userError "initial numbered claim did not assign")
  let origin ← originFor service original 0
  require (assigned.worker == Materialize.workerIdentity origin && origin.attempt.number == 1)
    "initial claim changed producer identity"
  discard (reserveProducer (← quota sqlite directory) origin.attempt)
  newPrefix first origin
  let .ok streamed ← service.stream poll | throw (IO.userError "first shard stream did not start")
  require (streamed.shards.size == 1 && !streamed.allSuccessfulSeals) "inferred closure of the unsealed original"
  let #[(intent, _)] ← service.realizations.observe | throw (IO.userError "initial positive did not materialize")
  let firstReport ← IO.ofExcept (Materialize.SelectedIntent.report? intent)
  require (firstReport.ordinal == 0 && firstReport.assignment == assigned)
    "initial realization lost its first producer citation"
  require ((← first.append origin.attempt 1 delayed.toUTF8) == .appended)
    "could not stage the old producer's delayed report"

-- Advance a sibling while the policy is checking a snapshot. A fresh claim
-- may not rely on that view, but a committed result wins over a failed check.
private def racedFrontier (sqlite : System.FilePath) : IO Unit := IO.FS.withTempDir fun dir => do
  let db := dir / "frontier"
  let sibling : SQLite.Obligation := ⟨"1", "sibling"⟩
  let parent : SQLite.Parent := ⟨"shared", "immutable", shard⟩
  let peer ← SQLite.openRegistry sqlite db (fun _ _ _ _ _ _ => pure false)
  require ((← peer.ensurePartition parent #[shard, sibling]) == .created) "missing partition"
  let command := SQLite.Command.claim shard.id 0 "selected"
  let writer ← SQLite.openRegistry sqlite db (fun _ _ _ _ _ _ => pure false)
    (checkClaim := some fun _ _ _ assigned => do
      require assigned.isEmpty "not the original assignment cut"
      let .recorded (.assigned _) ← peer.submit parent.id "peer" (.claim sibling.id 0 "other")
        | throw (IO.userError "concurrent peer could not commit")
      return true)
  let .error _ ← (writer.submit parent.id "retry" command).toBaseIO
    | throw (IO.userError "changed sibling passed an old frontier check")
  let retry ← SQLite.openRegistry sqlite db (fun _ _ _ _ _ _ => pure false)
    (checkClaim := some fun _ _ _ assigned => pure (assigned.any (·.2.worker == "other")))
  let .recorded (.assigned winner) ← retry.submit parent.id "retry" command
    | throw (IO.userError "failed frontier check consumed the operation")
  let .replayed (.assigned replay) ← writer.submit parent.id "retry" command
    | throw (IO.userError "prior assignment did not bypass fresh eligibility")
  require (winner == replay) "replay changed the winning assignment"

-- Reopen the same parent and exact manifest with a changed evaluation
-- argument, then model a history imported from an unchecked older writer.
private def drift (sqlite : System.FilePath) (incremental : Bool) : IO Unit := IO.FS.withTempDir fun dir => do
  seed sqlite dir
  let (prior, _, second) ← openController sqlite dir
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[["stable"]])
  let config := { prior.config with
    input := { input with args := #["--force-recurse"] }
    incrementalManifest := if incremental then some manifest else none }
  require (config.parent == prior.config.parent) "different compact parent"
  let db := dir / "authority.sqlite"
  let service ← IetsRun.openSQLite sqlite db config prior.realizations
  let #[(citation, key)] ← service.realizations.observe | throw (IO.userError "missing original intent")
  let first ← IO.ofExcept (Materialize.SelectedIntent.report? citation)
  let .error _ ← (Replacement.claim service "replace" shard.id 1 successor).toBaseIO
    | throw (IO.userError "replaced the last worker under changed arguments")
  let some chunk := config.geometry.chunks[0]? | throw (IO.userError "missing chunk")
  let some attempt := Replacement.attempt parentAttempt chunk 1 | throw (IO.userError "bad replacement key")
  let origin := ParallelEvaluation.attributionFor config.input chunk attempt successor.profile
    successor.authority successor.originStore
  let raw ← SQLite.openRegistry sqlite db config.settle
  let command := SQLite.Command.claim shard.id 1 (Materialize.workerIdentity origin)
  let .recorded (.assigned assignment) ← raw.submit config.parent.id "replace" command
    | throw (IO.userError "local refusal changed the frontier or consumed the operation")
  newPrefix second origin
  require ((← second.seal attempt ⟨1, IetsJournal.encodeTerminal .completed⟩) == .sealed) "missing seal"
  let .ok streamed ← service.stream poll | throw (IO.userError "could not stream the replacement")
  require streamed.allSuccessfulSeals "unfinished replacement"
  let settle := SQLite.Command.settle shard.id assignment shard.scope assignment.worker #[]
  require ((← service.authority.submit config.parent.id "settle" settle) == .recorded .settled) "settlement"
  require ((← service.close) == .uncertified) "old citation certified an incompatible producer"
  let some history ← service.seals.observe config.parent.id | throw (IO.userError "missing history")
  require (history.receipt.isNone && history.canonical == #[first] && history.physical.size == 2 &&
    history.physical.any (fun r => r.assignment == assignment && r.fact == first.fact) &&
    (← service.realizations.observe) == #[(citation, key)]) "lost attribution during refusal"

private def awaitRead (cut : Cut) : IO Unit := do
  for _ in [:500] do
    if ← cut.read.isResolved then return ()
    IO.sleep 10
  throw (IO.userError "delayed report never reached the journal read")

-- A second writer can insert the same physical receipt during verification.
-- Even a failed source check can then recover the winner at the transaction.
private def race (sqlite : System.FilePath) (insert : Bool) : IO Unit := IO.FS.withTempDir fun dir => do
  let (peer, journal, _) ← openController sqlite dir
  let .recorded (.assigned assignment) ← Replacement.claim peer "initial" shard.id 0 original
    | throw (IO.userError "missing initial assignment")
  let origin ← originFor peer original 0
  newPrefix journal origin
  require ((← journal.append origin.attempt 1 delayed.toUTF8) == .appended) "missing delayed report"
  let row ← event origin 1 delayed
  let .ok job := row.report.result | throw (IO.userError "expected a positive job")
  let report : SQLite.Report := ⟨peer.config.parent, shard.id, assignment, 1, row.report.name,
    Materialize.positiveFact job⟩
  let cut : Cut := ⟨← IO.Promise.new, true, ← IO.Promise.new⟩
  let (controller, _, _) ← openController sqlite dir (some cut)
  let pending ← IO.asTask (prio := .dedicated) (controller.authority.acceptReport report)
  try
    awaitRead cut
    require ((← peer.authority.reports peer.config.parent.id) == some #[]) "unexpected prior report"
    if insert then
      require ((← peer.authority.acceptReport report) == .recorded report) "missing peer commit"
  finally
    cut.resume.resolve ()
  let .ok reply ← IO.wait pending | throw (IO.userError "failed to classify the receipt")
  require (reply == (if insert then .replayed report else .unauthorized))
    "failed check must recover only an intervening exact receipt"

private def replace (sqlite directory : System.FilePath) : IO Unit := do
  let cut : Cut := ⟨← IO.Promise.new, false, ← IO.Promise.new⟩
  let (service, old, second) ← openController sqlite directory (some cut)
  let .replayed (.assigned first) ← Replacement.claim service "initial" shard.id 0 original
    | throw (IO.userError "lost the exact initial claim after controller restart")
  let #[(prior, firstKey)] ← service.realizations.observe
    | throw (IO.userError "lost the early realization registration")
  let citation ← IO.ofExcept (Materialize.SelectedIntent.report? prior)
  let late ← event (← originFor service original 0) 1 delayed
  let oldSubmit ← IO.asTask (prio := .dedicated) (materialize service first late)
  let assigned ← try
    awaitRead cut
    let .recorded (.assigned assignment) ← Replacement.claim service "replace" shard.id 1 successor
      | throw (IO.userError "new producer did not replace the current epoch")
    pure assignment
  finally
    cut.resume.resolve ()
  let .ok (.error .unauthorized) ← IO.wait oldSubmit
    | throw (IO.userError "old producer crossed the guard after its journal read was verified")
  let origin ← originFor service successor 1
  require (origin.attempt.number == 2 && assigned.epoch == 2 && assigned.worker == Materialize.workerIdentity origin)
    "replacement lost the new producer's exact journal route"
  let pool ← quota sqlite directory
  let heldBefore ← pool.held
  require (heldBefore.any fun entry => entry.1 == keyFor late.origin.attempt)
    "logical replacement released its old producer slot"
  require ((← old.append late.origin.attempt 2 delayed.toUTF8) == .appended)
    "fixture no longer models an old producer that can keep running"
  let nextSlot ← reserveProducer pool origin.attempt
  let future ← originFor service original 2
  pool.reserve (keyFor future.attempt)
  require ((← pool.grant (keyFor future.attempt) 0 ⟨0, none, "evaluate"⟩) == .reservationRefused)
    "old work was no longer charged alongside its successor"
  newPrefix second origin
  let admitted ← IO.mkRef false
  let .ok streamed ← service.stream poll fun _ active _ observed => do
    let .accepted result := observed | throw (IO.userError "no compatible successor")
    let .ok #[(_, .ok (.registered key))] := result.registrations
      | throw (IO.userError "compatible replacement did not recover a realization")
    require (active == assigned && result.canonical == citation && key == firstKey)
      "replacement changed an earlier citation or realization key"
    admitted.set true
    | throw (IO.userError "replacement stream failed validation")
  require ((← admitted.get) && !streamed.allSuccessfulSeals) "did not read the live replacement"
  require ((← service.authority.reports service.config.parent.id) == some #[citation])
    "fenced delayed report reached the canonical inventory"
  -- This extra positive is outside the requested manifest. It remains historical
  -- even when the next producer completes without reporting that name.
  let extra := r#"{"attrPath":["extra"],"drvPath":"extra.drv","outputs":{"out":null}}"#
  require ((← second.append origin.attempt 1 extra.toUTF8) == .appended) "extra report missing"
  let .ok _ ← service.stream poll | throw (IO.userError "extra report did not stream")
  require ((← second.seal origin.attempt ⟨2, IetsJournal.encodeTerminal .completed⟩) == .sealed)
    "fixture did not finish the replacement producer"
  require (← pool.release (keyFor origin.attempt) nextSlot) "finished producer did not settle its slot"

private def reopen (sqlite directory : System.FilePath) : IO Unit := do
  let (service, first, _) ← openController sqlite directory
  let .replayed (.assigned previous) ← Replacement.claim service "replace" shard.id 1 successor
    | throw (IO.userError "lost the replacement's committed claim")
  require ((← Replacement.claim service "replace" shard.id 1 { successor with originStore := "changed" }) == .conflict)
    "changed operation replay recovered an unrelated claim"
  require ((← Replacement.claim service "old comparison" shard.id 1 original) == .recorded .refused)
    "a new command from an old epoch installed a producer"
  let .recorded (.assigned latest) ← Replacement.claim service "return to first" shard.id 2 original
    | throw (IO.userError "first worker could not host a distinct producer at a later epoch")
  let origin ← originFor service original 2
  require (origin.attempt.number == 3 && latest.epoch == 3 && latest.worker != previous.worker)
    "returning to the same worker reused an earlier producer"
  let pool ← quota sqlite directory
  let slot ← reserveProducer pool origin.attempt
  -- A physical ordinal belongs to one producer. Renew with different ordering.
  let other := r#"{"attrPath":["other"],"drvPath":"other.drv","outputs":{"out":null}}"#
  require ((← first.begin origin.attempt origin.binding) == .created) "reused a producer attempt"
  require ((← first.append origin.attempt 0 other.toUTF8) == .appended) "missing renewed prefix"
  require ((← first.append origin.attempt 1 positive.toUTF8) == .appended) "missing shifted job"
  require ((← first.seal origin.attempt ⟨2, IetsJournal.encodeTerminal .completed⟩) == .sealed)
    "did not seal the exact renewed journal"
  let .ok streamed ← service.stream poll | throw (IO.userError "renewed producer did not stream")
  require streamed.allSuccessfulSeals "renewed producer remained unsealed"
  let command := SQLite.Command.settle shard.id latest shard.scope latest.worker #[]
  require ((← service.authority.submit service.config.parent.id "terminal" command) == .recorded .settled)
    "current assignment did not settle"
  let .sealed closure ← service.close | throw (IO.userError "renewed journal did not certify the request")
  let .succeeded certificate := closure.outcome | throw (IO.userError "renewed request was unsuccessful")
  let #[current] := certificate.children | throw (IO.userError "unexpected producer certificate inventory")
  require (current.attempt == origin.attempt.number && current.assignment == latest)
    "parent seal cites another producer"
  let (offline, _, _) ← openController sqlite directory (online := false)
  let .replayed (.assigned initial) ← Replacement.claim offline "initial" shard.id 0 original
    | throw (IO.userError "historical claim depended on an available evaluator")
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[["stable"]])
  let some history ← offline.seals.observe offline.config.parent.id
    | throw (IO.userError "missing committed history")
  let .present extra := history.lookup manifest.member ["extra"]
    | throw (IO.userError "lost the unrequested historical job")
  require (extra.assignment == previous && extra.ordinal == 1 &&
      !manifest.member history.frontier.parent certificate.evidence extra.name &&
      !history.physical.any (fun r => r.assignment == latest && r.name == extra.name))
    "attributed an old-only job to the final producer"
  let .present stable := history.lookup manifest.member ["stable"]
    | throw (IO.userError "missing required job")
  require (stable.assignment == initial && stable.ordinal == 0 &&
      history.physical.any (fun r => r.assignment == latest && r.ordinal == 1 &&
        r.name == stable.name && r.fact == stable.fact))
    "confused the first citation with the renewed producer's ordinal"
  let checkpoint ← SQLite.readStaticCheckpoint sqlite (directory / "authority.sqlite")
    offline.config.parent #[shard]
  require ((← offline.authority.reports offline.config.parent.id) == some checkpoint.canonical &&
      checkpoint.canonical.contains stable) "offline inventory differed from the parent checkpoint"
  let mut publishers := #[]
  for row in checkpoint.history do
    if let .report published original := row then
      if published.name == stable.name then
        require (original == stable) "replacement changed the committed first citation"
        publishers := publishers.push published.assignment
  require (publishers == #[initial, previous, latest]) "incomplete publication history"
  let #[(intent, key)] ← offline.realizations.observe | throw (IO.userError "missing original intent")
  require ((← IO.ofExcept (Materialize.SelectedIntent.report? intent)) == stable)
    "realization registration no longer cites the original job"
  -- Both successors really published this fact. The second epoch even
  -- used the same ordinal. Neither publication replaces the first citation.
  for (owner, position) in [(previous, 0), (latest, 1)] do
    let some rival := history.physical.find? (fun r => r.assignment == owner &&
        r.ordinal == position && r.name == stable.name && r.fact == stable.fact)
      | throw (IO.userError "missing compatible successor publication")
    let crossed ← IO.ofExcept (Materialize.intentFor parentAttempt rival "out")
    require (crossed.origin == intent.origin && crossed.evidence != intent.evidence)
      "expected the same realization with different citation bytes"
    let .conflict ← offline.realizations.ensure crossed
      | throw (IO.userError "a later physical report replaced the original evidence")
  let some replay ← offline.reconcile | throw (IO.userError "missing offline canonical inventory")
  let some recovered := replay.find? (·.canonical == stable)
    | throw (IO.userError "reconciliation skipped the original citation")
  let .ok #[(again, .ok (.registered recoveredKey))] := recovered.registrations
    | throw (IO.userError "reconciliation did not register the original selection")
  require (again == intent && recoveredKey == key && (← offline.realizations.observe) == #[(intent, key)])
    "offline reconciliation changed the original evidence or generation"
  let old ← event (← originFor offline original 0) 0 positive
  let .ok (.accepted result) ← materialize offline initial old
    | throw (IO.userError "exact historical positive required the old evaluator")
  require (result.canonical.assignment == initial && (← offline.realizations.observe).size == 1)
    "historical report replay changed the canonical realization"
  require ((← offline.close) == .replayed closure) "exact closure replay depended on live journals"
  require (← pool.release (keyFor origin.attempt) slot) "renewed producer did not settle its slot"
  let remaining ← pool.held
  require (remaining.size == 1 && remaining.any (fun entry => entry.1 == keyFor old.origin.attempt))
    "parent closure released the original still-unsettled producer"
  IO.println "Numbered replacement fenced an in-flight old report and recovered the first realization"

def main (args : List String) : IO Unit := do
  let [phase, sqlite, directory] := args
    | throw (IO.userError "expected PHASE SQLITE PRIVATE-DIRECTORY")
  let sqlite := System.FilePath.mk sqlite
  let directory := System.FilePath.mk directory
  match phase with
  | "seed" => do
    racedFrontier sqlite
    drift sqlite false
    drift sqlite true
    race sqlite false
    race sqlite true
    seed sqlite directory
  | "replace" => replace sqlite directory
  | "reopen" => reopen sqlite directory
  | _ => throw (IO.userError "expected seed, replace, or reopen")
