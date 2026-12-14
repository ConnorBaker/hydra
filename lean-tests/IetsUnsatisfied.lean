import HydraEvaluationShards.ShardAuthority.IetsCoverage
import HydraEvaluationShards.ShardAuthority.IetsRun
import HydraRegistrySql.SQLiteRealizationRegistration
import HydraEvaluation.SQLiteJournal

open Hydra.Controller
open Hydra.Controller.ShardAuthority
open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry geometry)

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private inductive Route where
  | exact
  | unavailable
  | wrongSource
  | missingRow
  | openJournal

private def requiredName : List String := ["required", "job"]
private def otherName : List String := ["other", "job"]
private def unrelated := r#"{"attrPath":["other","job"],"drvPath":"other.drv","outputs":{"out":null}}"#

private def setup (partition : Geometry) (manifest : IetsCoverage.Manifest)
    (journal : Journal.Store ByteArray ByteArray ByteArray) (route : IO.Ref Route)
    (number : UInt64) (report := unrelated) : IetsRun.Config String × IetsRun.Worker :=
  let parentAttempt : Journal.Attempt := ⟨11, number⟩
  let worker : IetsRun.Worker := ⟨"exact fixture authority", ⟨29, number⟩, "fixture store", "chunk-0"⟩
  let root := manifest.root "required jobs"
  ({ parentAttempt
     input := {
       invocation := Materialize.parentId parentAttempt
       snapshot := "fixed source snapshot".toUTF8
       context := "fixed evaluation context".toUTF8
       source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-fixture/jobs.nix"
       executable := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-iets/bin/iets" }
     root
     geometry := partition
     chunkFor := fun obligation => if obligation == root then partition.chunks[0]? else none
     connect := fun identity => do
       let mode ← route.get
       let .some source := identity.source | return none
       unless identity.authority == worker.authority && identity.producerAttempt == worker.attempt do return none
       if let .unavailable := mode then return none
       return some {
         openJournal := fun request binding => do
           unless request == ⟨worker.attempt, worker.profile⟩ && source == binding do
             return .error "start used the wrong profile"
           let began ← journal.begin worker.attempt source
           match began with
           | .conflict => return .error "journal binding conflicts"
           | .replayed => return .ok (.admission .existing)
           | .created =>
             check ((← journal.append worker.attempt 0 report.toUTF8) == .appended) "could not retain Iets report"
             check ((← journal.«seal» worker.attempt ⟨1, IetsJournal.encodeTerminal .completed⟩) == .sealed)
               "could not retain Iets terminal marker"
             return .ok (.admission .admitted)
         reader := ⟨fun attempt offset limit => do
           let sourcePage ← journal.reader.readPage attempt offset limit
           let .page page := sourcePage | return sourcePage
           return match mode with
             | .wrongSource => .page { page with source := "wrong source".toUTF8 }
             | .missingRow => .page { page with reports := #[] }
             | .openJournal => .page { page with terminal := none }
             | _ => sourcePage⟩
         maxPageReports := some 1 }
     select := fun _ _ => #[]
     settle := fun parent obligation _ covered evidence successors =>
       pure (parent.root == root && obligation == root && covered == root.scope &&
         evidence == "checked terminal journal" && successors.isEmpty)
     complete := manifest.complete
     certify := fun view => pure (manifest.certify view)
     failedSelection := fun view => (manifest.unsatisfied view).map fun name => (Lean.toJson name).compress
     parallelism := 1
     pageReports := 1
     replayReports := 1 }, worker)

private def run (sqlite database : System.FilePath) : IO Unit := do
  let partition ← IO.ofExcept (geometry 1 1 2)
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[requiredName])
  let journal ← SQLiteJournal.openJournal sqlite database
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite database 100 200
  let route ← IO.mkRef Route.exact
  let (config, worker) := setup partition manifest journal route 1
  let service ← IetsRun.openSQLite sqlite database config registrations
  let .recorded (.assigned assignment) ← service.claim "claim" config.root.id 0 worker
    | throw (IO.userError "required-job fixture did not assign its worker")
  check ((← service.close) == .notReady) "an unresolved frontier was terminally classified"
  let .ok streamed ← service.stream { maxIdlePolls := 0, wait := pure () }
    | throw (IO.userError "could not stream the fixture")
  check streamed.allSuccessfulSeals "the bounded stream did not finish its exact producer journal"
  let settlement := SQLite.Command.settle config.root.id assignment config.root.scope "checked terminal journal" #[]
  check ((← service.authority.submit config.parent.id "settle" settlement) == .recorded .settled)
    "the exact assignment did not settle"

  let requested ← IO.mkRef (#[] : Array Nat)
  let cappedConfig : IetsRun.Config String := { config with
    pageReports := 32
    replayReports := 0
    connect := fun identity => do
      let some calls ← config.connect identity | return none
      return some { calls with
        maxPageReports := none
        reader := ⟨fun attempt offset limit => do
          requested.modify (·.push limit)
          calls.reader.readPage attempt offset limit⟩ } }
  let capped ← IetsRun.openSQLite sqlite database cappedConfig registrations
  route.set .openJournal
  check ((← capped.close) == .replayBudgetExceeded ⟨config.root.id, 0, 1⟩)
    "an exceeded replay bound did not identify the blocked shard"
  check ((← requested.get) == #[1]) "replay fetched beyond the one-row budget probe"
  check ((← capped.seals.observe config.parent.id).any (·.receipt.isNone))
    "an exceeded replay bound became a terminal failure"
  for (mode, label) in [(Route.unavailable, "outage"), (.wrongSource, "wrong source"),
      (.missingRow, "missing ordinal"), (.openJournal, "missing terminal")] do
    route.set mode
    check ((← service.close) == .uncertified) s!"{label} became a terminal failure"
    check ((← service.seals.observe config.parent.id).any (·.receipt.isNone))
      s!"{label} wrote a refusal receipt"

  route.set .exact
  let .sealed receipt ← service.close | throw (IO.userError "the unmet finite request was left retrying")
  let .unsatisfied reason children := receipt.outcome
    | throw (IO.userError "the exact finite request failed without a separate refusal")
  check (reason == (Lean.toJson requiredName).compress && children ==
    #[⟨config.root.id, assignment, worker.attempt.invocation, worker.attempt.number, 1⟩])
    "finite refusal lost its explicit requirement or exact journal citation"
  let some view ← service.seals.observe config.parent.id | throw (IO.userError "could not recover the parent")
  let .unknown := view.lookup manifest.member requiredName
    | throw (IO.userError "an unsatisfied selection inferred absence")
  let .present other := view.lookup manifest.member otherName
    | throw (IO.userError "unsatisfied selection hid an accepted unrelated job")
  check (other.name == otherName && view.receipt == some receipt) "the refusal changed retained observations"
  route.set .unavailable
  let restarted ← IetsRun.openSQLite sqlite database config registrations
  check ((← restarted.close) == .replayed receipt) "restart did not recover the immutable finite refusal"

  route.set .exact
  let (unrecorded, anotherWorker) := setup partition manifest journal route 2
  let unreconciled ← IetsRun.openSQLite sqlite database unrecorded registrations
  let .recorded (.assigned current) ← unreconciled.claim "claim" unrecorded.root.id 0 anotherWorker
    | throw (IO.userError "missing-ledger fixture did not assign its worker")
  let identity ← IO.ofExcept (JournalBinding.Identity.parse current.worker)
  let some source := identity.source | throw (IO.userError "the assigned journal omitted its source")
  let some calls ← unrecorded.connect identity | throw (IO.userError "the assigned journal was unavailable")
  let .ok (.admission .admitted) ← calls.openJournal ⟨anotherWorker.attempt, anotherWorker.profile⟩ source
    | throw (IO.userError "could not populate the journal independently of the positive ledger")
  let settle := SQLite.Command.settle unrecorded.root.id current unrecorded.root.scope "checked terminal journal" #[]
  check ((← unreconciled.authority.submit unrecorded.parent.id "settle" settle) == .recorded .settled)
    "the missing-ledger fixture did not settle"
  check ((← unreconciled.close) == .uncertified)
    "an exact journal with an unaccepted positive became a finite refusal"
  check ((← unreconciled.seals.observe unrecorded.parent.id).any (·.receipt.isNone))
    "a mismatched physical ledger retained a terminal receipt"

  -- A supplied settlement need not have passed through the live consumer.
  -- Replay must reject a misplaced diagnostic independently, even though it
  -- lies outside the required prefix and contributes no positive receipt.
  let chunks ← IO.ofExcept (geometry 2 2 2)
  let owner := chunks.owner ["other"]
  let some peer := chunks.chunks.find? (· != owner) | throw (IO.userError "missing peer")
  let warning := r#"{"attrPath":["other"],"error":"warning","fatal":false}"#
  let some nonRoot := chunks.chunks.find? (· != chunks.owner []) | throw (IO.userError "missing peer")
  let global := r#"{"attrPath":[],"error":"warning","fatal":false}"#
  let mut number : UInt64 := 2
  for incremental in [false, true] do
    for (line, chunk, live, replay) in
        [(warning, owner, true, true), (warning, peer, false, false), (global, nonRoot, true, false)] do
      number := number + 1
      let (base, child) := setup chunks manifest journal route number line
      let cfg := { base with
        geometry := chunks
        chunkFor := fun scope => if scope == base.root then some chunk else none
        incrementalManifest := if incremental then some manifest else none }
      let current ← IetsRun.openSQLite sqlite database cfg registrations
      let .recorded (.assigned held) ← current.claim "claim" cfg.root.id 0 child
        | throw (IO.userError "diagnostic fixture could not claim its shard")
      let .ok observed ← current.stream { maxIdlePolls := 0, wait := pure () }
        | throw (IO.userError "invalid diagnostic fixture")
      let #[only] := observed.shards | throw (IO.userError "expected one assigned shard")
      if live then
        check (observed.allSuccessfulSeals && only.cursor.next == 1) "in-scope diagnostic blocked live delivery"
      else
        let .error (.misplacedReport 0 expected) := only.outcome
          | throw (IO.userError "live delivery missed the wrong diagnostic owner")
        check (expected == owner.val && only.cursor.next == 0) "wrong ownership or cursor"
      let command := SQLite.Command.settle cfg.root.id held cfg.root.scope "checked terminal journal" #[]
      check ((← current.authority.submit cfg.parent.id "settle" command) == .recorded .settled)
        "diagnostic fixture did not settle"
      match ← current.close with
      | .sealed ⟨_, .unsatisfied ..⟩ => check replay "inadmissible diagnostic produced a terminal refusal"
      | .uncertified => check (!replay) "an owned unrelated diagnostic blocked replay"
      | _ => throw (IO.userError "unexpected diagnostic decision")

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLite executable and fixture database path")
  run ⟨sqlite⟩ ⟨database⟩
