import HydraEvaluationShards.ShardAuthority.Materialize
import HydraEvaluationShards.ShardAuthority.IetsRun
import HydraEvaluationShards.ShardAuthority.IetsCoverage
import HydraRegistrySql.SQLiteRealizationRegistration
import HydraEvaluation.SQLiteJournal

open Hydra.Controller
open Hydra.Controller.ShardAuthority
open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry geometry)

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def attempt : Journal.Attempt := ⟨77, 3⟩
private def root : SQLite.Obligation := ⟨"root", "scope containing accepted jobs"⟩
private def input : ParallelEvaluation.Input where
  invocation := Materialize.parentId attempt
  snapshot := "immutable source content".toUTF8
  context := "effective worker settings".toUTF8
  source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-source/jobsets.nix"
  executable := "/nix/store/test/bin/iets"

private def jobName : List String := ["job.with.dot", "π"]
private def early := r#"{"attrPath":["job.with.dot","π"],"drvPath":"early.drv","outputs":{"out":null,"doc":"doc-path"}}"#
private def compatible := r#"{"attrPath":["job.with.dot","π"],"outputs":{"doc":"doc-path","out":null},"drvPath":"early.drv"}"#
private def diagnostic := r#"{"attrPath":[],"error":"producer warning","fatal":false}"#

private def worker (partition : Geometry) (chunk : Fin partition.count)
    (child : Journal.Attempt) (name store : String)
    (rows : Array String) (afterRows : IO Unit) :
    ParallelEvaluation.Shard partition String × Materialize.ReportReader :=
  let binding := (ParallelEvaluation.profileFor input partition chunk name name store).binding input.executable
  let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun readAttempt offset limit => do
    check (readAttempt == child && limit == 1) "changed the provisioned cursor"
    if let some row := rows[offset]? then
      return .page ⟨child, binding, offset, #[⟨offset, row.toUTF8⟩], none⟩
    afterRows
    return .offsetAhead rows.size⟩
  let shard : ParallelEvaluation.Shard partition String := {
    chunk, attempt := child, authority := name, originStore := store, profile := name
    calls := {
      openJournal := fun requested bytes =>
        pure (if requested == ⟨child, name⟩ && bytes == binding then .ok (.admission .admitted) else .error "wrong start")
      reader
    }
  }
  let origin : ParallelEvaluation.Attribution :=
    ⟨input.invocation, input.snapshot, input.context, chunk.val, child, name, store, binding⟩
  let provisioned : Materialize.ReportReader :=
    ⟨input, origin, fun scope path => scope == root && partition.owner path == chunk,
      ParallelEvaluation.readerFor input chunk origin reader⟩
  (shard, provisioned)

private def selection : Materialize.Select := fun name job =>
  if name == jobName && job.drvPath == "early.drv" then #["out", "doc"] else #[]

private def run (sqlite database : System.FilePath) : IO Unit := do
  let partition ← IO.ofExcept (geometry 1 1 1)
  let some chunk := partition.chunks[0]? | throw (IO.userError "no chunk in singleton partition")
  let registration ← SQLiteRealizationRegistration.openRegistration sqlite database 100 200
  let (old, oldJournal) := worker partition chunk ⟨7, 1⟩ "first" "grpc://first"
    #[diagnostic, early] do
      let inventory ← registration.observe
      check (inventory.size == 1) "the early callback did not commit one registration despite losing its reply"
      throw (IO.userError "first producer lost before a terminal outcome")
  let (replacement, replacementJournal) := worker partition chunk ⟨7, 2⟩ "second" "grpc://second"
    #[compatible] (throw (IO.userError "replacement producer lost before a terminal outcome"))
  let journals := #[(1, oldJournal), (2, replacementJournal)]
  let verify := Materialize.checkReport fun parent _ assignment =>
    pure ((journals.find? fun (epoch, journal) => epoch == assignment.epoch &&
      journal.origin.invocation == parent.id && Materialize.workerIdentity journal.origin == assignment.worker).map
      Prod.snd)
  let authority ← SQLite.openRegistry sqlite database (fun _ _ _ _ _ _ => pure false) (checkReport := some verify)
  let parent := Materialize.parentFor attempt input root
  check ((← authority.ensure parent) == .created) "could not begin the parent"
  let oldClaim : SQLite.Assignment := ⟨1, Materialize.workerIdentity oldJournal.origin⟩
  let replacementClaim : SQLite.Assignment := ⟨2, Materialize.workerIdentity replacementJournal.origin⟩
  check ((← authority.submit parent.id "first" (.claim root.id 0 oldClaim.worker)) == .recorded (.assigned oldClaim))
    "could not assign first producer"

  let uncertain : Materialize.RegistrationRegistry := { registration with
    ensure := fun intent => do
      if intent.origin.selection == "out" then
        let .registered _ ← registration.ensure intent | throw (IO.userError "first write was rejected")
        throw (IO.userError "first registration reply lost after commit")
      throw (IO.userError "second registration interrupted before commit")
  }
  let accepted ← IO.mkRef (none : Option SQLite.Report)
  let savedEvent ← IO.mkRef (none : Option ParallelEvaluation.Event)
  let polling : Remote.Polling := ⟨5, pure (), pure false⟩
  let .ok firstResult ← ParallelEvaluation.run input partition #[old] 1 1 polling (fun event => do
    match ← Materialize.accept authority uncertain selection attempt input root root.id oldClaim event with
    | .ok (.diagnostic observed) =>
      check (event.ordinal == 0 && !observed.fatal) "changed the advisory diagnostic"
      check ((← authority.reports parent.id) == some #[]) "retained a diagnostic as a positive citation"
    | .ok (.accepted observed) =>
      let .ok #[(_, .error _), (_, .error _)] := observed.registrations
        | throw (IO.userError "did not preserve the uncertainty of both registration replies")
      accepted.set (some observed.canonical)
      savedEvent.set (some event)
    | .error failure => throw (IO.userError s!"stream rejected an assigned event: {repr failure}"))
    | throw (IO.userError "streaming inventory failed validation")
  let some (.error (.readIO _)) := firstResult.shards[0]?.map (·.outcome)
    | throw (IO.userError "unexpected producer outcome")
  let some canonical ← accepted.get | throw (IO.userError "no positive committed before producer loss")
  let some original ← savedEvent.get | throw (IO.userError "no early event")
  let firstProducer ← IO.ofExcept (Materialize.Report.producer canonical)
  check (canonical.ordinal == 1 && canonical.name == jobName && firstProducer.originStore == "grpc://first")
    "durable citation lost the original ordinal, segmented name, or origin store"

  let inventory ← registration.observe
  let #[(originalIntent, originalKey)] := inventory
    | throw (IO.userError "expected one effect despite the two uncertain replies")
  check (originalIntent.origin.attempt == attempt && originalIntent.ordinal == 1)
    "realization keyed the producer rather than the parent"
  let .error .mismatchedBinding ← Materialize.accept authority registration selection attempt
    { input with snapshot := "wrong snapshot".toUTF8 } root root.id oldClaim original
    | throw (IO.userError "accepted an event from a different parent input")
  let .error .invalidEvent ← Materialize.accept authority registration selection attempt
    input root root.id oldClaim { original with original := diagnostic }
    | throw (IO.userError "accepted a normalized event inconsistent with its original line")
  let .error .mismatchedBinding ← Materialize.accept authority registration selection attempt
    input root root.id oldClaim { original with origin := { original.origin with originStore := "grpc://wrong" } }
    | throw (IO.userError "accepted a mismatched origin store at the same ordinal")
  let .error .unauthorized ← Materialize.accept authority registration selection attempt
    input root root.id oldClaim { original with ordinal := 0 }
    | throw (IO.userError "accepted a positive under a diagnostic position in the same journal")
  let .error _ ← (Materialize.accept authority registration selection attempt input root root.id
    oldClaim { original with ordinal := 17 }).toBaseIO
    | throw (IO.userError "classified an unavailable journal position as a verified observation")

  let recoveredAuthority ← SQLite.openRegistry sqlite database (fun _ _ _ _ _ _ => pure false)
    (checkReport := some fun _ _ => throw (IO.userError "reconciliation consulted the producer"))
  let recovered ← SQLiteRealizationRegistration.openRegistration sqlite database 100 200
  let some #[result] ← Materialize.reconcile recoveredAuthority recovered selection attempt
    | throw (IO.userError "reconciliation did not read the retained canonical citation")
  let .ok #[(_, .ok (.registered recoveredKey)), (_, .ok (.registered _))] := result.registrations
    | throw (IO.userError "reconciliation did not recover a lost reply and complete an interrupted registration")
  check (result.canonical == canonical && recoveredKey == originalKey) "reconciliation changed the canonical intent"

  check ((← authority.submit parent.id "replacement" (.claim root.id 1 replacementClaim.worker)) ==
    .recorded (.assigned replacementClaim)) "could not replace the lost producer"
  let .error .unauthorized ← Materialize.accept authority registration selection attempt
    input root root.id oldClaim { original with ordinal := 17 }
    | throw (IO.userError "accepted a fresh old-epoch position")
  let .ok secondResult ← ParallelEvaluation.run input partition #[replacement] 1 1 polling (fun event => do
    let .ok (.accepted observed) ← Materialize.accept authority registration selection attempt input root
      root.id replacementClaim event | throw (IO.userError "rejected a compatible replacement")
    check (observed.canonical == canonical) "compatible replacement superseded the first citation"
    let .ok #[(_, .ok (.registered replay)), (_, .ok (.registered _))] := observed.registrations
      | throw (IO.userError "compatible replacement did not recover both registrations")
    check (replay == originalKey) "compatible replacement allocated a fresh realization")
    | throw (IO.userError "replacement inventory failed validation")
  check (!secondResult.allSuccessfulSeals) "inferred completion from a positive replacement"
  let some frontier ← authority.snapshot parent.id | throw (IO.userError "lost the parent")
  check (frontier.entries.all (·.terminal.isNone)) "streaming positives incorrectly settled the parent"

  let .ok (.accepted historical) ← Materialize.accept recoveredAuthority recovered selection attempt input root
    root.id oldClaim original | throw (IO.userError "exact historical receipt did not survive restart")
  check (historical.canonical == canonical && (← recovered.observe).size == 2)
    "historic replay lost an existing registration or created a duplicate"
  IO.println "Shard materialization registered early positives and recovered their original realization intents"

private abbrev ProducerJournal := Journal.Store ByteArray ByteArray ByteArray

private def typedAttempt : Journal.Attempt := ⟨77, 4⟩

private def typedInput : ParallelEvaluation.Input := { input with
  invocation := Materialize.parentId typedAttempt
  operation := some (ByteArray.mk (Array.replicate 32 7))
}

private def typedScope (chunk : Fin count) : SQLite.Obligation := ⟨s!"chunk-{chunk}", toString chunk.val⟩

private def typedWorker (chunk : Fin count) : IetsRun.Worker :=
  ⟨s!"journal-{chunk}", ⟨71, UInt64.ofNat chunk.val⟩, s!"grpc://store-{chunk}", s!"profile-{chunk}"⟩

private def missingName : List String := ["unobserved"]

private def typedConfig (partition : Geometry) (journal : ProducerJournal) (seed : Bool)
    (released : IO.Ref Bool) (manifest : IetsCoverage.Manifest) : IetsRun.Config String := {
  parentAttempt := typedAttempt
  input := typedInput
  root := manifest.root "request"
  geometry := partition
  chunkFor := fun obligation => do
    let chunk ← obligation.scope.toNat?
    if bound : chunk < partition.count then
      if typedScope ⟨chunk, bound⟩ == obligation then some ⟨chunk, bound⟩ else none
    else none
  initialScopes := some (partition.chunks.map typedScope)
  connect := fun identity => do
    let some chunk := partition.chunks.find? (fun chunk => (typedWorker chunk).authority == identity.authority)
      | return none
    let worker := typedWorker chunk
    let some source := identity.source | throw (IO.userError "typed worker route lost its source")
    let emitsJob := partition.owner jobName == chunk
    return some {
      openJournal := fun requested base => do
        check (seed || !emitsJob) "restart attempted to Start the already-settled shard"
        check (requested == ⟨worker.attempt, worker.profile⟩ && typedInput.profileBindingFrom source == some base)
          "typed Start received a mismatched profile or operation"
        match ← journal.begin worker.attempt source with
        | .conflict => return .error "worker attempt conflicts"
        | .replayed => return .ok (.admission .existing)
        | .created =>
          check seed "restarting the controller created an evaluator attempt"
          if emitsJob then
            check ((← journal.append worker.attempt 0 early.toUTF8) == .appended) "could not append positive"
          return .ok (.admission .admitted)
      reader := ⟨fun attempt offset limit => do
        if seed && !emitsJob && (← released.get) then
          let outcome ← journal.«seal» worker.attempt ⟨0, IetsJournal.encodeTerminal .completed⟩
          check (outcome == .sealed || outcome == .replayed) "could not finish the gated shard"
        journal.reader.readPage attempt offset limit⟩
      maxPageReports := some 1
    }
  select := selection
  settle := fun parent scope _ covered evidence successors =>
    pure (parent.root == manifest.root "request" && covered == scope.scope && evidence == "checked terminal journal" &&
      successors.isEmpty)
  complete := manifest.complete
  certify := fun observation => pure (manifest.certify observation)
  failedSelection := fun observation => (manifest.unsatisfied observation).map (fun name => (Lean.toJson name).compress)
  parallelism := 2
  pageReports := 1
  replayReports := 1
}

private def typedPhase (sqlite database : System.FilePath) (seed missing : Bool) : IO Unit := do
  let partition ← IO.ofExcept (geometry 2 2 1)
  let journal ← SQLiteJournal.openJournal sqlite database
  let registration ← SQLiteRealizationRegistration.openRegistration sqlite database 100 200
  let expected ← IO.ofExcept (Iets.parseLine early)
  let .ok job := expected.result | throw (IO.userError "expected the positive fixture")
  let manifest ← IO.ofExcept (if missing then IetsCoverage.Manifest.named #[missingName]
    else IetsCoverage.Manifest.create #[(jobName, job)])
  let released ← IO.mkRef false
  let config := typedConfig partition journal seed released manifest
  let opened ← IetsRun.openSQLite sqlite database config registration
  let positiveChunk := partition.owner jobName
  let positiveWorker := typedWorker positiveChunk
  let positiveScope := typedScope positiveChunk
  let settle := fun (settlePositive : Bool) => do
    let some frontier ← opened.authority.snapshot config.parent.id
      | throw (IO.userError "typed frontier disappeared")
    for entry in frontier.entries do
      let scope := entry.obligation
      unless (scope == positiveScope) == settlePositive do continue
      let some worker := entry.worker | throw (IO.userError "lost the retained assignment")
      let assignment : SQLite.Assignment := ⟨entry.epoch, worker⟩
      check ((← opened.authority.submit config.parent.id s!"settle {scope.id}"
        (.settle scope.id assignment scope.scope "checked terminal journal" #[])) == .recorded .settled)
        "could not record exact settlement"

  if seed then
    let startProfile := ParallelEvaluation.profileFor typedInput partition positiveChunk positiveWorker.profile
      positiveWorker.authority positiveWorker.originStore
    let nextInput := { typedInput with
      invocation := "next invocation"
      operation := some (ByteArray.mk (Array.replicate 32 42))
    }
    let nextProfile := ParallelEvaluation.profileFor nextInput partition positiveChunk positiveWorker.profile
      positiveWorker.authority positiveWorker.originStore
    let base := startProfile.binding typedInput.executable
    check (base == nextProfile.binding nextInput.executable &&
      Profiles.journalBinding base typedInput.operation != Profiles.journalBinding base nextInput.operation)
      "reusable worker profile conflated independent operations"
    for chunk in partition.chunks do
      let scope := typedScope chunk
      let .recorded (.assigned _) ← opened.claim s!"assign {scope.id}" scope.id 0 (typedWorker chunk)
        | throw (IO.userError "could not provision the fixed shard inventory")
    check ((← opened.close) == .notReady) "an active frontier supplied a seal"
    let .ok streamed ← opened.stream ⟨1000, IO.sleep 1, pure false⟩ (fun scope _ event observation => do
      let .accepted observed := observation | throw (IO.userError "fixture emitted an unexpected diagnostic")
      let .ok registrations := observed.registrations | throw (IO.userError "positive could not be materialized")
      check (scope == positiveScope && registrations.size == 2 &&
        registrations.all (fun (_, result) => match result with | .ok (.registered _) => true | _ => false))
        "typed callback failed to register both early realization requests"
      check ((← opened.close) == .notReady) "a committed positive sealed the active frontier"
      check ((← journal.«seal» event.origin.attempt ⟨1, IetsJournal.encodeTerminal .completed⟩) == .sealed)
        "could not seal the positive producer after registration"
      released.set true)
      | throw (IO.userError "typed frontier did not start")
    check (streamed.shards.size == 2 && streamed.allSuccessfulSeals)
      "the empty shard could not finish independently after the positive arrived"
    settle true
    IO.println "Typed Iets streaming committed positives before the other shard finished"
  else
    check ((← opened.close) == .notReady) "restart treated an open obligation as settled"
    let .ok resumed ← opened.stream ⟨1, pure (), pure false⟩ (fun _ _ _ _ =>
      throw (IO.userError "restart replayed a report from a retired obligation"))
      | throw (IO.userError "restart did not resume just the active part of the frontier")
    let #[remaining] := resumed.shards | throw (IO.userError "restart did not resume exactly one shard")
    check (remaining.origin.chunk != positiveChunk.val && resumed.allSuccessfulSeals)
      "restart did not recover the exact producer of the remaining obligation"
    settle false
    let wrongOperation := { typedInput with operation := some (ByteArray.mk (Array.replicate 32 9)) }
    let .error _ ← (IetsRun.openSQLite sqlite database { config with input := wrongOperation } registration).toBaseIO
      | throw (IO.userError "reopening replaced the parent's immutable operation token")
    let capped ← IetsRun.openSQLite sqlite database { config with replayReports := 0 } registration
    check ((← capped.close) == .replayBudgetExceeded ⟨positiveScope.id, 0, 1⟩)
      "a completed producer did not report its exact replay budget obstruction"
    check ((← capped.seals.observe config.parent.id).any (·.receipt.isNone))
      "replay budget exhaustion installed a terminal receipt"
    let misroute := { config with connect := fun identity => do
      let some calls ← config.connect identity | return none
      if identity.authority == positiveWorker.authority then return some calls
      let some source := identity.source | throw (IO.userError "missing fixture binding")
      return some { calls with reader := ⟨fun _ _ _ =>
        pure (.page ⟨⟨999, 999⟩, source, 0, #[], some ⟨0, IetsJournal.encodeTerminal .completed⟩⟩)⟩ } }
    let misrouted ← IetsRun.openSQLite sqlite database misroute registration
    check ((← misrouted.close) == .uncertified) "a wrong empty producer supplied coverage"
    let replayOnly (calls : ParallelEvaluation.Calls String) : ParallelEvaluation.Calls String :=
      { calls with openJournal := fun _ _ => throw (IO.userError "a larger replay budget relaunched a producer") }
    let raised ← IetsRun.openSQLite sqlite database
      { config with connect := fun identity => Option.map replayOnly <$> config.connect identity } registration
    let .sealed receipt ← raised.close | throw (IO.userError "the larger budget did not close the retained parent")
    let children ← match receipt.outcome with
      | .succeeded coverage =>
        check (!missing) "a missing required positive closed successfully"
        pure coverage.children
      | .unsatisfied reason children =>
        check (missing && reason == (Lean.toJson missingName).compress) "the unmet receipt changed the required name"
        pure children
      | .partialFailure => throw (IO.userError "a full settled replay was classified as aborted execution")
    let offlineConfig : IetsRun.Config String := { config with
      connect := fun _ => throw (IO.userError "an exact seal replay consulted a producer") }
    let offline ← IetsRun.openSQLite sqlite database offlineConfig registration
    check (children.size == 2 && (← offline.close) == .replayed receipt)
      "close did not retain both exact producers and replay the same receipt offline"
    let some view ← opened.seals.observe config.parent.id | throw (IO.userError "closed parent was unavailable")
    let .present citation := view.lookup manifest.member jobName | throw (IO.userError "closed view lost the job")
    let .unknown := view.lookup manifest.member missingName
      | throw (IO.userError "a positive manifest decision established absence")
    let producer ← IO.ofExcept (Materialize.Report.producer citation)
    check (producer.originStore == positiveWorker.originStore) "closure changed the retained artifact origin"
    let some #[recovered] ← opened.reconcile | throw (IO.userError "reopened controller lost the positive")
    let .ok registrations := recovered.registrations | throw (IO.userError "cannot recover retained intents")
    check (registrations.size == 2) "reopening lost a selected realization"
    for (intent, _) in registrations do
      let report ← IO.ofExcept (Materialize.SelectedIntent.report? intent)
      check (intent.origin.attempt == typedAttempt && report == citation) "recovered realization changed provenance"
      check (!(Materialize.SelectedIntent.report? { intent with ordinal := intent.ordinal + 1 }).isOk)
        "realization substituted a different producer ordinal"
    IO.println "Reopened Iets controller sealed exact journals and recovered the first citation"

def main : List String → IO Unit
  | [sqlite, database] => do
    run ⟨sqlite⟩ ⟨database⟩
    typedPhase ⟨sqlite⟩ ⟨database⟩ true false
    typedPhase ⟨sqlite⟩ ⟨database⟩ false false
    typedPhase ⟨sqlite⟩ ⟨database ++ ".unmet"⟩ true true
    typedPhase ⟨sqlite⟩ ⟨database ++ ".unmet"⟩ false true
  | ["typed-seed", sqlite, database] => typedPhase ⟨sqlite⟩ ⟨database⟩ true false
  | ["typed-close", sqlite, database] => typedPhase ⟨sqlite⟩ ⟨database⟩ false false
  | ["typed-seed-missing", sqlite, database] => typedPhase ⟨sqlite⟩ ⟨database⟩ true true
  | ["typed-close-missing", sqlite, database] => typedPhase ⟨sqlite⟩ ⟨database⟩ false true
  | _ => throw (IO.userError "expected [typed-seed|typed-close|typed-seed-missing|typed-close-missing] SQLITE DATABASE")
