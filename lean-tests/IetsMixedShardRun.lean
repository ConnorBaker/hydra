import HydraEvaluationShardSQLite.IetsRun.Audit
import HydraEvaluationShardSQLite.IetsCoverage
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationSQLite.Journal

open Lean Hydra.Controller Hydra.Evaluator
open Hydra.Controller.ShardAuthority

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def leaf := r#"{"attrPath":["leaf"],"drvPath":"leaf.drv","outputs":{"out":null}}"#
private def retiredLeaf := r#"{"attrPath":["retired"],"drvPath":"retired.drv","outputs":{"out":null}}"#

private def inventory (children : Array String) (chunks := 1) (chunk := 0) (depth := 1)
    (path : List String := []) : ByteArray :=
  (Json.mkObj [("kind", toJson "branchInventory"), ("version", toJson (1 : Nat)),
    ("attrPath", toJson path), ("attrs", toJson children), ("chunks", toJson chunks),
    ("chunk", toJson chunk), ("chunkDepth", toJson depth)]).compress.toUTF8

private def run (sqlite database : System.FilePath) (contradiction : Bool) : IO Unit := do
  let partition ← IO.ofExcept (ShardPlanner.geometry 1 1 1)
  let some chunk := partition.chunks[0]? | throw (IO.userError "missing singleton chunk")
  let parentAttempt : Journal.Attempt := ⟨7, 0⟩
  let worker : IetsRun.Worker := ⟨"mixed origin", ⟨7, 1⟩, "grpc://origin", "profile"⟩
  let input : ParallelEvaluation.Input := {
    invocation := Materialize.parentId parentAttempt
    snapshot := "snapshot".toUTF8
    context := "trusted checker settings".toUTF8
    source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-snapshot/jobs.nix"
    executable := "/nix/store/test/bin/iets"
    operation := some ⟨Array.replicate 32 42⟩
    inventoryRowLimit := some 2
  }
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[["leaf"]])
  let root := manifest.root "scope"
  let origin := ParallelEvaluation.attributionFor input chunk worker.attempt worker.profile worker.authority worker.originStore
  let stable := JournalBinding.Identity.ofAttempt origin.authority origin.attempt origin.originStore origin.binding
  let journal ← SQLiteJournal.openJournal sqlite database
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite database 7 12
  let config : IetsRun.Config String := {
    parentAttempt, input, root
    geometry := partition
    chunkFor := fun scope => if scope == root then some chunk else none
    connect := fun identity => pure <| if identity != stable then none else some {
      openJournal := fun request binding => do
        check (request == ⟨worker.attempt, worker.profile⟩ && input.profileBindingFrom origin.binding == some binding)
          "mixed Start changed its exact binding"
        match ← journal.begin worker.attempt origin.binding with
        | .replayed => return .ok (.admission .existing)
        | .conflict => return .error "fixture binding conflicts"
        | .created =>
          let children := if contradiction then #[] else #["leaf"]
          check ((← journal.append worker.attempt 0 (inventory children)) == .appended) "could not append inventory"
          check ((← journal.append worker.attempt 1 leaf.toUTF8) == .appended) "could not append positive"
          return .ok (.admission .admitted)
      reader := journal.reader
      maxPageReports := some 1 }
    select := fun name _ => if name == ["leaf"] then #["out"] else #[]
    settle := fun _ scope _ covered _ children => pure (scope == root && covered == root.scope && children.isEmpty)
    mixedManifest := some manifest
    complete := manifest.complete
    certify := fun observed => pure (manifest.certify observed)
    parallelism := 1
    pageReports := 1
    replayReports := 2
  }
  let service ← IetsRun.openSQLite sqlite database config registrations
  let .recorded (.assigned assignment) ← service.claim "claim" root.id 0 worker
    | throw (IO.userError "the configured mixed worker did not acquire its scope")
  let firstEvent ← IO.mkRef (none : Option ParallelEvaluation.Event)
  let polling : Remote.Polling := ⟨1, pure (), pure false⟩
  let .ok streamed ← service.stream polling (fun _ _ event observation => do
    let .accepted observed := observation | throw (IO.userError "the mixed callback did not receive its positive")
    let .ok #[(_, .ok (.registered _))] := observed.registrations
      | throw (IO.userError "positive registration did not commit before the terminal marker")
    check (event.ordinal == 1 && observed.canonical.ordinal == 1)
      "the mixed callback renumbered the job after the leading branch"
    firstEvent.set (some event)
    check ((← service.close) == .notReady) "positive registration closed an unsettled shard"
    check ((← journal.«seal» worker.attempt ⟨2, IetsJournal.encodeTerminal .completed⟩) == .sealed)
      "could not close the mixed child journal")
    | throw (IO.userError "configured mixed streaming failed")
  check (streamed.allSuccessfulSeals && streamed.shards[0]?.any (·.cursor.next == 2))
    "the cursor did not account for the complete mixed stream"
  let some event ← firstEvent.get | throw (IO.userError "positive callback did not observe its first event")
  let .error .unauthorized ← Materialize.accept service.authority registrations config.select parentAttempt input
    root root.id assignment { event with ordinal := 0 }
    | throw (IO.userError "a leading inventory supplied a positive at its physical ordinal")
  let drifted := { config with input := { input with inventoryRowLimit := none } }
  let .error _ ← (IetsRun.openSQLite sqlite database drifted registrations).toBaseIO
    | throw (IO.userError "the retained parent reopened with ordinary report encoding")
  let changed ← IO.ofExcept (IetsCoverage.Manifest.named #[["other"]])
  let .error _ ← (IetsRun.openSQLite sqlite database { config with mixedManifest := some changed }
    registrations).toBaseIO
    | throw (IO.userError "a different mixed selection reopened the same retained request")
  let reopenedRegistration ← SQLiteRealizationRegistration.openRegistration sqlite database 7 12
  let reopened ← IetsRun.openSQLite sqlite database config reopenedRegistration
  let some #[recovered] ← reopened.reconcile | throw (IO.userError "the original positive could not be reconciled")
  check (recovered.canonical.ordinal == 1) "reopening changed the first positive citation"
  let .ok replayed ← reopened.stream polling | throw (IO.userError "the reopened shard could not replay its mixed stream")
  check (replayed.allSuccessfulSeals && replayed.shards[0]?.any (·.started == some .existing) &&
    (← reopenedRegistration.observe).size == 1) "mixed replay restarted evaluation or duplicated a realization"
  let .recorded .settled ← reopened.authority.submit config.parent.id "settle"
      (.settle root.id assignment root.scope "replayed complete child" #[])
    | throw (IO.userError "the exact mixed settlement was refused")
  let outcome ← reopened.close
  match outcome with
  | .sealed ⟨_, .succeeded _⟩ => check (!contradiction) "a contradictory inventory admitted a parent seal"
  | .uncertified => check contradiction "a consistent mixed inventory could not close the finite request"
  | _ => throw (IO.userError "the parent reported an unexpected outcome")
  let some view ← reopened.seals.observe config.parent.id | throw (IO.userError "the reopened parent disappeared")
  let .present positive := view.lookup manifest.member ["leaf"] | throw (IO.userError "the parent lost the early positive")
  let .unknown := view.lookup manifest.member ["missing"] | throw (IO.userError "the finite workflow inferred absence")
  check (positive.ordinal == 1 && (← reopenedRegistration.observe).size == 1)
    "terminal replay modified the early realization citation"

private inductive AncestorFixture where
  | full
  | omitted
  | unobserved
  deriving BEq

private def agreeOnRoot (sqlite database : System.FilePath) (depth : UInt32) (different : Bool)
    (leafAlsoBranch := false) (omitPrior := false) (ancestor := AncestorFixture.full)
    (selectPositive := true) (retiredDiagnostic := false) : IO Unit := do
  let partition ← IO.ofExcept (ShardPlanner.geometry 2 2 depth)
  let parentAttempt : Journal.Attempt := ⟨14, 0⟩
  let input : ParallelEvaluation.Input := {
    invocation := Materialize.parentId parentAttempt
    snapshot := "common snapshot".toUTF8
    context := "common reported settings".toUTF8
    source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-snapshot/jobs.nix"
    executable := "/nix/store/test/bin/iets"
    operation := some ⟨Array.replicate 32 19⟩
    inventoryRowLimit := some 2
  }
  let manifest ← IO.ofExcept (IetsCoverage.Manifest.named #[["leaf"]])
  let root := manifest.root "request"
  let scopeFor := fun (chunk : Fin partition.count) => (⟨s!"shard-{chunk}", toString chunk.val⟩ : SQLite.Obligation)
  let workerFor := fun (chunk : Fin partition.count) =>
    (⟨s!"worker-{chunk}", ⟨14, chunk.val.toUInt64 + 1⟩, s!"grpc://store-{chunk}", s!"profile-{chunk}"⟩ : IetsRun.Worker)
  let priorWorker := fun chunk =>
    { (workerFor chunk) with attempt := ⟨14, chunk.val.toUInt64 + 10⟩ }
  let originOf := fun chunk (worker : IetsRun.Worker) =>
    ParallelEvaluation.attributionFor input chunk worker.attempt worker.profile worker.authority worker.originStore
  let matchesRoute := fun identity chunk worker =>
    let origin := originOf chunk worker
    (JournalBinding.Identity.ofAttempt origin.authority origin.attempt origin.originStore origin.binding) == identity
  let journal ← SQLiteJournal.openJournal sqlite database
  let registrations ← SQLiteRealizationRegistration.openRegistration sqlite database 12 20
  let starts ← IO.mkRef (#[] : Array Journal.Attempt)
  let counted : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun attempt offset limit => do
    if offset == 0 then starts.modify (·.push attempt)
    journal.reader.readPage attempt offset limit⟩
  let config : IetsRun.Config String := {
    parentAttempt, input, root
    geometry := partition
    initialScopes := some (partition.chunks.map scopeFor)
    chunkFor := fun scope => partition.chunks.find? (fun chunk => scopeFor chunk == scope)
    connect := fun identity => pure <| if partition.chunks.any (fun chunk =>
        matchesRoute identity chunk (workerFor chunk) || matchesRoute identity chunk (priorWorker chunk))
      then some { openJournal := fun _ _ => throw (IO.userError "parent replay contacted Start"), reader := counted }
      else none
    select := fun _ _ => #["out"]
    settle := fun _ obligation _ covered _ children => pure (obligation.scope == covered && children.isEmpty)
    mixedManifest := some manifest
    complete := manifest.complete
    certify := fun observation => pure (manifest.certify observation)
    failedSelection := fun observation => (manifest.unsatisfied observation).map (Lean.toJson · |>.compress)
    parallelism := 2
    pageReports := 1
    replayReports := 2
  }
  let service ← IetsRun.openSQLite sqlite database config registrations
  for chunk in partition.chunks do
    let scope := scopeFor chunk
    let origin := originOf chunk (workerFor chunk)
    let replaced := (omitPrior || retiredDiagnostic) && partition.owner ["retired"] == chunk
    if replaced then
      let .recorded (.assigned initial) ← service.claim s!"prior-{chunk}" scope.id 0 (priorWorker chunk)
        | throw (IO.userError "could not claim the superseded assignment")
      let previous := originOf chunk (priorWorker chunk)
      check ((← journal.begin previous.attempt previous.binding) == .created)
        "could not initialize the superseded journal"
      check ((← journal.append previous.attempt 0 (inventory #["leaf", "retired"] 2 chunk.val depth.toNat)) ==
          .appended) "could not append the superseded branch inventory"
      check ((← journal.append previous.attempt 1 retiredLeaf.toUTF8) == .appended)
        "could not append the superseded positive"
      let report ← IO.ofExcept (Iets.parseLine retiredLeaf)
      let .ok (.accepted _) ← Materialize.accept service.authority registrations config.select parentAttempt input
        root scope.id initial ⟨previous, 1, report, retiredLeaf⟩
        | throw (IO.userError "could not retain the superseded positive")
    let .recorded (.assigned assignment) ← service.claim s!"assign-{chunk}" scope.id
        (if replaced then 1 else 0) (workerFor chunk)
      | throw (IO.userError "could not assign observed branch")
    check ((← journal.begin origin.attempt origin.binding) == .created) "could not initialize observed branch"
    let emitsJob := partition.owner ["leaf"] == chunk
    let children := if retiredDiagnostic then #["leaf", "retired"]
      else if emitsJob || !different then #["leaf"] else #[]
    let mut ordinal := 0
    if ancestor != .full && !emitsJob then
      check ((← journal.append origin.attempt ordinal (inventory #[] 2 chunk.val depth.toNat ["retired"])) ==
        .appended) "could not record the descendant with no frame at its ancestor in this journal"
      ordinal := ordinal + 1
    else if ancestor != .unobserved then
      check ((← journal.append origin.attempt ordinal (inventory children 2 chunk.val depth.toNat)) == .appended)
        "could not record the branch inventory"
      ordinal := ordinal + 1
    if retiredDiagnostic && replaced then
      let diagnostic := r#"{"attrPath":["retired"],"fatal":false,"error":"unrelated to leaf"}"#
      check ((← journal.append origin.attempt ordinal diagnostic.toUTF8) == .appended)
        "could not record the replacement diagnostic"
      ordinal := ordinal + 1
    if emitsJob && selectPositive then
      check ((← journal.append origin.attempt ordinal leaf.toUTF8) == .appended) "could not append the observed leaf"
      let report ← IO.ofExcept (Iets.parseLine leaf)
      let .ok (.accepted _) ← Materialize.accept service.authority registrations config.select parentAttempt input
        root scope.id assignment ⟨origin, ordinal, report, leaf⟩
        | throw (IO.userError "could not register the first positive at its physical ordinal")
      ordinal := ordinal + 1
    if leafAlsoBranch && !emitsJob then
      check ((← journal.append origin.attempt ordinal (inventory #[] 2 chunk.val depth.toNat ["leaf"])) == .appended)
        "could not record the other shard's inventory at the positive path"
      ordinal := ordinal + 1
    check ((← journal.«seal» origin.attempt ⟨ordinal, IetsJournal.encodeTerminal .completed⟩) == .sealed)
      "could not seal the observed child"
    let .recorded .settled ← service.authority.submit config.parent.id s!"settle-{chunk}"
      (.settle scope.id assignment scope.scope "exact replay" #[])
      | throw (IO.userError "could not settle the finished child")
  let conflicting := (depth == 2 && (different || ancestor == .omitted)) || leafAlsoBranch || omitPrior
  if !selectPositive && !conflicting then
    -- Even a permissive grant cannot substitute for the missing journal row.
    let permissive ← IetsRun.openSQLite sqlite database
      { config with certify := fun _ => pure (some manifest.evidence), failedSelection := fun _ => none }
      registrations
    check ((← permissive.close) == .uncertified) "a completed journal alone certified a missing selection"
  starts.set #[]
  match ← service.close with
  | .sealed ⟨_, .succeeded _⟩ =>
    check (!conflicting && selectPositive) "an incompatible branch observation admitted coverage"
  | .sealed ⟨_, .unsatisfied reason citations⟩ =>
    check (reason == (toJson ["leaf"]).compress && citations.size == 2) "unmet selection lost its child evidence"
    check (!conflicting && !selectPositive) "an incompatible descendant frame admitted terminal failure"
  | .uncertified => check conflicting "independent or agreeing root inventories were rejected"
  | _ => throw (IO.userError "unexpected terminal receipt for observed branches")
  unless conflicting do
    let attempts ← starts.get
    check (attempts.size == 2 && partition.chunks.all (fun chunk => attempts.contains (workerFor chunk).attempt))
      "manifest verification did not use one terminal replay per current worker"
  let some view ← service.seals.observe config.parent.id | throw (IO.userError "the parent disappeared")
  let .unknown := view.lookup manifest.member ["retired", "unreported"]
    | throw (IO.userError "inventory comparison implied absence")
  if selectPositive then
    let .present positive := view.lookup manifest.member ["leaf"] | throw (IO.userError "lost admitted positive")
    let expectedOrdinal := if ancestor == .unobserved then 0 else 1
    let expectedCount := if omitPrior || retiredDiagnostic then 2 else 1
    check (positive.ordinal == expectedOrdinal && (← registrations.observe).size == expectedCount)
      "closure changed the positive citation"
  else
    check (view.canonical.isEmpty && (← registrations.observe).isEmpty) "the frame supplied unexpected positive evidence"
  let expectedAudit := selectPositive && !conflicting && ancestor == .full && !retiredDiagnostic
  let inspected ← service.auditPartition
  check (inspected.isSome == expectedAudit && (← config.auditExisting sqlite database) == inspected)
    "a static partition audit disagreed with its replay evidence"
  if let some counts := inspected then
    check (counts == ⟨2, 1, 0⟩) "audit counts included inventory rows"
    let restricted := { config with replayReports := 1 }
    check (← restricted.auditExisting sqlite database).isNone "an exhausted replay budget supplied coverage"
    let offline : IetsRun.Config String := { config with connect := fun _ => pure none }
    check (← offline.auditExisting sqlite database).isNone "an unavailable shard supplied coverage"
  let some after ← service.seals.observe config.parent.id | throw (IO.userError "lost the parent after audit")
  check (after.receipt == view.receipt && after.canonical == view.canonical && after.physical == view.physical)
    "auditing changed a finite receipt or accepted positive"
  if omitPrior || retiredDiagnostic then
    let .present previous := view.lookup manifest.member ["retired"]
      | throw (IO.userError "closure lost the superseded positive")
    check (previous.assignment.epoch == 1) "the first positive citation changed after replacement"

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLITE DATABASE")
  run ⟨sqlite⟩ ⟨database⟩ false
  run ⟨sqlite⟩ ⟨database ++ ".conflict"⟩ true
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".missing"⟩ 2 false (selectPositive := false)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".shared"⟩ 2 false
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".disjoint"⟩ 1 true
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".different"⟩ 2 true
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".leaf-branch"⟩ 2 false (leafAlsoBranch := true)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".superseded-positive"⟩ 2 false (omitPrior := true)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".superseded-diagnostic"⟩ 2 false (retiredDiagnostic := true)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".excluded-frame"⟩ 2 false (ancestor := .omitted) (selectPositive := false)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".excluded-frame-with-positive"⟩ 2 false (ancestor := .omitted)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".uncovered-frame"⟩ 1 false (ancestor := .omitted)
  agreeOnRoot ⟨sqlite⟩ ⟨database ++ ".unobserved-ancestor"⟩ 2 false (ancestor := .unobserved)
  IO.println "Configured mixed shard replay preserves positive ordinals and withholds contradictory closure"
