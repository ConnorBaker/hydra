import HydraEvaluationShards.ShardAuthority.Materialize
import HydraEvaluationShardSQLite.Sealing
import HydraEvaluationShardSQLite.Delegation
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationSQLite.Journal

open Hydra.Controller.ShardAuthority.SQLite
open Hydra.Controller.ShardAuthority

/-! Exercise the authority, producer journal, and intent registry across four independent
controller processes. The producer rows and scope certificates are fixtures. -/

private abbrev Realizations :=
  Hydra.Controller.RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt
    (List String) String ByteArray

private abbrev ProducerJournal := Hydra.Evaluator.Journal.Store ByteArray ByteArray ByteArray

private def parentAttempt : Hydra.Evaluator.Journal.Attempt := ⟨77, 0⟩

private def parent : Parent :=
  ⟨Materialize.parentId parentAttempt, "published immutable inputs",
    ⟨"root", "early,left,right,missing"⟩⟩

private def left : Obligation := ⟨"left shard", "left"⟩
private def right : Obligation := ⟨"right shard", "right"⟩

private def abandoned : Parent :=
  { parent with id := "abandoned parent", root := ⟨"empty scope", ""⟩ }

private def missingPositive : Parent :=
  { parent with id := "parent missing a persisted positive", root := ⟨"omitted positive", "hidden"⟩ }

private def emptyParent (id : String) : Parent :=
  { parent with id, root := ⟨"empty report journal", "empty-discovery"⟩ }

private def wrongEmpty : Parent := emptyParent "empty journal with rebound source"
private def exactEmpty : Parent := emptyParent "empty journal with exact source"
private def unmetParent : Parent :=
  { (emptyParent "parent whose finite request is unmet") with
    root := ⟨"finite selection journal", "required"⟩ }
private def fixtureAuthority : String := "configured evaluator"

private def childBinding (bound : Parent) (scope : Obligation) (epoch : Nat) : ByteArray :=
  (Lean.toJson (bound, scope, epoch)).compress.toUTF8

private def assignmentFor (bound : Parent) (scope : Obligation)
    (attempt : Hydra.Evaluator.Journal.Attempt) (epoch : Nat) : Assignment :=
  let provisioned := JournalBinding.Identity.ofAttempt fixtureAuthority attempt "fixture store"
    (childBinding bound scope epoch)
  ⟨epoch, provisioned.worker⟩

private def oldChild : Assignment := assignmentFor parent parent.root ⟨77, 1⟩ 1
private def newChild : Assignment := assignmentFor parent parent.root ⟨77, 2⟩ 2
private def leftChild : Assignment := assignmentFor parent left ⟨77, 3⟩ 1
private def rightChild : Assignment := assignmentFor parent right ⟨77, 4⟩ 1
private def abandonedChild : Assignment := assignmentFor abandoned abandoned.root ⟨79, 3⟩ 1
private def missingChild : Assignment := assignmentFor missingPositive missingPositive.root ⟨78, 1⟩ 1
private def wrongEmptyChild : Assignment := assignmentFor wrongEmpty wrongEmpty.root ⟨79, 1⟩ 1
private def exactEmptyChild : Assignment := assignmentFor exactEmpty exactEmpty.root ⟨79, 2⟩ 1
private def unmetChild : Assignment := assignmentFor unmetParent unmetParent.root ⟨79, 4⟩ 1

private def early : Report :=
  ⟨parent, parent.root.id, oldChild, 4, ["early", "output"], "normalized early derivation"⟩

private def repeatedEarly : Report :=
  { early with assignment := newChild, ordinal := 0 }

private def leftReport : Report :=
  ⟨parent, left.id, leftChild, 0, ["left", "output"], "normalized left derivation"⟩

private def rightReport : Report :=
  ⟨parent, right.id, rightChild, 0, ["right", "output"], "normalized right derivation"⟩

private def missingReport : Report :=
  ⟨missingPositive, missingPositive.root.id, missingChild, 0, ["hidden", "output"],
    "normalized output missing from the authority"⟩

private def coveredNames (scope : String) : List String :=
  if scope.isEmpty then [] else scope.splitOn ","

private def certificate (scope : Obligation) (claim : Assignment) : String :=
  s!"drained and certified {scope.id} at epoch {claim.epoch}"

private def verifySettlement : CheckSettlement := fun bound original assignment covered proof children => do
  return bound.input == parent.input && proof == certificate original assignment &&
    Ledger.partitionsNames coveredNames original covered children

private def verifyReport : CheckReport := fun original report => do
  let some first := report.name.head? | return false
  return report.parent == parent && (coveredNames original.scope).contains first

private def roster : Ledger.Roster := ⟨parent, "finite names v1", [
    (parent.root.id, oldChild.worker), (parent.root.id, newChild.worker),
    (left.id, leftChild.worker), (right.id, rightChild.worker)]⟩

private def openAuthority (sqlite database : String) : IO Registry :=
  openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some verifyReport) (roster := some roster)

private def check (condition : Prop) [Decidable condition] (failure : String) : IO Unit := do
  unless condition do throw (IO.userError failure)

private def observed (report : Report) : ByteArray :=
  (Lean.toJson (report.name, report.fact)).compress.toUTF8

private def project (event : ByteArray) : Option (List String × String) := do
  let text ← String.fromUTF8? event
  let payload ← (Lean.Json.parse text).toOption
  (Lean.fromJson? payload).toOption

private def namedDiagnostic : ByteArray := "named diagnostic explicitly covered by policy".toUTF8
private def success : ByteArray := "producer completed".toUTF8

private def complete (allowDiagnostic : Bool) (events : Array ByteArray) (outcome : ByteArray) : Bool :=
  outcome == success &&
    events.all (fun event => (project event).isSome || (allowDiagnostic && event == namedDiagnostic))

private def writeProducer (journal : ProducerJournal) (attempt : Hydra.Evaluator.Journal.Attempt)
    (bound : Parent) (scope : Obligation) (assignment : Assignment) (events : Array ByteArray)
    (finish : Bool := true) (sourceOverride : Option ByteArray := none) : IO Unit := do
  let source := sourceOverride.getD (childBinding bound scope assignment.epoch)
  check ((← journal.begin attempt source) = .created)
    s!"could not open producer journal for {scope.id} at epoch {assignment.epoch}"
  for ordinal in [:events.size] do
    check ((← journal.append attempt ordinal events[ordinal]!) = .appended)
      s!"could not append producer row {ordinal} for {scope.id}"
  if finish then
    check ((← journal.seal attempt ⟨events.size, success⟩) = .sealed)
      s!"could not seal the producer journal for {scope.id}"

private def openProducer (sqlite database : String) : IO ProducerJournal :=
  Hydra.Evaluator.SQLiteJournal.openJournal ⟨sqlite⟩ ⟨database⟩

private def coverageEvidence : String := "certified root name coverage for this input binding"

private def member (bound : Parent) (evidence : String) (name : List String) : Bool :=
  evidence == coverageEvidence && (coveredNames bound.root.scope).any (fun first => name.head? == some first)

private def resolve (journal : ProducerJournal) (authority : String) (identity : JournalBinding.Identity) :
    IO (Option (Hydra.Evaluator.Journal.Reader ByteArray ByteArray ByteArray)) :=
  pure (if identity.authority == authority then some journal.reader else none)

private def openSealing (sqlite database : String) (journal : ProducerJournal)
    (allowDiagnostic : Bool := true) (pin : Option Ledger.Roster := some roster) : IO Sealing.Store :=
  Sealing.openStore ⟨sqlite⟩ ⟨database⟩ (roster := pin) fun observation => do
    let replay bound scope assignment :=
      Sealing.replay (resolve journal fixtureAuthority) bound scope assignment
        1 (complete allowDiagnostic) project
    if observation.frontier.parent == missingPositive then
      let some child ← replay missingPositive missingPositive.root missingChild | return none
      return some ⟨coverageEvidence, #[child]⟩
    if observation.frontier.parent == wrongEmpty then
      let some child ← replay wrongEmpty wrongEmpty.root wrongEmptyChild | return none
      return some ⟨coverageEvidence, #[child]⟩
    if observation.frontier.parent == exactEmpty then
      let some child ← replay exactEmpty exactEmpty.root exactEmptyChild | return none
      return some ⟨coverageEvidence, #[child]⟩
    unless observation.frontier.parent == parent do return none
    let some rootReplay ← replay parent parent.root newChild | return none
    let some leftReplay ← replay parent left leftChild | return none
    let some rightReplay ← replay parent right rightChild | return none
    return some ⟨coverageEvidence, #[rootReplay, leftReplay, rightReplay]⟩

private def unmetReason : String := "The required named output was not selected"

private def unmetReceipt : Sealing.Receipt :=
  ⟨unmetParent, .unsatisfied unmetReason #[⟨unmetParent.root.id, unmetChild, 79, 4, 1⟩]⟩

private def openUnmet (sqlite database : String) (journal : ProducerJournal)
    (authority := fixtureAuthority) (maxReports : Option Nat := none) : IO Sealing.Store :=
  Sealing.openDecisionStore ⟨sqlite⟩ ⟨database⟩ fun observation => do
    unless observation.frontier.parent == unmetParent && observation.canonical.isEmpty do
      return .pending
    let some replay ← Sealing.replay (resolve journal authority) unmetParent unmetParent.root unmetChild
        1 (complete true) project maxReports | return .pending
    return .unsatisfied unmetReason #[replay]

private def observe (sealing : Sealing.Store) (bound : Parent) : IO Sealing.Observation := do
  let some observation ← sealing.observe bound.id
    | throw (IO.userError s!"a reopened controller lost the observation for {bound.id}")
  return observation

private def checkLookup (observation : Sealing.Observation) (name : List String)
    (holds : Sealing.Lookup → Bool) (failure : String) : IO Unit :=
  check (holds (observation.lookup member name) = true) failure

private def bindScope (registry : Registry) (bound : Parent) (scope : Obligation)
    (assignment : Assignment) : IO Unit := do
  check ((← registry.submit bound.id s!"claim/{scope.id}/{assignment.epoch}"
      (.claim scope.id (assignment.epoch - 1) assignment.worker)) = .recorded (.assigned assignment))
    s!"the authority did not grant {scope.id} at epoch {assignment.epoch}"

private def settleScope (registry : Registry) (bound : Parent) (scope : Obligation) (assignment : Assignment)
    (covered : String) (successors : Array Obligation := #[]) : IO Unit := do
  check ((← registry.submit bound.id s!"settle/{scope.id}"
      (.settle scope.id assignment covered (certificate scope assignment) successors)) = .recorded .settled)
    s!"the authority did not settle {scope.id}"

private def checkReports (registry : Registry) (expected : Array Report) : IO Unit := do
  let some reports ← registry.reports parent.id
    | throw (IO.userError "a reopened controller lost the parent report inventory")
  check (reports.size = expected.size ∧ expected.all reports.contains)
    s!"unexpected canonical reports: {repr reports}"

private def openRealizations (sqlite database : String) : IO Realizations :=
  Hydra.Controller.SQLiteRealizationRegistration.openRegistration ⟨sqlite⟩ ⟨database⟩ 1000 1050

private def intent (report : Report) : IO Materialize.SelectedIntent :=
  IO.ofExcept ((Materialize.intentFor parentAttempt report "debug@staging").mapError IO.userError)

private def checkEarlyIntent (realizations : Realizations) (citation : Report) : IO Unit := do
  check ((← realizations.ensure (← intent citation)) = .registered ⟨1000, 0⟩)
    "the same early selection did not retain its bound realization key"
  let #[(recorded, key)] ← realizations.observe
    | throw (IO.userError "replaying an early selection duplicated the realization intent")
  check (key = ⟨1000, 0⟩ ∧ recorded.origin = ⟨parentAttempt, early.name, "debug@staging"⟩ ∧
    recorded.ordinal = early.ordinal ∧ recorded.evidence = (Lean.toJson early).compress.toUTF8)
    "the realization intent lost its first accepted citation"

private def fails (action : IO α) (message : String) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError message)

private def runSql (sqlite database batch : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := sqlite, args := #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "--", database, batch] }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)

private def interrupt (sqlite database : String) (action : IO α) (table := "hydra_shard_history") : IO Unit := do
  let sql := runSql sqlite database
  for failure in ["RAISE(ABORT, 'interrupted joint history')", "RAISE(IGNORE)"] do
    sql s!"CREATE TRIGGER stop_history BEFORE INSERT ON {table}
      BEGIN SELECT {failure}; END;"
    try fails action "committed without a history entry"
    finally sql "DROP TRIGGER stop_history;"

private def staticPort (sqlite database : String) : IO Registry :=
  openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some verifyReport)

private def staticRead (sqlite database : String) : IO Checkpoint :=
  readStaticCheckpoint ⟨sqlite⟩ ⟨database⟩ parent #[right, left]

private def staticClaim : Command := .claim left.id 0 leftChild.worker

private def staticPrefix : Array Ledger.Committed :=
  #[.command "left" staticClaim (.assigned leftChild), .report leftReport leftReport]

-- A marker belongs to the successful creation, not to the opener. A
-- second unrostered handle can already exist before the partition does.
private def seedStatic (sqlite database : String) : IO Unit := do
  let writer ← staticPort sqlite database
  let other ← staticPort sqlite database
  let register := other.ensurePartition parent #[left, right]
  interrupt sqlite database register "hydra_shard_static_orders"
  check ((← writer.snapshot parent.id) = none) "failed order setup left a parent"
  check ((← register) = .created) "static partition creation failed"
  let read := staticRead sqlite database
  check ((← read).history = #[]) "new partition did not start with an empty order"
  let submit := writer.submit parent.id "left" staticClaim
  interrupt sqlite database submit "hydra_shard_static_history"
  check ((← submit) = .recorded (.assigned leftChild)) "failed history write changed the claim"
  let publish := writer.acceptReport leftReport
  interrupt sqlite database publish "hydra_shard_static_history"
  interrupt sqlite database publish "hydra_shard_report_receipts"
  check ((← writer.reports parent.id) = some #[]) "interrupted publication installed a citation"
  check ((← publish) = .recorded leftReport) "failed history write consumed the publication"
  let broken ← openRegistry ⟨sqlite⟩ ⟨database⟩ fun _ _ _ _ _ _ =>
    throw (IO.userError "settlement checker unavailable")
  fails (broken.submit parent.id "finish" (.settle left.id leftChild "left" "proof" #[]))
    "a verifier error became a refusal"
  check ((← read).history = staticPrefix) "unexpected initial static order"

private def recoverStatic (sqlite database : String) : IO Unit := do
  let writer ← staticPort sqlite database
  check ((← writer.ensurePartition parent #[right, left]) = .existing) "static restart lost the order"
  let read := staticRead sqlite database
  check ((← read).history = staticPrefix) "reopened static order changed"
  fails (readStaticCheckpoint ⟨sqlite⟩ ⟨database⟩ parent #[left]) "accepted a different descriptor"
  fails (readStaticCheckpoint ⟨sqlite⟩ ⟨database⟩ { parent with input := "drift" } #[left, right])
    "accepted another input"
  fails (readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster) "the static order acquired a dynamic roster"
  let replacement := assignmentFor parent left ⟨77, 5⟩ 2
  let change := Command.claim left.id 1 replacement.worker
  let repeated := { leftReport with assignment := replacement }
  check ((← writer.submit parent.id "replace" change) = .recorded (.assigned replacement))
    "static replacement did not commit"
  check ((← writer.acceptReport repeated) = .recorded leftReport) "replacement lost the first answer"
  check ((← writer.acceptReport { leftReport with ordinal := 1 }) = .unauthorized)
    "stale producer submitted another report"
  let stop := Command.abandon left.id replacement
  check ((← writer.submit parent.id "finish" stop) = .recorded .abandoned)
    "a verifier error consumed the operation"
  let assignRight := Command.claim right.id 0 rightChild.worker
  check ((← writer.submit parent.id "right" assignRight) = .recorded (.assigned rightChild))
    "other peer was not assigned"
  let settleRight := Command.settle right.id rightChild "right" (certificate right rightChild) #[]
  check ((← writer.submit parent.id "settle" settleRight) = .recorded .settled)
    "other peer did not settle"
  let seals ← Sealing.openDecisionStore ⟨sqlite⟩ ⟨database⟩ (fun _ => pure .pending)
  check ((← seals.seal parent) = .sealed ⟨parent, .partialFailure⟩) "static failure did not seal"
  let late := Command.claim right.id 1 rightChild.worker
  check ((← writer.submit parent.id "late" late) = .recorded .refused) "post-seal claim succeeded"
  check ((← writer.submit parent.id "late" late) = .replayed .refused) "lost refusal on retry"
  check ((← writer.submit parent.id "left" staticClaim) = .replayed (.assigned leftChild))
    "lost the previous assignment"
  check ((← writer.acceptReport leftReport) = .replayed leftReport) "lost the first receipt"
  check ((← writer.acceptReport repeated) = .replayed leftReport) "lost the later receipt"
  check ((← read).history = staticPrefix ++ #[
      .command "replace" change (.assigned replacement), .report repeated leftReport,
      .command "finish" stop .abandoned, .command "right" assignRight (.assigned rightChild),
      .command "settle" settleRight .settled, .command "late" late .refused])
    "a refusal, replacement or retry changed the static order"

-- Remove just the new schema before upgrading. Neither prior receipts
-- nor an empty legacy partition establish when order capture started.
private def legacyStatic (sqlite database : String) : IO Unit := do
  let empty := { parent with id := "legacy empty" }
  let old ← staticPort sqlite database
  for bound in [parent, empty] do
    check ((← old.ensurePartition bound #[left, right]) = .created) "legacy setup failed"
  check ((← old.submit parent.id "left" staticClaim) = .recorded (.assigned leftChild)) "legacy claim failed"
  check ((← old.acceptReport leftReport) = .recorded leftReport) "legacy report failed"
  runSql sqlite database "DROP TABLE hydra_shard_static_history; DROP TABLE hydra_shard_static_orders;"
  let upgraded ← staticPort sqlite database
  for bound in [parent, empty] do
    check ((← upgraded.ensurePartition bound #[right, left]) = .existing) "legacy static open failed"
    fails (readStaticCheckpoint ⟨sqlite⟩ ⟨database⟩ bound #[left, right]) "manufactured legacy order"
  check ((← upgraded.submit parent.id "left" staticClaim) = .replayed (.assigned leftChild))
    "legacy order upgrade lost the assignment"
  check ((← upgraded.acceptReport leftReport) = .replayed leftReport) "lost legacy publication"
  bindScope upgraded parent right rightChild
  check ((← upgraded.acceptReport rightReport) = .recorded rightReport) "legacy continuation failed"
  fails (staticRead sqlite database) "new receipts manufactured a legacy order"

private def firstClaim : Command := .claim parent.root.id 0 oldChild.worker

private def initialHistory : Array Ledger.Committed :=
  #[.command "claim/root/1" firstClaim (.assigned oldChild), .report early early]

-- Model an existing unconfigured root from before roster support.
-- Upgrade through the registry before opening the seal reader directly.
private def legacyUpgrade (sqlite database : String) : IO Unit := do
  let openLegacy := openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement
  let old ← openLegacy
  check ((← old.ensure abandoned) = .created) "legacy fixture did not create the root"
  bindScope old abandoned abandoned.root abandonedChild
  let close := Command.abandon abandoned.root.id abandonedChild
  check ((← old.submit abandoned.id "finish" close) = .recorded .abandoned) "legacy abandon failed"
  let seals := Sealing.openDecisionStore ⟨sqlite⟩ ⟨database⟩ (fun _ => pure .pending)
  check ((← (← seals).seal abandoned) = .sealed ⟨abandoned, .partialFailure⟩) "legacy seal failed"
  runSql sqlite database "DROP TABLE hydra_shard_history; DROP TABLE hydra_shard_rosters;"
  let upgraded ← openLegacy
  check ((← upgraded.ensure abandoned) = .existing) "upgrading changed the parent"
  check ((← upgraded.submit abandoned.id "finish" close) = .replayed .abandoned)
    "upgrading lost the original command receipt"
  check ((← (← seals).seal abandoned) = .replayed ⟨abandoned, .partialFailure⟩)
    "upgrading lost the historical seal"
  fails (readCheckpoint ⟨sqlite⟩ ⟨database⟩ { roster with parent := abandoned })
    "upgrading manufactured an order for legacy receipts"

private def seed (sqlite database : String) : IO Unit := do
  legacyUpgrade sqlite (database ++ ".legacy")
  legacyStatic sqlite (database ++ ".legacy-static")
  seedStatic sqlite (database ++ ".static")
  let registry ← openAuthority sqlite database
  let journal ← openProducer sqlite database
  let consulted ← IO.mkRef false
  let legacy ← openRegistry ⟨sqlite⟩ ⟨database⟩
    (fun _ _ _ _ _ _ => do consulted.set true; return true)
    (checkReport := some fun _ _ => throw (IO.userError "legacy verifier saw a guarded report"))
  check ((← registry.ensure parent) = .created) "parent creation failed"
  check ((← legacy.ensure parent) = .conflict) "removed a roster"
  fails (legacy.submit parent.id "legacy" firstClaim) "an old writer bypassed the roster"
  fails (registry.submit parent.id "claim/root/1" (.claim parent.root.id 0 leftChild.worker))
    "the left worker acquired the root"
  let omitted := assignmentFor parent parent.root ⟨77, 5⟩ 1
  fails (registry.submit parent.id "claim/root/1" (.claim parent.root.id 0 omitted.worker))
    "an omitted producer acquired the root"
  interrupt sqlite database (registry.submit parent.id "claim/root/1" firstClaim)
  let before ← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster
  check (before.history.isEmpty ∧ before.frontier.entries.all (·.worker.isNone))
    "a claim survived an interrupted history insert"
  bindScope registry parent parent.root oldChild
  writeProducer journal ⟨77, 1⟩ parent parent.root oldChild
    (Array.replicate 4 namedDiagnostic |>.push (observed early)) (finish := false)
  check ((← legacy.acceptReport early) = .unauthorized) "an old handle added a report"
  fails (legacy.submit parent.id "old-seal" (.settle parent.root.id oldChild parent.root.scope "legacy" #[]))
    "an old handle settled a guarded obligation"
  check (!(← consulted.get)) "legacy verifier saw the guarded scope"
  interrupt sqlite database (registry.acceptReport early)
  let assigned ← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster
  check (assigned.canonical.isEmpty ∧ assigned.history = initialHistory.extract 0 1)
    "a report survived an interrupted history insert"
  check ((← registry.acceptReport early) = .recorded early) "could not accept the early report"
  checkEarlyIntent (← openRealizations sqlite database) early

  let registry ← openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some verifyReport)
  check ((← registry.ensure abandoned) = .created) "abandoned parent creation failed"
  bindScope registry abandoned abandoned.root abandonedChild
  let takeover ← openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement
    (roster := some { roster with parent := abandoned })
  check ((← takeover.ensure abandoned) = .conflict) "retrofitted a roster onto an old history"
  check ((← registry.submit abandoned.id "abandon/root" (.abandon abandoned.root.id abandonedChild)) =
    .recorded .abandoned) "the authority did not abandon the empty obligation"

  check ((← registry.ensure missingPositive) = .created) "omission case parent creation failed"
  bindScope registry missingPositive missingPositive.root missingChild
  writeProducer journal ⟨78, 1⟩ missingPositive missingPositive.root missingChild #[observed missingReport]
  settleScope registry missingPositive missingPositive.root missingChild "hidden"

  check ((← registry.ensure wrongEmpty) = .created) "wrong-source empty parent creation failed"
  bindScope registry wrongEmpty wrongEmpty.root wrongEmptyChild
  writeProducer journal ⟨79, 1⟩ wrongEmpty wrongEmpty.root wrongEmptyChild #[]
    (sourceOverride := some "unrelated immutable journal source".toUTF8)
  settleScope registry wrongEmpty wrongEmpty.root wrongEmptyChild "empty-discovery"

  check ((← registry.ensure exactEmpty) = .created) "exact-source empty parent creation failed"
  bindScope registry exactEmpty exactEmpty.root exactEmptyChild
  writeProducer journal ⟨79, 2⟩ exactEmpty exactEmpty.root exactEmptyChild #[]
  settleScope registry exactEmpty exactEmpty.root exactEmptyChild "empty-discovery"

  check ((← registry.ensure unmetParent) = .created) "unmet request parent creation failed"
  bindScope registry unmetParent unmetParent.root unmetChild
  writeProducer journal ⟨79, 4⟩ unmetParent unmetParent.root unmetChild #[namedDiagnostic]
  settleScope registry unmetParent unmetParent.root unmetChild "required"

private def replaceDuringReportCheck (registry : Registry) (sqlite database : String) : IO Unit := do
  let entered ← IO.Promise.new (α := Bool)
  let resume ← IO.Promise.new (α := Unit)
  let delayed ← openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some fun original report => do
    let valid ← verifyReport original report
    entered.resolve true
    let some () ← IO.wait resume.result? | throw (IO.userError "report verifier could not resume")
    return valid) (roster := some roster)
  let candidate := { early with ordinal := 5, name := ["right", "racing with replacement"] }
  let pending ← IO.asTask do
    try delayed.acceptReport candidate
    finally entered.resolve false
  let some true ← IO.wait entered.result? | throw (IO.userError "report verifier did not begin")
  try
    bindScope registry parent parent.root newChild
  finally
    resume.resolve ()
  check ((← IO.ofExcept (← IO.wait pending)) = .unauthorized)
    "a positive report checked before replacement committed under the fenced epoch"

private def advance (sqlite database : String) : IO Unit := do
  let registry ← openAuthority sqlite database
  let journal ← openProducer sqlite database
  let realizations ← openRealizations sqlite database
  checkReports registry #[early]
  let previous ← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster
  check (previous.history = initialHistory ∧ previous.canonical = #[early]) "joint seed order changed"
  for other in [{ roster with policy := "v2" }, { roster with members := roster.members.drop 1 }] do
    let altered ← openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some verifyReport)
      (roster := some other)
    fails (altered.snapshot parent.id) "observed the frontier through a different roster"
    fails (altered.reports parent.id) "observed reports through a different roster"
    check ((← altered.ensure parent) = .conflict) "changed the retained roster or policy"
    fails (readCheckpoint ⟨sqlite⟩ ⟨database⟩ other) "read a checkpoint under different bindings"
    fails (altered.submit parent.id "claim/root/2" (.claim parent.root.id 1 newChild.worker))
      "submitted through a mismatched handle"
    check ((← altered.acceptReport early) = .unauthorized) "replayed under a changed roster"
  replaceDuringReportCheck registry sqlite database
  checkReports registry #[early]
  check ((← registry.acceptReport early) = .replayed early)
    "historical exact report did not replay after replacing its worker"
  check ((← registry.acceptReport {early with fact := "changed report"}) = .conflict)
    "the same physical receipt accepted a changed report after replacement"
  check ((← registry.acceptReport {early with ordinal := 6, name := ["right", "stale"]}) =
    .unauthorized) "the old worker added fresh evidence after replacement"
  check ((← registry.acceptReport {repeatedEarly with fact := "incompatible replacement report"}) =
    .conflict) "a new physical receipt overwrote conflicting evidence for the same logical name"
  writeProducer journal ⟨77, 2⟩ parent parent.root newChild #[observed repeatedEarly, namedDiagnostic]
  let .recorded citation ← registry.acceptReport repeatedEarly
    | throw (IO.userError "the replacement could not reaffirm the known result")
  check (citation = early) "the replacement rebound the canonical citation"
  checkEarlyIntent realizations citation

  -- Distinct IDs cannot make overlapping scopes into a partition.
  for (op, covered, children) in [
      ("duplicate", "early,missing", #[left, ⟨"another", "left"⟩, right]),
      ("overlap", "early,missing,left", #[left, right]),
      ("omit", "early,missing", #[left]),
      ("repeat", "early,missing", #[{ left with scope := "left,left" }, right])] do
    let cmd := Command.settle parent.root.id newChild covered (certificate parent.root newChild) children
    check ((← registry.submit parent.id op cmd) = .recorded .refused) s!"accepted {op} settlement"
  settleScope registry parent parent.root newChild "early,missing" #[left, right]
  let replay := Command.settle parent.root.id newChild "early,missing" (certificate parent.root newChild) #[right, left]
  check ((← registry.submit parent.id s!"settle/{parent.root.id}" replay) = .replayed .settled)
    "a permutation of the same successors changed the receipt"
  check ((← registry.acceptReport {repeatedEarly with ordinal := 1, name := ["left", "too late"]}) =
    .unauthorized) "a settled predecessor admitted fresh positive evidence"
  fails (registry.submit parent.id "claim/left shard/1" (.claim left.id 0 rightChild.worker))
    "a deferred worker acquired its sibling's scope"
  bindScope registry parent left leftChild
  check ((← registry.acceptReport {leftReport with name := ["right", "out of scope"]}) =
    .unauthorized) "an otherwise valid worker could attest a name outside its scope"
  writeProducer journal ⟨77, 3⟩ parent left leftChild #[observed leftReport]
  check ((← registry.acceptReport leftReport) = .recorded leftReport) "the left successor lost its report"
  settleScope registry parent left leftChild "left"
  let sealing ← openSealing sqlite database journal
  check ((← sealing.seal parent) = .notReady) "a deferred successor did not block parent closure"
  let observation ← observe sealing parent
  checkLookup observation early.name (fun | .present report => report == early | _ => false)
    "a deferred successor suppressed an early positive"
  checkLookup observation ["missing", "output"] (fun | .unknown => true | _ => false)
    "an active frontier exposed absence before parent certification"

private def finish (sqlite database : String) : IO Unit := do
  let registry ← openAuthority sqlite database
  let journal ← openProducer sqlite database
  checkReports registry #[early, leftReport]
  bindScope registry parent right rightChild
  writeProducer journal ⟨77, 4⟩ parent right rightChild #[observed rightReport]
  check ((← registry.acceptReport rightReport) = .recorded rightReport) "the right successor lost its report"
  settleScope registry parent right rightChild "right"

  let unqualified ← openSealing sqlite database journal (pin := none)
  fails (unqualified.seal parent) "a legacy checker could seal a roster-bound parent"
  let withoutDiagnosticCoverage ← openSealing sqlite database journal (allowDiagnostic := false)
  check ((← withoutDiagnosticCoverage.seal parent) = .uncertified)
    "a producer exit marked successful hid a named diagnostic without a coverage witness"
  let sealing ← openSealing sqlite database journal
  let .sealed ⟨bound, .succeeded certified⟩ ← sealing.seal parent
    | throw (IO.userError "could not seal the fully drained and certified parent")
  let children : Array Sealing.Citation := #[⟨parent.root.id, newChild, 77, 2, 2⟩,
    ⟨left.id, leftChild, 77, 3, 1⟩, ⟨right.id, rightChild, 77, 4, 1⟩]
  check (bound = parent ∧ certified.evidence = coverageEvidence ∧
    certified.children.size = children.size ∧ children.all certified.children.contains)
    "the successful seal did not retain its full root binding and replay citations"
  let sealing := unqualified
  check ((← sealing.seal abandoned) = .sealed ⟨abandoned, .partialFailure⟩)
    "an abandoned obligation, even with empty scope, must seal only as partial failure"
  check ((← sealing.seal missingPositive) = .uncertified)
    "a complete producer replay hid a positive not accepted by the authority"
  check ((← sealing.seal wrongEmpty) = .uncertified)
    "a sealed report-free journal for the wrong source certified the assignment"
  checkLookup (← observe sealing wrongEmpty) ["empty-discovery", "job"]
    (fun | .unknown => true | _ => false) "an empty wrong-source journal exposed absence"
  let .sealed ⟨_, .succeeded emptyCoverage⟩ ← sealing.seal exactEmpty
    | throw (IO.userError "a correctly provisioned empty journal was not certified")
  check (emptyCoverage.children = #[⟨exactEmpty.root.id, exactEmptyChild, 79, 2, 0⟩])
    "an exact empty replay lost its provisioned attempt or terminal count"
  let incomplete ← Sealing.openDecisionStore ⟨sqlite⟩ ⟨database⟩ fun _ =>
    pure (.unsatisfied unmetReason #[])
  check ((← incomplete.seal unmetParent) = .uncertified)
    "a negative decision without exact child replay became terminal"
  let wrongRoute ← openUnmet sqlite database journal (authority := "misrouted evaluator")
  check ((← wrongRoute.seal unmetParent) = .uncertified)
    "a route without the provisioned journal became terminal"
  let overCap ← openUnmet sqlite database journal (maxReports := some 0)
  check ((← overCap.seal unmetParent) = .uncertified)
    "crossing the replay cap became terminal"
  check ((← observe overCap unmetParent).receipt.isNone)
    "an unexamined request closed before exact replay"
  let bounded ← openUnmet sqlite database journal (maxReports := some 1)
  check ((← bounded.seal unmetParent) = .sealed unmetReceipt)
    "an exact completed journal did not close the unmet finite request"
  checkLookup (← observe bounded unmetParent) ["required", "output"]
    (fun | .unknown => true | _ => false) "an unmet request manufactured absence"
  checkLookup (← observe sealing missingPositive) missingReport.name
    (fun | .unknown => true | _ => false) "an uncertified region exposed absence"

-- Change private snapshots, never the authority exercised by later retries.
-- The first and replacement producers return the same logical citation.
private def checkHistory (sqlite database : String) : IO Unit := IO.FS.withTempDir fun scratch => do
  let key := blob parent.id
  let saved := "hydra_shard_history"
  let receipts := "hydra_shard_receipts"
  let physical := "hydra_shard_report_receipts"
  let fork := fun name sql => do
    let path := scratch / name
    runSql sqlite database s!"VACUUM INTO '{path.toString.replace "'" "''"}';"
    runSql sqlite path.toString sql
    return path
  let checkFork := fun name sql => do
    let path ← fork name sql
    fails (readCheckpoint ⟨sqlite⟩ path roster) s!"accepted damaged checkpoint {name}"
  -- Exchange two positions within this parent, preserving all receipt keys.
  let swap := fun (left right : Nat) => s!"
    CREATE TEMP TABLE positions AS
      SELECT sequence AS original, row_number() OVER (ORDER BY sequence) AS position
      FROM {saved} WHERE parent={key};
    UPDATE {saved} SET sequence=-sequence
      WHERE sequence IN (SELECT original FROM positions WHERE position IN ({left},{right}));
    UPDATE {saved} SET sequence=(SELECT sum(original) FROM positions WHERE position IN ({left},{right}))
      +sequence WHERE sequence<0;"
  checkFork "report-before-claim" (swap 1 2)
  checkFork "report-after-replacement" (swap 2 3)
  checkFork "report-after-settlement" (swap 11 12)
  -- These two independent refusals consume their IDs without changing any assignment.
  let reordered ← fork "independent-refusals" (swap 5 6)
  let original ← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster
  let other ← readCheckpoint ⟨sqlite⟩ reordered roster
  check (other.history = original.history.swapIfInBounds 4 5)
    "refusals changed the report guard or lost their positions"
  let refusal := s!"parent={key} AND operation={blob "overlap"}"
  let published := s!"parent={key} AND report={blob repeatedEarly}"
  checkFork "missing-command" s!"DELETE FROM {saved} WHERE {refusal};"
  checkFork "missing-publication" s!"DELETE FROM {saved} WHERE {published};"
  checkFork "missing-command-receipt" s!"DELETE FROM {receipts} WHERE {refusal};"
  checkFork "missing-physical-receipt" s!"DELETE FROM {physical} WHERE {published};"
  checkFork "changed-ordinal" s!"UPDATE {physical} SET ordinal='123' WHERE {published};"
  checkFork "duplicate-command" s!"UPDATE {saved} SET operation={blob "duplicate"} WHERE {refusal};"
  checkFork "duplicate-publication" s!"UPDATE {saved} SET report={blob early} WHERE {published};"
  checkFork "reordered-publications" s!"UPDATE {saved}
    SET report=CASE WHEN report={blob early} THEN {blob repeatedEarly} ELSE {blob early} END
    WHERE parent={key} AND name={blob early.name};"
  checkFork "crossed-canonical" s!"UPDATE hydra_shard_reports SET report={blob repeatedEarly}
    WHERE parent={key} AND name={blob early.name};"
  -- Distinct SQL operation blobs can decode to the same command identifier.
  let alternate := "CAST('\"\\u0064uplicate\"' AS BLOB)"
  checkFork "decoded-duplicate" s!"BEGIN; PRAGMA defer_foreign_keys=ON;
    UPDATE {receipts} SET operation={alternate} WHERE {refusal};
    UPDATE {saved} SET operation={alternate} WHERE {refusal}; COMMIT;"

private def recover (sqlite database : String) : IO Unit := do
  recoverStatic sqlite (database ++ ".static")
  let registry ← openRegistry ⟨sqlite⟩ ⟨database⟩ verifySettlement (checkReport := some fun _ _ =>
    throw (IO.userError "historical report replays should not consult the producer verifier")) (roster := some roster)
  let checkpoint ← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster
  let history := checkpoint.history
  check (history.size = 15 ∧ history.extract 0 2 = initialHistory ∧
      history[2]? = some (.command "claim/root/2" (.claim parent.root.id 1 newChild.worker) (.assigned newChild)) ∧
      history[3]? = some (.report repeatedEarly early) ∧
      (history.extract 4 8).all (fun | .command _ _ .refused => true | _ => false) ∧
      history[8]? = some (.command "settle/root" (.settle parent.root.id newChild "early,missing"
        (certificate parent.root newChild) #[left, right]) .settled) ∧
      history[10]? = some (.report leftReport leftReport) ∧ history[13]? = some (.report rightReport rightReport))
    "lost a command, refusal, physical report or canonical citation at recovery"
  checkHistory sqlite database
  check (checkpoint.frontier.entries.size = 3 ∧ checkpoint.frontier.entries.all (·.terminal.isSome) ∧
    checkpoint.canonical.size = 3) "the joint checkpoint lost a settled obligation or report"
  checkReports registry #[early, leftReport, rightReport]
  check ((← registry.acceptReport early) = .replayed early)
    "a reopened controller lost the original worker's receipt"
  check ((← registry.acceptReport repeatedEarly) = .replayed early)
    "a reopened controller lost the replacement's receipt or original citation"
  check ((← registry.submit parent.id "claim/root/1" firstClaim) = .replayed (.assigned oldChild))
    "the superseded claim lost its receipt"
  check ((← readCheckpoint ⟨sqlite⟩ ⟨database⟩ roster).history = history)
    "a command or publication retry added a duplicate event"
  checkEarlyIntent (← openRealizations sqlite database) early
  let sealing ← Sealing.openStore ⟨sqlite⟩ ⟨database⟩ fun _ =>
    throw (IO.userError "a committed seal should replay without consulting the coverage verifier")
  let qualified ← Sealing.openStore ⟨sqlite⟩ ⟨database⟩ (roster := some roster) fun _ =>
    throw (IO.userError "a committed seal should replay without consulting the coverage verifier")
  let healthy ← observe qualified parent
  let some recovered := healthy.receipt | throw (IO.userError "the successful seal did not survive restart")
  check ((← qualified.seal parent) = .replayed recovered) "the successful seal did not replay exactly"
  check ((← qualified.seal {parent with input := "different immutable inputs"}) = .conflict)
    "the retained seal replayed under a different parent binding"
  check ((← sealing.seal abandoned) = .replayed ⟨abandoned, .partialFailure⟩)
    "a partial failure did not replay exactly"
  check ((← sealing.seal unmetParent) = .replayed unmetReceipt)
    "a reopened coverage-only controller lost the unmet request receipt"
  checkLookup healthy early.name (fun | .present report => report == early | _ => false)
    "the successful seal lost the first report citation"
  checkLookup healthy ["missing", "output"] (fun | .absent => true | _ => false)
    "successful root coverage did not expose a certified absence"
  checkLookup healthy ["outside", "output"] (fun | .unknown => true | _ => false)
    "successful coverage exposed an absence beyond the root scope"
  checkLookup (← observe sealing abandoned) ["absent"]
    (fun | .unknown => true | _ => false) "a partial failure exposed absence"
  IO.println "SQLite recovered canonical shard reports, the early realization intent, and exact parent seals"

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed sqlite database
  | ["advance", sqlite, database] => advance sqlite database
  | ["finish", sqlite, database] => finish sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | _ => throw (IO.userError "expected seed, advance, finish, or recover followed by SQLITE DATABASE")
