import HydraEvaluationNixCache.IetsInventoryProfile.Manifest
import HydraEvaluation.IetsInventoryProfile
import HydraCompletionSQLite.Reserved
import HydraEvaluationShards.ParallelEvaluation
import HydraEvaluationNixCache.Profiles
import HydraNix.IetsContext
import HydraAdmission.RemoteEvaluationWork
import HydraEvaluationSQLite.Journal
import HydraTestSupport.Assertions

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
open Hydra.Controller
open Hydra.Evaluator
open Lean
open Hydra.TestSupport (check)

private def input (contract : IetsContext.Contract) (source executable : String) : ParallelEvaluation.Input where
  invocation := "verified jobset invocation"
  snapshot := contract.snapshot
  context := contract.context
  source
  executable
  args := IetsContext.rawArgs
  operation := some ⟨Array.replicate 32 7⟩

private def profile (input : ParallelEvaluation.Input) : IO Profiles.Profile := do
  let geometry ← IO.ofExcept (ShardPlanner.geometry 1 1 2)
  let some chunk := geometry.chunks[0]? | throw (IO.userError "missing singleton chunk")
  return ParallelEvaluation.profileFor input geometry chunk "verified" "local" "daemon"

private def validate (scratch : System.FilePath) (input : ParallelEvaluation.Input)
    (profile : Profiles.Profile) : Except String (Option IetsContext.Launch) :=
  IetsContext.fromDescriptor profile.bindingDescriptor profile.source input.executable profile.evaluationArgs (some scratch)

-- A name may occupy two ordinals. Only the gap-filling occurrence can seal,
-- and only if its answer agrees. The first marker retains its own scope.
private def checkInbox : IO Unit := do
  let initial : ReportDelivery.State (List String) Nat Nat Nat := .initial
  let waiting := initial.run [.ended ⟨2, 4, none⟩, .report 1 ["pkg"] (.ok 7), .ended ⟨1, 5, some Set.univ⟩]
  let refused := waiting.deliver (.report 0 ["pkg"] (.error 7))
  check (refused.ready.isNone && refused.reports.positions[0]?.isNone) "conflicting answer filled the gap"
  let [.seal 4 none] := refused.trace [.report 0 ["pkg"] (.ok 7), .report 1 ["pkg"] (.ok 7)]
    | throw (IO.userError "duplicate offer, changed marker or missing seal")
  let masked := initial.run [.report 0 ["pkg"] (.ok 7), .report 2 ["pkg"] (.ok 7), .ended ⟨2, 4, none⟩]
  check masked.ready.isNone "count without ordinal coverage sealed delivery"

private def checkContract : IO Unit := do
  checkInbox
  let contract : IetsContext.Contract :=
    ⟨"/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-nix/bin/nix-store", "source NAR", "evaluator NAR"⟩
  let source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-fixture/jobs.nix"
  let executable := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-iets/bin/iets"
  let bound := input contract source executable
  let configured ← profile bound
  let some launch ← IO.ofExcept (validate ⟨"/verified-work"⟩ bound configured)
    | throw (IO.userError "the v2 profile lost its controlled launch")
  check (launch.matches executable (configured.evaluationArgs.push source)) "bound command differs"
  check (!(launch.matches executable (configured.evaluationArgs.push "/other"))) "changed raw source was accepted"
  check ((validate ⟨"/verified-work"⟩ bound { configured with evaluationArgs :=
      configured.evaluationArgs ++ #["--arg-from-file", "x", "relative"] }).isOk == false)
    "a relative override was accepted"
  check ((validate ⟨"/verified-work"⟩ bound { configured with source := "./relative.nix" }).isOk == false)
    "a relative source was accepted"
  let different ← profile { bound with snapshot := "wrong NAR".toUTF8 }
  check ((validate ⟨"/verified-work"⟩ bound different).isOk == false) "the source NAR was not checked against the snapshot"
  let legacy ← profile { bound with operation := none }
  check ((validate ⟨"/verified-work"⟩ bound legacy).isOk == false) "the controlled launch accepted v1"
  let malformed ← profile { bound with context := bound.context.push 255 }
  check ((validate ⟨"/verified-work"⟩ bound malformed).isOk == false)
    "an invalid byte following the reserved context silently disabled validation"
  let unknown ← profile { bound with context := "hydra.iets.verified-raw.v99:{}".toUTF8 }
  check ((validate ⟨"/verified-work"⟩ bound unknown).isOk == false)
    "an unknown controlled context version silently disabled validation"
  let corrupt := (bound.context.data.map (toJson ∘ UInt8.toNat)).push (.str "invalid byte")
  let corruptedDescriptor := { configured with bindingDescriptor := some (Json.mkObj [("context", .arr corrupt)]) }
  check ((validate ⟨"/verified-work"⟩ bound corruptedDescriptor).isOk == false)
    "a wrongly encoded byte following the reserved context silently disabled validation"
  let textualDescriptor := { configured with bindingDescriptor := some (Json.mkObj
    [("context", .str "hydra.iets.verified-raw.v1:{}")]) }
  check ((validate ⟨"/verified-work"⟩ bound textualDescriptor).isOk == false)
    "a text value in the reserved context namespace silently disabled validation"
  let ordinary ← profile { bound with context := "legacy input context".toUTF8 }
  check ((← IO.ofExcept (validate ⟨"/verified-work"⟩ bound ordinary)).isNone) "the existing profile opted in implicitly"
  let mixed := { bound with inventoryRowLimit := some 16 }
  let configured ← profile mixed
  let some launch ← IO.ofExcept (validate ⟨"/verified-work"⟩ mixed configured)
    | throw (IO.userError "the inventory profile lost its controlled launch")
  let partition := #["--chunks", "1", "--chunk", "0", "--chunk-depth", "2"]
  let command := #["--emit-branch-inventory"] ++ partition ++ configured.evaluationArgs.push source
  check (launch.matches executable command && !(launch.matches executable (command.extract 1 command.size)))
    "the controlled collector did not bind its exact inventory flag"
  for args in [configured.evaluationArgs ++ partition, configured.evaluationArgs.erase "--force-recurse",
      configured.evaluationArgs ++ #["--option", "allow-import-from-derivation", "true"]] do
    check (!(validate ⟨"/verified-work"⟩ mixed { configured with evaluationArgs := args }).isOk)
      "the controlled collector allowed its options to drift"
  check (!(validate ⟨"relative"⟩ mixed configured).isOk) "the collector accepted a relative scratch directory"

private def runNative (sqlite scratch nixStore executable source sourceNarHash evaluatorNarHash : String)
    (mode : String) : IO Unit := do
  let contract : IetsContext.Contract := ⟨nixStore, sourceNarHash, evaluatorNarHash⟩
  let bound := input contract source executable
  let bound := if mode.startsWith "mixed" then { bound with inventoryRowLimit := some 16 } else bound
  let configured ← profile bound
  let dir : System.FilePath := ⟨scratch⟩
  let journal ← SQLiteJournal.openJournal ⟨sqlite⟩ (dir / "probe.sqlite3")
  if mode == "mixed" then
    let changed := { configured with evaluationArgs := configured.evaluationArgs.erase "--force-recurse" }
    let .error _ ← (Profiles.openService journal executable #[changed] (controlledScratch := some dir)).toBaseIO
      | throw (IO.userError "a controlled collector opened without force recursion")
    let .error _ ← (Profiles.openService journal executable #[configured]).toBaseIO
      | throw (IO.userError "a controlled collector opened without scratch")
  let captured ← IO.Promise.new (α := Option Profiles.CaptureResult)
  let worker ← Profiles.openService journal executable #[configured]
    (fun _ result => captured.resolve (some result)) (some dir)
  let request : Profiles.Request := ⟨⟨1, 0⟩, configured.key⟩
  let expected := configured.binding executable
  let .error .invalidOperation ← worker.start request (some expected)
    | throw (IO.userError "the verified worker started without attributed operation")
  let changed ← profile { bound with inventoryRowLimit := some 17 }
  let .error .bindingMismatch ← worker.start request (some (changed.binding executable)) bound.operation
    | throw (IO.userError "the worker accepted a different inventory bound")
  let .ok .admitted ← worker.start request (some expected) bound.operation
    | throw (IO.userError "the verified native attempt did not begin")
  let some (some result) ← IO.wait captured.result?
    | throw (IO.userError "the controlled native read lost its completion")
  if mode == "mixed" then
    let some capture ← IO.ofExcept (IetsInventoryProfile.ofDescriptor configured.bindingDescriptor)
      | throw (IO.userError "missing collector mode")
    let invocation := capture.invocation request.attempt (Profiles.journalBinding expected bound.operation)
    let .ok observed ← IetsInventoryJournal.replay invocation (fun producer =>
      pure (if producer == invocation.producer then some journal.reader else none)) 1 16
      | throw (IO.userError "mixed replay lost the attributed journal")
    let some tree := observed.reportTree | throw (IO.userError "verified mixed capture lost the full traversal")
    let some (.ok _) := tree.answer ["available", "job"]
      | throw (IO.userError "controlled recursion missed the nested job")
    let some (.error diagnostic) := tree.answer ["experiment"]
      | throw (IO.userError "verified inventory let an external fetch through")
    check (diagnostic.message.contains "not allowed" || diagnostic.message.contains "forbidden")
      s!"unexpected fetch failure: {diagnostic.message}"
    let .ok .existing ← worker.start request (some expected) bound.operation
      | throw (IO.userError "the verified mixed attempt did not replay")
    return
  let .page page ← (IetsJournal.reader journal.reader).readPage request.attempt 0 32
    | throw (IO.userError "the controlled native journal was unavailable")
  check (page.source == Profiles.journalBinding expected bound.operation) "journal lost its verified launch binding"
  let rejected := match mode with
    | "wrong-nar" | "mixed-wrong-nar" => some "NAR hash differs"
    | "nul" => some "contains NUL"
    | "oversize" => some "argument bound"
    | _ => none
  if let some expectedError := rejected then
    let .ok (.sealed 0 (.error (.prelaunchRejected cause))) := result
      | throw (IO.userError "invalid verified input launched a producer")
    check ((cause.toString.splitOn expectedError).length > 1)
      s!"the verified launch did not reject {mode} with the expected error"
    check (page.reports.isEmpty && page.terminal.any (fun terminal =>
      terminal.reportCount == 0 && terminal.outcome == .prelaunchRejected cause.toString))
      "a rejected launch omitted its distinct zero-report terminal"
    let cursor := Remote.Cursor.initial request.attempt (Profiles.journalBinding expected bound.operation)
    let .ok progress ← Remote.poll (IetsJournal.reader journal.reader) cursor 1
      | throw (IO.userError "could not replay the rejected preparation")
    let delivery := progress.delivery fun (report, _) => (report.name, report.result)
    let [.ended marker] := delivery | throw (IO.userError "preparation refusal emitted more than its terminal")
    check (marker.reportCount == 0 && marker.terminal == .prelaunchRejected cause.toString && marker.certificate.isNone)
      "a preparation refusal supplied discovery coverage"
    let .ok .existing ← worker.start request (some expected) bound.operation
      | throw (IO.userError "retry did not recover the prelaunch terminal attempt")
    return
  unless (match result with | .ok (.sealed _ _) => true | _ => false) do
    let .ok (.unsealed _ (.error (.processFailed cause))) := result
      | throw (IO.userError "the controlled native process did not seal")
    throw cause
  check (page.terminal.any (fun terminal => terminal.outcome == .completed)) "controlled Iets did not exit successfully"
  if mode == "deny-fetch" then
    check (page.reports.any fun row => row.report.1.name == ["experiment"] &&
      match row.report.1.result with
      | .ok _ => false
      | .error diagnostic => (diagnostic.message.splitOn "not allowed").length > 1 ||
        (diagnostic.message.splitOn "forbidden").length > 1)
      "an external fixed-hash input bypassed the restricted launch"
  else
    check (page.reports.any fun row => row.report.1.name == ["available", "job"] && row.report.1.result.isOk)
      "the verified raw source lost its positive job"

private def checkRelease (sqlite database : System.FilePath) : IO Unit := do
  let journal ← SQLiteJournal.openJournal sqlite database
  let pool ← Hydra.Completion.ReservedSQLite.openStore sqlite database "prepare-refusal pool" 1
  let operation : ByteArray := ⟨Array.replicate 32 17⟩
  let authority := "the preparation fixture"
  let descriptor ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create ⟨18, 1⟩ authority "pinned"
    "exact profile binding".toUTF8 operation)
  let endpoint : RemoteEvaluationWork.Legacy String := {
    authority
    claimant := 8
    start := fun request binding token => do
      match ← journal.begin request.attempt (Profiles.journalBinding binding (some token)) with
      | .created => return .ok .admitted
      | .replayed => return .ok .existing
      | .conflict => return .error "conflicting source"
    reader := journal.reader }
  let call : RemoteEvaluationWork.GrantCall := ⟨⟨18, 0⟩, 0, ⟨endpoint.claimant, none, descriptor.encode⟩⟩
  pool.reserve call.key
  let .grant (.recorded (.granted _)) ← pool.grant call.key call.operation call.request
    | throw (IO.userError "could not reserve a producer slot")
  let .ok .admitted ← RemoteEvaluationWork.begin pool (.legacy endpoint) call
    | throw (IO.userError "the granted attempt did not begin")
  let .ok .open ← RemoteEvaluationWork.settle executionDecoder pool (.legacy endpoint) call (fun _ => pure true)
    | throw (IO.userError "a begun attempt with unknown launch state released its slot")
  let refusal := IetsJournal.encodeTerminal (.prelaunchRejected "unexpected source NAR")
  let invalid := { endpoint with reader := ⟨fun attempt start _ =>
    pure (.page ⟨attempt, descriptor.source, start, #[], some ⟨1, refusal⟩⟩)⟩ }
  let .error _ ← (RemoteEvaluationWork.settle executionDecoder pool (.legacy invalid) call (fun _ => pure true)).toBaseIO
    | throw (IO.userError "a contradictory prelaunch count reached quota settlement")
  check ((← pool.held).size == 1) "an invalid or unfinished journal released its slot"
  let .sealed ← journal.«seal» descriptor.attempt ⟨0, refusal⟩
    | throw (IO.userError "the zero-report refusal could not be retained")
  let .ok (.awaitingQuiescence _) ← RemoteEvaluationWork.settle executionDecoder pool (.legacy endpoint) call (fun _ => pure false)
    | throw (IO.userError "the terminal refusal bypassed the caller's release policy")
  let .ok (.settled recovered .committed true) ← RemoteEvaluationWork.settle executionDecoder pool (.legacy endpoint) call (fun _ => pure true)
    | throw (IO.userError "the exact zero-report refusal did not release the observed slot")
  check (recovered.terminal.outcome == .prelaunchRejected "unexpected source NAR") "recovery changed the outcome"
  let .terminal .failed ← pool.read call.key | throw (IO.userError "quota settlement changed the failure disposition")
  check ((← pool.held).isEmpty) "the original hold survived its definite terminal evidence"
  let .ok (.settled _ .alreadyCommitted false) ← RemoteEvaluationWork.settle executionDecoder pool (.legacy endpoint) call (fun _ => pure true)
    | throw (IO.userError "replaying the preparation refusal released capacity twice")

private def runManifest (sqlite scratch nixStore executable source sourceNarHash evaluatorNarHash
    stock mode : String) : IO Unit := do
  let dir : System.FilePath := ⟨scratch⟩
  let bound := { input ⟨nixStore, sourceNarHash, evaluatorNarHash⟩ source executable with
    inventoryRowLimit := some 16 }
  let configured ← profile bound
  let some partition ← IO.ofExcept (IetsInventoryProfile.ofDescriptor configured.bindingDescriptor)
    | throw (IO.userError "missing collector mode")
  let some token := bound.operation | throw (IO.userError "missing operation")
  let db := dir / "aggregate.sqlite3"
  let store ← SQLiteJournal.openJournal ⟨sqlite⟩ db
  let request : Profiles.Request := ⟨⟨2, 0⟩, configured.key⟩
  let expected := configured.binding executable
  let invocation := partition.invocation request.attempt (Profiles.journalBinding expected bound.operation)
  let path := dir / "manifest.json"
  let create := IetsInventoryProfile.Manifest.prepare path dir configured executable stock
    "top" request.attempt token
  if mode == "invalid" then
    let .error _ ← create.toBaseIO | throw (IO.userError "unsupported traversal supplied a manifest")
    check (!(← path.pathExists)) "unsupported traversal published evidence"
    return
  let .error _ ← (IetsInventoryProfile.Manifest.prepare path dir configured executable
    (dir / "unavailable").toString "top" request.attempt token).toBaseIO
    | throw (IO.userError "unavailable stock evaluator supplied evidence")
  let pin ← create
  let some declared := IetsInventoryProfile.Manifest.entries pin
    | throw (IO.userError "missing earlier declarations")
  let member := if mode == "present" then "leaf" else "absent"
  check (declared.map (fun r => (r.name, r.members)) ==
    [("leaf", []), ("mid", [member]), ("top", ["mid"])]) "stock dependency table changed"
  let .error _ ← create.toBaseIO | throw (IO.userError "replaced a prior manifest")
  let .unknown ← store.reader.readPage request.attempt 0 1
    | throw (IO.userError "producer existed before manifest")
  check (pin == (← IO.FS.readBinFile path)) "manifest was unavailable before Start"
  let captured ← IO.Promise.new (α := Option Profiles.CaptureResult)
  let worker ← Profiles.openService store executable #[configured]
    (fun _ result => captured.resolve (some result)) (some dir)
  let .ok .admitted ← worker.start request (some expected) bound.operation
    | throw (IO.userError "controlled aggregate did not begin")
  let some (some _) ← IO.wait captured.result? | throw (IO.userError "lost capture result")
  let reopened ← SQLiteJournal.openJournal ⟨sqlite⟩ db
  let .ok sealed ← IetsInventoryJournal.replay invocation (fun producer =>
    pure (if producer == invocation.producer then some reopened.reader else none)) 1 16
    | throw (IO.userError "missing controlled aggregate journal")
  let some tree := sealed.reportTree | throw (IO.userError "missing full named inventory")
  let some root := tree.reportAt ["top"] | throw (IO.userError "no aggregate positive")
  let wire ← IO.FS.readBinFile path
  let verify := fun pin wire => IetsInventoryProfile.Manifest.check invocation stock "top" pin wire sealed
  let projected ← IO.ofExcept (sealed.project.mapError reprStr)
  for entry in declared do
    let some physical := projected.reportAt [entry.name] | throw (IO.userError "missing declared job")
    let .report ⟨name, .ok job⟩ := physical.event | throw (IO.userError "missing member positive")
    check (name == [entry.name] && job.drvPath == entry.drv &&
      job.outputs == #[("out", some entry.output)]) "stock and collector disagree"
    let .page page ← reopened.reader.readPage request.attempt physical.ordinal 1
      | throw (IO.userError "member ordinal missing from SQLite")
    let #[report] := page.reports | throw (IO.userError "missing member report")
    check (report.ordinal == physical.ordinal && report.report == physical.raw)
      "member citation differs from physical journal"
  match mode with
  | "present" =>
    let some cited := verify pin wire | throw (IO.userError "missing covered aggregate")
    check (cited.ordinal == root.ordinal && cited.raw == root.raw) "lost physical ordinal"
    check ((verify pin (wire ++ " ".toUTF8)).isNone && (verify pin ByteArray.empty).isNone) "ignored changed manifest"
    check ((IetsInventoryProfile.Manifest.check invocation (stock ++ "-other") "top" pin wire sealed).isNone)
      "changed stock executable"
    let some mid := declared.find? (·.name == "mid") | throw (IO.userError "missing mid")
    let some leaf := declared.find? (·.name == "leaf") | throw (IO.userError "missing leaf")
    check (mid.drv != leaf.drv && mid.output != leaf.output) "identical member paths"
    let swapped := declared.map fun r =>
      if r.name == "mid" then { r with drv := leaf.drv, output := leaf.output }
      else if r.name == "leaf" then { r with drv := mid.drv, output := mid.output }
      else r
    let crossed := IetsInventoryProfile.Manifest.encode stock "top" invocation swapped
    check ((verify crossed crossed).isNone) "accepted another member's paths"
    let altered := declared.map fun r => if r.name == "leaf" then
      { r with output := r.output ++ "-other" } else r
    let changed := IetsInventoryProfile.Manifest.encode stock "top" invocation altered
    check ((verify changed changed).isNone) "ignored a member output mismatch"
    let foreign := partition.invocation request.attempt (Profiles.journalBinding expected
      (some ⟨Array.replicate 32 8⟩))
    check ((IetsInventoryProfile.Manifest.check foreign stock "top" pin wire sealed).isNone)
      "crossed operation"
  | "missing" =>
    let some parent := dir.parent | throw (IO.userError "missing control directory")
    let other ← IO.FS.readBinFile (parent / "present" / "manifest.json")
    let some prior := IetsInventoryProfile.Manifest.entries other
      | throw (IO.userError "missing comparison declarations")
    let outputs := fun entries => List.map (fun (r : IetsInventoryProfile.Manifest.Declared) =>
      (r.name, r.drv, r.output)) entries
    check (outputs prior == outputs declared) "aggregate change altered visible declarations"
    check ((verify pin wire).isNone && (verify other other).isNone &&
      (sealed.requireJobs [⟨["top"], [["mid"]]⟩]).isSome) "missing edge or crossed input"
    -- Only substituting a new pin can hide the absent edge. This isolates
    -- the binding check from the comparison of reported derivations.
    let forged := IetsInventoryProfile.Manifest.encode stock "top" invocation prior
    check ((verify pin forged).isNone && (verify forged forged).isSome)
      "lost independent pin counterexample"
  | _ => throw (IO.userError "unknown manifest case")
  let .ok .existing ← worker.start request (some expected) bound.operation
    | throw (IO.userError "controlled aggregate did not replay")
  let .page page ← reopened.reader.readPage request.attempt root.ordinal 1
    | throw (IO.userError "positive disappeared")
  let #[row] := page.reports | throw (IO.userError "missing original positive")
  check (row.report == root.raw && row.ordinal == root.ordinal) "changed original cited report"

def main (args : List String) : IO Unit := do
  checkContract
  match args with
  | [] => pure ()
  | ["quota", sqlite, database] => checkRelease ⟨sqlite⟩ ⟨database⟩
  | ["manifest", sqlite, scratch, nixStore, executable, source, sourceNarHash, evaluatorNarHash, stock, mode] =>
    runManifest sqlite scratch nixStore executable source sourceNarHash evaluatorNarHash stock mode
  | [sqlite, scratch, nixStore, executable, source, sourceNarHash, evaluatorNarHash, mode] =>
    runNative sqlite scratch nixStore executable source sourceNarHash evaluatorNarHash mode
  | _ => throw (IO.userError "expected pinned tools, scratch, source and NAR hashes for the native probe")
