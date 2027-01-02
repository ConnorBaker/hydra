import HydraWeb.Jobsets.Remote.Journal
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraEvaluationApi.Prelaunch
import HydraEvaluationSQLite.Journal
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWebGatewayLaws.Jobsets.ShardReattachment

open Hydra.Controller Hydra.Web.Jobsets
open Hydra.Evaluator.Journal (Attempt Reader)

private def jobset : Jobset := {
  project := "fixture"
  name := "typed-provider"
  source := "original configuration"
  selections := #[⟨["build"], "out"⟩, ⟨["build"], "missing"⟩] }

private def scope : Scope := (jobset.project, jobset.name)

private structure Row where
  name : List String
  targets : Array String
  receipt : Nat
  deriving DecidableEq

private def rows : Array Row := #[⟨["build"], #["out"], 7⟩, ⟨["build"], #["out"], 8⟩, ⟨["omitted"], #["out"], 9⟩]

private structure Producer where
  attempt : IO.Ref (Option Attempt)
  starts : IO.Ref Nat
  sealed : IO.Ref Bool
  suppliedSource : IO.Ref ByteArray

private def resolver (authority : String) (producer : Producer) : DurableEvaluator.Resolver ByteArray where
  resolve receipt :=
    let eligible := receipt.scope == scope && receipt.binding.producer.authority == some authority
    (eligible, do
      let source := receipt.binding.producer.reportSource
      let evaluator : DurableEvaluator Row Row Unit (Array String) ByteArray := {
        source
        reader := ⟨fun attempt start limit => do
          unless (← producer.attempt.get) == some attempt do return .unknown
          let owned := if ← producer.sealed.get then rows else rows.extract 0 1
          let terminal := if ← producer.sealed.get then some ⟨rows.size, .failed "typed producer exited"⟩ else none
          if owned.size < start then return .offsetAhead owned.size
          return .page ⟨attempt, ← producer.suppliedSource.get, start,
            (owned.extract start (start + limit)).mapIdx (fun offset row => ⟨start + offset, row⟩), terminal⟩⟩
        interpret := fun row => (row.name, .ok row)
        observeJob := Row.targets
        outputs := Row.targets
        evidence := fun report output =>
          s!"{report.source.effectiveInputs}/{report.job.receipt}/{output}".toUTF8
        start := do
          producer.starts.modify (· + 1)
          producer.attempt.set (some receipt.attempt)
      }
      return DurableEvaluator.session receipt evaluator)

-- The same diagnostic can follow an ordinary begin or an atomic prelaunch
-- decision. The web observation is identical. Only the receipts differ.
private def checkPrelaunch (sqlite database : System.FilePath) : IO Unit := do
  let store ← Hydra.Evaluator.SQLiteJournal.openJournal sqlite database
  let reject := Hydra.Evaluator.SQLiteJournal.prelaunch sqlite database
  let source := "bound evaluator".toUTF8
  let ordinary : Attempt := ⟨5, 1⟩
  let prevented : Attempt := ⟨5, 2⟩
  let marker := Hydra.Evaluator.Prelaunch.outcome
  let bytes := Hydra.Evaluator.IetsJournal.encodeTerminal marker
  let .created ← store.begin ordinary source | throw (IO.userError "ordinary begin failed")
  let .sealed ← store.seal ordinary ⟨0, bytes⟩ | throw (IO.userError "ordinary seal failed")
  let .occupied ← reject ordinary source bytes | throw (IO.userError "ordinary seal implied cancellation")
  let .created ← reject prevented source bytes | throw (IO.userError "unused attempt was not prevented")
  let .replayed ← reject prevented source bytes | throw (IO.userError "lost the exact prelaunch decision")
  let .prelaunchRejected message := marker | throw (IO.userError "expected a prelaunch marker")
  let reader := Hydra.Evaluator.IetsJournal.reader store.reader
  for attempt in [ordinary, prevented] do
    let .page page ← reader.readPage attempt 0 1 | throw (IO.userError "missing prelaunch observation")
    let some ⟨0, observed⟩ := page.terminal | throw (IO.userError "invalid prelaunch report count")
    for provider in ["Iets", "nix-eval-jobs"] do
      unless IetsDurableEvaluator.outcome provider observed ==
          .refused s!"{provider} did not start. The journal reports “{message}”" do
        throw (IO.userError "the web observation attributed a cause to an unlaunched producer")

-- Account for the same ordered reports across the 32-row replay cut. A
-- logical parent may differ from the physical producer on takeover.
private def checkPages (sqlite database : System.FilePath) : IO Unit := do
  let reports := (Array.range 65).map fun i =>
    let name := if i == 0 then ["job.1"] else ["job", toString i]
    (⟨name, #["out", "dev"], i⟩ : Row)
  let picks : Array Hydra.Jobset.Selection := reports.flatMap fun row => #[⟨row.name, "dev"⟩, ⟨row.name, "out"⟩]
  let site ← openDurable #[{ jobset with selections := picks }] (← SQLiteJobsetRunRegistry.openRegistry sqlite database)
    fun _ => return {profile := "typed", journalSource := "input".toUTF8, authority := some "first",
                     operation := some (← IO.getRandomBytes 32)}
  let .accepted run false ← site.register scope "many" false | throw (IO.userError "registration failed")
  let source := run.binding.producer.reportSource
  let evaluator : DurableEvaluator Row Row Unit (Array String) ByteArray := {
    source, interpret := fun r => (r.name, .ok r), observeJob := Row.targets, outputs := Row.targets
    reader := ⟨fun attempt start limit => pure <| .page ⟨attempt, source, start,
      (reports.extract start (start + limit)).mapIdx (fun i row => ⟨start + i, row⟩),
      some ⟨reports.size, .succeeded⟩⟩⟩
    evidence := fun r output => s!"{r.job.receipt}/{output}".toUTF8
    start := throw (IO.userError "restarted sealed producer") }
  let session := DurableEvaluator.session run evaluator
  let work ← SQLiteRealizationRegistration.openRegistration sqlite database 1 130
  let calls ← IO.mkRef (#[] : Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key))
  let .ok marker ← session.coordinate work 32 { maxIdlePolls := 0, wait := pure () }
      (fun intent key => calls.modify (·.push (intent, key))) | throw (IO.userError "page consumption")
  let retained ← work.observe
  unless retained.size == 130 && (← calls.get) == retained do throw (IO.userError "callback order")
  for (intent, key) in retained, pick in picks, i in [:retained.size] do
    unless intent.origin.name == pick.name && intent.origin.selection == pick.output &&
        intent.ordinal == i / 2 && key.request.toNat == i + 1 do throw (IO.userError "misattributed row")
  let replay := checkReportAccounting none session marker
  let .accounted ← replay retained.reverse | throw (IO.userError "reordered inventory")
  let other := DurableEvaluator.sessionAt run {run.attempt with number := 1} evaluator
  let .accounted ← checkReportAccounting (some ⟨"replacement", 2, 1⟩) other marker retained
    | throw (IO.userError "successor lost logical origin")
  let .pending .. ← checkReportAccounting none other marker retained | throw (IO.userError "wrong attempt")
  let some (intent, key) := retained[64]? | throw (IO.userError "missing cross-page row")
  for wrong in [{intent with ordinal := 0}, {intent with evidence := ByteArray.empty}] do
    let .pending .. ← replay (retained.setIfInBounds 64 (wrong, key)) | throw (IO.userError "accepted conflict")
    let first := (retained.setIfInBounds 0 (wrong, key)).lookupByKey (·.1.origin) retained.size
    unless registrationAt first none intent == some (wrong, key) do throw (IO.userError "skipped first conflict")

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected sqlite executable and fixture database")
  let sqlite : System.FilePath := ⟨sqlite⟩
  let database : System.FilePath := ⟨database⟩
  checkPrelaunch sqlite ⟨database.toString ++ ".prelaunch"⟩
  checkPages sqlite ⟨database.toString ++ ".pages"⟩
  let originalSource := "typed worker's bound input".toUTF8
  let registrations ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let durable ← openDurable #[jobset] registrations fun _ => do
    pure {
      profile := "typed", journalSource := originalSource, authority := some "first"
      operation := some (← IO.getRandomBytes 32) }
  let .accepted run false ← durable.register scope "occurrence" false
    | throw (IO.userError "typed evaluator had no accepted trigger")
  let producer : Producer := ⟨← IO.mkRef none, ← IO.mkRef 0, ← IO.mkRef false, ← IO.mkRef run.binding.producer.reportSource⟩
  let first := resolver "first" producer
  let session ← first.open run
  let .ok .registered ← session.observe | throw (IO.userError "typed producer launched during registration")
  let work ← SQLiteRealizationRegistration.openRegistration sqlite database 0 100
  let acknowledged ← IO.mkRef (#[] : Array Hydra.Completion.Key)
  let .ok terminal ← session.coordinate work 1 { maxIdlePolls := 0, wait := pure () } (fun intent key => do
    let .ok .boundOpen ← session.observe | throw (IO.userError "selection was registered after sealing")
    unless intent.ordinal == 0 && intent.evidence == "original configuration/7/out".toUTF8 do
      throw (IO.userError "selection evidence was changed or incorrectly attributed")
    acknowledged.modify (·.push key)
    producer.sealed.set true)
    | throw (IO.userError "the typed producer failed to stream its selected result")
  unless terminal.outcome == .failed "typed producer exited" && terminal.reportCount == rows.size do
    throw (IO.userError "the late typed outcome was lost")
  let previous ← work.observe
  unless previous.size == 1 && (← acknowledged.get) == previous.map Prod.snd do
    throw (IO.userError "equivalent or unselected typed reports created additional requests")

  -- A new current authority offers the same profile name. Neither that
  -- name nor the order of routes can identify the original owner.
  let changed := { jobset with source := "replacement configuration" }
  let resolved ← IO.mkRef 0
  let recovered ← openDurable #[changed] (← SQLiteJobsetRunRegistry.openRegistry sqlite database) fun _ => do
    resolved.modify (· + 1)
    return {
      profile := "typed", journalSource := "new input".toUTF8, authority := some "second"
      operation := some (← IO.getRandomBytes 32) }
  let .accepted original true ← recovered.register scope "occurrence" false
    | throw (IO.userError "the original typed evaluator registration was lost")
  unless (← resolved.get) == 0 && original.attempt == run.attempt &&
      original.binding.producer.reportSource == run.binding.producer.reportSource do
    throw (IO.userError "an exact retry changed the attempt or resolved the current jobset inputs")
  let replacement : Producer := ⟨← IO.mkRef none, ← IO.mkRef 0, ← IO.mkRef false, ← IO.mkRef ByteArray.empty⟩
  let second := resolver "second" replacement
  for routes in [#[second], #[first, second, first]] do
    let invalid := DurableEvaluator.Resolver.combine routes
    if invalid.available original || (← (invalid.open original).toBaseIO).isOk then
      throw (IO.userError "missing or ambiguous evaluator ownership permitted a connection")
  let providers := DurableEvaluator.Resolver.combine #[second, first]
  let retry ← providers.open original
  let recoveredKeys ← IO.mkRef (#[] : Array Hydra.Completion.Key)
  let .ok repeated ← retry.coordinate work 2 { maxIdlePolls := 0, wait := pure () }
    (fun _ key => recoveredKeys.modify (·.push key))
    | throw (IO.userError "the reopened typed evaluator did not replay the original report prefix")
  unless repeated == terminal && (← producer.starts.get) == 1 && (← recoveredKeys.get) == (← acknowledged.get) do
    throw (IO.userError "recovery relaunched the typed producer or changed the registration key")
  let .accounted ← retry.account work 1 terminal previous.size
    | throw (IO.userError "the rebounded provider cannot account for the retained report and request")
  let .accepted fresh false ← recovered.register scope "fresh" false
    | throw (IO.userError "the replacement evaluator registration failed")
  unless (← resolved.get) == 1 && fresh.attempt != original.attempt &&
      fresh.binding.producer.authority == some "second" && fresh.binding.source == changed.source do
    throw (IO.userError "fresh registration failed to bind the updated provider")
  let stale : DurableEvaluator.Resolver ByteArray := ⟨fun _ => (true, pure retry)⟩
  if (← (stale.open fresh).toBaseIO).isOk then
    throw (IO.userError "a stale session supplied another attempt")
  -- A separate registry can assign the very same attempt and input
  -- bytes to another authority. A session from the first still cannot serve it.
  let otherRegistry ← SQLiteJobsetRunRegistry.openRegistry sqlite ⟨database.toString ++ ".other"⟩
  let other ← openDurable #[jobset] otherRegistry fun _ =>
    pure { original.binding.producer with authority := some "second" }
  let .accepted aliasRun false ← other.register scope "occurrence" false
    | throw (IO.userError "the second registry did not accept the same trigger")
  unless aliasRun.attempt == original.attempt &&
      aliasRun.binding.producer.reportSource == original.binding.producer.reportSource do
    throw (IO.userError "the authority collision case did not reuse the same attempt and input bytes")
  if (← (stale.open aliasRun).toBaseIO).isOk then
    throw (IO.userError "the same attempt and input bytes identified a different authority")
  replacement.suppliedSource.set fresh.binding.producer.reportSource
  let current ← providers.open fresh
  let .ok _ ← current.coordinate work 1 { maxIdlePolls := 0, wait := pure () } (fun intent key => do
    unless intent.evidence == "replacement configuration/7/out".toUTF8 &&
        !(← acknowledged.get).contains key do
      throw (IO.userError "the new evaluator reused the old work")
    replacement.sealed.set true)
    | throw (IO.userError "the replacement provider did not stream its selected result")
  unless (← producer.starts.get) == 1 && (← replacement.starts.get) == 1 &&
      (← work.observe).size == 2 do
    throw (IO.userError "the retained and current evaluator did not each launch exactly once")
  producer.suppliedSource.set "different journal binding".toUTF8
  let .error .wrongSource ← retry.observe | throw (IO.userError "a different journal binding supplied a seal")
  IO.println "durable evaluator substitution passed"
