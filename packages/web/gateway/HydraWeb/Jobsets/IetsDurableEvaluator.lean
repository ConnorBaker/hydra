import HydraFoundation.EST
import HydraQueue.ReportMaterialization
import HydraEvaluationRpc.Grpc.Endpoint
import HydraEvaluation.Profiles.LaunchBinding
import HydraEvaluation.IetsJournal.Reader
import HydraWeb.Jobsets.DurableEvaluator
import HydraWeb.Jobsets.EvaluationAdmission

/-! Connect the ordinary durable jobset workflow to the configured Iets
or nix-eval-jobs worker and its gRPC journal. Retained profile encoding and the optional
evaluation reservation policy belong to this adapter. -/

namespace Hydra.Web.Jobsets.IetsDurableEvaluator

open Lean Hydra.Controller Hydra.Evaluator
open Hydra.Evaluator.Journal (Reader)

/-- Bind the input artifact alongside the worker's provider and execution mode.
Without an artifact, preserve the original descriptor, including its absence. -/
def bindingDescriptor (managed : Bool) (nixEvalJobs : Option String)
    (inputArtifact : Option InputStaging.Artifact := none) : IO (Option Json) := do
  let descriptor ← match nixEvalJobs with
    | some executable => some <$> IO.ofExcept (Profiles.nixEvalJobsDescriptor executable managed)
    | none => pure (if managed then some ManagedIets.profileDescriptor else none)
  let some artifact := inputArtifact | return descriptor
  return some ((descriptor.getD (Json.mkObj [])).setObjVal! "inputArtifact" (toJson artifact))

/-- Use the same executable selection as the worker for fresh and retained runs. -/
def binding (profile : Profiles.Profile) (workerIets : String) : IO ByteArray := do
  return (← IO.ofExcept (profile.launchBinding workerIets)).2

private def retainedProfile (run : DurableReceipt) : IO (Profiles.Profile × String) := do
  let some raw := String.fromUTF8? run.binding.producer.journalSource
    | throw (IO.userError "invalid retained evaluator profile binding")
  let json ← IO.ofExcept (Json.parse raw)
  let executable ← IO.ofExcept (json.getObjValAs? String "executable")
  return ({
    key := run.binding.producer.profile
    source := run.binding.source
    evaluationArgs := run.binding.arguments.pop
    bindingDescriptor := (json.getObjVal? "bindingDescriptor").toOption
  }, executable)

/-- A prelaunch marker establishes that the producer did not start. Its
diagnostic alone cannot identify which operation installed the marker. -/
def outcome (provider : String) : IetsJournal.TerminalOutcome → EvaluationOutcome
  | .completed => .succeeded
  | .prelaunchRejected message =>
    let summary := s!"{provider} did not start."
    .refused (if message.isEmpty then summary else s!"{summary} The journal reports “{message}”")
  | .commandFailed exit message => .failed s!"{provider} exited with code {exit}: {message}"

/-- Interpret a journal page with the retained provider name. -/
def journal (provider : String) (raw : Reader ByteArray ByteArray ByteArray) :
    Reader ByteArray (Iets.Report × String) EvaluationOutcome :=
  let source := IetsJournal.reader raw
  ⟨fun attempt start limit => do
    match ← source.readPage attempt start limit with
    | .unknown => return .unknown
    | .offsetAhead next => return .offsetAhead next
    | .expired firstAvailable => return .expired firstAvailable
    | .page page =>
      let terminal := page.terminal.map fun marker => ⟨marker.reportCount, outcome provider marker.outcome⟩
      return .page ⟨page.attempt, page.source, page.start, page.reports, terminal⟩⟩

/-- Ordinary runs name their journal in the registered binding. Scheduled
alternatives leave that name unset until a grant selects a protected journal.
An explicit retained authority must still agree with the grant. -/
private def accepts (authority : String) (granted retained : Option String) : Bool :=
  match granted with
  | none => retained == some authority
  | some winner => winner == authority && match retained with
    | none => JournalAuthority.valid authority
    | some original => original == authority

private def journalResolver (authority : String) (endpoint : Grpc.Endpoint)
    (pool : Option EvaluationAdmission.Pool) (granted : Option String) (reconstructionBytes : Nat)
    (encodeWork : Iets.Job → String → ByteArray) : DurableEvaluator.Resolver ByteArray where
  available := fun run =>
    let retained := run.binding.producer
    retained.shards.isNone && accepts authority granted retained.authority && retained.operation.isSome
  connect := fun run => do
    let retained := run.binding.producer
    unless retained.shards.isNone && accepts authority granted retained.authority do
      throw (IO.userError "The retained evaluator authority is unavailable")
    let some operation := retained.operation
      | throw (IO.userError "The retained run has no evaluator operation token")
    let (profile, executable) ← retainedProfile run
    let (alternate, source) ← IO.ofExcept (profile.launchBinding executable)
    unless source == retained.journalSource &&
        profile.evaluationArgs.push profile.source == run.binding.arguments do
      throw (IO.userError "The retained run does not match its original evaluator profile")
    let provider := if alternate.isSome then "nix-eval-jobs" else "Iets"
    let route ← EvaluationAdmission.endpointFor authority endpoint reconstructionBytes
    let reserved ← pool.mapM fun pool => pool.forRun authority endpoint run reconstructionBytes
    let evaluator : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray := {
      source := retained.reportSource
      reader := journal provider route.reader
      interpret := fun (report, _) => (report.name, report.result)
      observeJob := ReportMaterialization.observeJob
      outputs := fun job => job.outputs.map Prod.fst
      evidence := fun report selection => encodeWork report.job selection
      start := do
        if granted.isSome then throw (IO.userError "the scheduled gateway cannot start an evaluator")
        let started ← match reserved with
          | some producer => producer.start
          | none => route.start ⟨run.attempt, profile.key⟩ retained.journalSource operation
        unless started.isOk do throw (IO.userError "No matching evaluation start was confirmed")
      checkOpen := do
        if let some producer := reserved then producer.checkOpen
      confirmTerminal := do
        if let some producer := reserved then
          unless ← producer.observeTerminal do throw (IO.userError "The evaluator terminal marker remains unconfirmed")
    }
    return DurableEvaluator.session run evaluator

/-- Start and recover a directly registered evaluator. -/
def resolver (authority : String) (endpoint : Grpc.Endpoint) (pool : Option EvaluationAdmission.Pool)
    (encodeWork : Iets.Job → String → ByteArray) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    DurableEvaluator.Resolver ByteArray :=
  journalResolver authority endpoint pool none reconstructionBytes encodeWork

/-- Observe the selected evaluator without changing the registered receipt
or granting the browser a Start path. The caller supplies the exact grant. -/
def observer (authority : String) (endpoint : Grpc.Endpoint) (winner : String)
    (encodeWork : Iets.Job → String → ByteArray) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    DurableEvaluator.Resolver ByteArray :=
  journalResolver authority endpoint none (some winner) reconstructionBytes encodeWork

/-- A receipt with no registered authority cannot select a direct route. -/
theorem no_default (authority endpoint pool encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (pending : run.binding.producer.authority = none) :
    (resolver authority endpoint pool encode reconstructionBytes).available run = false := by
  simp [resolver, journalResolver, accepts, pending]

/-- The scheduled reader requires the winning authority. For a roster
receipt the journal must be provisioned. An existing single-owner
registration instead requires the exact original name. -/
theorem observer_available (authority endpoint winner encode) (run : DurableReceipt)
    (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    (observer authority endpoint winner encode reconstructionBytes).available run ↔
      run.binding.producer.shards = none ∧ winner = authority ∧
      (run.binding.producer.authority = some authority ∨
        (run.binding.producer.authority = none ∧ JournalAuthority.valid authority)) ∧
      run.binding.producer.operation.isSome := by
  cases h : run.binding.producer.authority <;>
    simp [observer, journalResolver, accepts, h, and_assoc]

/-- An opened observer exposes the retained receipt and a journal reader
for the requested endpoint. The result says nothing about remote delivery. -/
theorem observer_connected {authority endpoint winner encode reconstructionBytes}
    {run : DurableReceipt} {s t : ST.Internal.Void IO.RealWorld}
    {attached : DurableEvaluator.Session ByteArray}
    (ok : (observer authority endpoint winner encode reconstructionBytes).connect run s = .ok attached t) :
    ∃ provider route v, ∃ ev : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray,
      EvaluationAdmission.endpointFor authority endpoint reconstructionBytes v = .ok route t ∧
      attached = DurableEvaluator.session run ev ∧ ev.source = run.binding.producer.reportSource ∧
      ev.reader = journal provider route.reader := by
  simp only [observer, journalResolver] at ok
  split at ok <;> try cases ok
  cases op : run.binding.producer.operation <;> rw [op] at ok <;> try cases ok
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp ok
  obtain ⟨_, _, _, last⟩ := EST.bind_ok.mp rest
  split at last <;> try cases last
  obtain ⟨route, _, connected, done⟩ := EST.bind_ok.mp last
  cases done
  exact ⟨_, route, _, _, connected, rfl, rfl, rfl⟩

end Hydra.Web.Jobsets.IetsDurableEvaluator
