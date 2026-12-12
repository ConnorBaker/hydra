import Hydra.Controller.ReportMaterialization
import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Grpc.Start
import Hydra.Evaluator.InputStaging
import Hydra.Web.Jobsets.DurableEvaluator
import Hydra.Web.Jobsets.EvaluationAdmission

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

private def journal (provider : String) (raw : Reader ByteArray ByteArray ByteArray) :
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

/-- Attach only receipts for this configured journal authority. Recovery
reconstructs the original profile and operation before admitting an attempt. -/
def resolver (authority : String) (endpoint : Grpc.Endpoint) (pool : Option EvaluationAdmission.Pool)
    (encodeWork : Iets.Job → String → ByteArray) : DurableEvaluator.Resolver ByteArray where
  available := fun run =>
    let retained := run.binding.producer
    retained.shards.isNone && retained.authority == some authority && retained.operation.isSome
  connect := fun run => do
    let retained := run.binding.producer
    unless retained.shards.isNone && retained.authority == some authority do
      throw (IO.userError "The retained evaluator authority is unavailable")
    let some operation := retained.operation
      | throw (IO.userError "The retained run has no evaluator operation token")
    let (profile, executable) ← retainedProfile run
    let (alternate, source) ← IO.ofExcept (profile.launchBinding executable)
    unless source == retained.journalSource &&
        profile.evaluationArgs.push profile.source == run.binding.arguments do
      throw (IO.userError "The retained run does not match its original evaluator profile")
    let provider := if alternate.isSome then "nix-eval-jobs" else "Iets"
    let route ← EvaluationAdmission.endpointFor authority endpoint
    let reserved ← pool.mapM fun pool => pool.forRun authority endpoint run
    let evaluator : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray := {
      source := retained.reportSource
      reader := journal provider route.reader
      interpret := fun (report, _) => (report.name, report.result)
      observeJob := ReportMaterialization.observeJob
      outputs := fun job => job.outputs.map Prod.fst
      evidence := fun report selection => encodeWork report.job selection
      start := do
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

end Hydra.Web.Jobsets.IetsDurableEvaluator
