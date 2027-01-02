module

public import HydraQueue.ReportMaterialization
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraEvaluation.Profiles.LaunchBinding
public import HydraEvaluation.IetsJournal.Reader
public import HydraWeb.Jobsets.DurableEvaluator
public import HydraWeb.Jobsets.EvaluationAdmission
import HydraFoundation.Config

/-! Connect the ordinary durable jobset workflow to the configured Iets
or nix-eval-jobs worker and its gRPC journal. Retained profile encoding and the optional
evaluation reservation policy belong to this adapter. -/

public section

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

@[expose] def retainedProfile (run : DurableReceipt) : IO (Profiles.Profile × String) := do
  let some raw := String.fromUTF8? run.binding.producer.journalSource
    | throw (IO.userError "invalid retained evaluator profile binding")
  let json ← IO.ofExcept (Json.parse raw)
  let (executable, bindingDescriptor) ← IO.ofExcept <| Hydra.Config.decodeObj json fun obj =>
    Prod.mk <$>
      Hydra.Config.field obj "executable" <*>
      Hydra.Config.optField obj "bindingDescriptor"
  return ({
    key := run.binding.producer.profile
    source := run.binding.source
    evaluationArgs := run.binding.arguments.pop
    bindingDescriptor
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
@[expose] def journal (provider : String) (raw : Reader ByteArray ByteArray ByteArray) :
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

/-- A direct run requires the retained authority. A grant may fill a
vacant binding with a protected journal. Only a successor may replace a
fixed journal, and its new authority must be distinct and protected. -/
@[expose] def accepts (authority : String) (granted retained : Option String) (successor : Bool) : Bool :=
  match granted with
  | none => !successor && retained == some authority
  | some winner => winner == authority && match retained with
    | none => JournalAuthority.valid authority
    | some original => if successor then JournalAuthority.valid authority && original != authority
      else original == authority

@[expose] public def journalResolverAt (authority : String) (endpoint : Grpc.Endpoint)
    (pool : Option EvaluationAdmission.Pool) (granted : Option String)
    (attempt : Option Journal.Attempt) (expectedSource : Option ByteArray) (successor : Bool)
    (reconstructionBytes : Nat) (encodeWork : Iets.Job → String → ByteArray) :
    DurableEvaluator.Resolver ByteArray where
  resolve run :=
    -- Keep the common refusal independent of the receipt and the provider.
    let unavailable : Bool × IO (DurableEvaluator.Session ByteArray) :=
      (false, throw (IO.userError "The retained evaluator authority is unavailable"))
    let retained := run.binding.producer
    if !(retained.shards.isNone && accepts authority granted retained.authority successor) then
      unavailable
    else match retained.operation with
    | none => (false, throw (IO.userError "The retained run has no evaluator operation token"))
    | some operation => (true, do
      let (profile, executable) ← retainedProfile run
      let (alternate, source) ← IO.ofExcept (profile.launchBinding executable)
      unless source == retained.journalSource &&
          profile.evaluationArgs.push profile.source == run.binding.arguments do
        throw (IO.userError "The retained run does not match its original evaluator profile")
      let provider := if alternate.isSome then "nix-eval-jobs" else "Iets"
      let route ← EvaluationAdmission.endpointFor authority endpoint reconstructionBytes
      let reserved ← pool.mapM fun pool => pool.forRun authority endpoint run reconstructionBytes
      let evaluator : DurableEvaluator (Iets.Report × String) Iets.Job Iets.Diagnostic Iets.Job ByteArray := {
        source := expectedSource.getD retained.reportSource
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
      return DurableEvaluator.sessionAt run (attempt.getD run.attempt) evaluator)

/-- Start and recover a directly registered evaluator. -/
@[expose] def resolver (authority : String) (endpoint : Grpc.Endpoint) (pool : Option EvaluationAdmission.Pool)
    (encodeWork : Iets.Job → String → ByteArray) (reconstructionBytes : Nat := Grpc.maxReportBytes) :
    DurableEvaluator.Resolver ByteArray :=
  journalResolverAt authority endpoint pool none none none false reconstructionBytes encodeWork

/-- Observe the selected evaluator at the assigned attempt and source
without changing the receipt or granting the browser a Start path. -/
@[expose] def observer (authority : String) (endpoint : Grpc.Endpoint) (winner : String)
    (encodeWork : Iets.Job → String → ByteArray) (reconstructionBytes : Nat := Grpc.maxReportBytes)
    (attempt : Option Journal.Attempt := none) (expectedSource : Option ByteArray := none)
    (successor : Bool := false) : DurableEvaluator.Resolver ByteArray :=
  journalResolverAt authority endpoint none (some winner) attempt expectedSource successor
    reconstructionBytes encodeWork

end Hydra.Web.Jobsets.IetsDurableEvaluator
