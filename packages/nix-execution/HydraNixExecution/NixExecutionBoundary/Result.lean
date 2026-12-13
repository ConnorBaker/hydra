module

public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecution.NativeResult
public import HydraWorker.Protocol.WorkerControl.ColdResult

/-! Replay a retained Nix result under the original selection. The worker
uses the same evidence projection for freshly returned and recovered bundles. -/

namespace Hydra.Agent.NixExecutionBoundary.Result

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Protocol.WorkerControl (Evidence)
open Hydra.Protocol.WorkerControl.ColdResult (Readback Request)
open Hydra.Store.Realization (Bundle)
open Hydra.WorkerExecution (Phase)

/-- The original Nix derivation document and build report retained together. -/
public structure Payload where
  /-- The derivation document read by the original executor. -/
  derivation : String
  /-- The build report from the original execution. -/
  report : String

/-- Interpret the original result under this exact Nix work selection. -/
public def Payload.interpret (payload : Payload) (selection : NixSelection) : Option Bundle :=
  (Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
    payload.derivation payload.report).toOption

/-- Project the historical, single-output evidence carried by the worker. -/
public def Payload.check (payload : Payload) (selection : NixSelection) : Option Evidence :=
  (payload.interpret selection).bind NativeResult.evidenceOf

/-- The named result comes from the same bundle accepted by the native
interpreter under the original selection. -/
public theorem Payload.check_recovers_bundle (payload : Payload) (selection : NixSelection)
    {evidence : Evidence} (recovered : payload.check selection = some evidence) :
    ∃ bundle, Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        payload.derivation payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  obtain ⟨bundle, interpreted, observed⟩ := Option.bind_eq_some_iff.mp recovered
  have accepted : Agent.interpretRealization selection.target selection.storeDir selection.job
      selection.output payload.derivation payload.report = .ok bundle := by
    cases replayed : Agent.interpretRealization selection.target selection.storeDir selection.job
        selection.output payload.derivation payload.report with
    | error => simp [interpret, replayed, Except.toOption] at interpreted
    | ok => simpa [interpret, replayed, Except.toOption] using interpreted
  exact ⟨bundle, accepted, NativeResult.evidenceOf_exact observed⟩

/-- Instantiating the cold observation with the native checker identifies the
exact retained binding and work as well as the Nix bundle supplying the reply. -/
public theorem observed_nix_result {Binding Work : Type} [DecidableEq Binding] [DecidableEq Work]
    (read : Readback Binding Work Payload) (request : Request Binding Work)
    (resolve : Work → NixSelection) {phase : Phase} {evidence : Evidence}
    (observed : (read.observe request (·.interpret (resolve request.work))).map
      (fun reply => (reply.1, reply.2.bind NativeResult.evidenceOf)) = some (phase, some evidence)) :
    let selection := resolve request.work
    ∃ transcript bundle,
      read.phase = some phase ∧ read.claim = some request.binding ∧
      read.terminal = .joined (some transcript) ∧ transcript.binding = request.binding ∧
      transcript.work = request.work ∧
      Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        transcript.payload.derivation transcript.payload.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  let selection := resolve request.work
  let check : Payload → Option Evidence := (·.check selection)
  have checkedReply : read.observe request check = some (phase, some evidence) :=
    (read.observe_bind request (·.interpret selection) NativeResult.evidenceOf).symm.trans observed
  obtain ⟨phaseRead, returned⟩ := (read.observed_success_iff request check phase evidence).mp checkedReply
  obtain ⟨_, transcript, _, terminal, _, _, claim, binding, work, checked⟩ :=
    (read.result_exact request check evidence).mp returned
  obtain ⟨bundle, interpreted, derivation, outputs⟩ := Payload.check_recovers_bundle _ selection checked
  exact ⟨transcript, bundle, phaseRead, claim, terminal, binding, work, interpreted, derivation, outputs⟩

end Hydra.Agent.NixExecutionBoundary.Result
