module

public import Hydra.Agent.ExecutionAuthority
public import Hydra.Protocol.WorkerControl

/-!
A cold worker reads its local attachment before reading the protected
execution boundary. Model the reply at that local phase observation. The
managed journal must recognize the dispatch and the boundary must return the
exact terminal record and selected work. These observations concern historical
realization. Physical settlement and logical resolution use their own guards.
-/

namespace Hydra.Protocol.WorkerControl.ColdResult

open Hydra.Agent.ExecutionAuthority (NixSelection Observation)
open Hydra.WorkerExecution (Phase)

/-- The exact dispatch and occurrence that the caller asks to recover,
together with the immutable work named by that dispatch. -/
public structure Request (Binding Work : Type) where
  /-- The held dispatch and protected execution occurrence. -/
  binding : Binding
  /-- The selection declared for that occurrence. -/
  work : Work

/-- The terminal record and its original attribution, including the bytes
supplied for offline checking under the original selection. -/
public structure Transcript (Binding Work : Type) where
  /-- The dispatch and execution occurrence included with the result. -/
  binding : Binding
  /-- The selected work retained by the executor. -/
  work : Work
  /-- The derivation document read by the original executor. -/
  derivation : String
  /-- The build report of the original executor. -/
  report : String

/-- The observations distinguished by the protecting boundary. -/
public inductive Terminal (Binding Work : Type) where
  /-- The reader has no trusted terminal record. -/
  | unavailable
  /-- The protecting boundary closed before physical admission. -/
  | prevented
  /-- Whole-action termination was recorded, with a result if one was retained. -/
  | joined (result : Option (Transcript Binding Work))

/-- Inputs to one cold observation after checking the exact local handle.
The local phase may precede the terminal read. -/
public structure Readback (Binding Work : Type) where
  /-- The worker's local phase, if the handle was attached. -/
  phase : Option Phase
  /-- The binding recovered by the protected managed journal lookup. -/
  claim : Option Binding
  /-- The boundary's retained terminal observation. -/
  terminal : Terminal Binding Work

/-- Recheck the stored derivation and build report using the native agent's
offline interpreter, then select the evidence carried by the worker reply. -/
public def checkNix (selection : NixSelection) (derivation report : String) : Option Evidence := do
  let bundle ← (Hydra.Agent.interpretRealization selection.target selection.storeDir selection.job
    selection.output derivation report).toOption
  match bundle.outputs.toList with
  | [(name, path)] => some ⟨bundle.derivationPath, name, path⟩
  | _ => none

/-- The reply's derivation and sole named output come from the same bundle
accepted by the native interpreter for the selected work. -/
public theorem checkNix_recovers_bundle (selection : NixSelection) (derivation report : String)
    {evidence : Evidence} (recovered : checkNix selection derivation report = some evidence) :
    ∃ bundle, Hydra.Agent.interpretRealization selection.target selection.storeDir selection.job
        selection.output derivation report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  cases replayed : Hydra.Agent.interpretRealization selection.target selection.storeDir selection.job
      selection.output derivation report with
  | error => simp [checkNix, replayed, Except.toOption] at recovered
  | ok bundle =>
    cases outputs : bundle.outputs.toList with
    | nil => simp [checkNix, replayed, Except.toOption, outputs] at recovered
    | cons pair remaining =>
      obtain ⟨name, path⟩ := pair
      cases remaining with
      | nil =>
        have same : (⟨bundle.derivationPath, name, path⟩ : Evidence) = evidence := by
          simpa [checkNix, replayed, Except.toOption, outputs] using recovered
        subst evidence
        exact ⟨bundle, rfl, rfl, outputs⟩
      | cons => simp [checkNix, replayed, Except.toOption, outputs] at recovered

variable {Binding Work : Type} [DecidableEq Binding] [DecidableEq Work]

/-- A closed or joined occurrence with no matching checked payload supplies
no successful result. Use the decoded, checked logical identities here. -/
public def Readback.result (read : Readback Binding Work) (request : Request Binding Work)
    (check : String → String → Option Evidence) : Option Evidence :=
  match read.phase, read.terminal with
  | some phase, .joined (some transcript) =>
    if phase ≠ .held ∧ phase ≠ .pending ∧ read.claim = some request.binding ∧
        transcript.binding = request.binding ∧ transcript.work = request.work then
      check transcript.derivation transcript.report
    else none
  | _, _ => none

/-- Project a cold native `Observe` reply at the phase read before fallback.
The protocol projects the worker response only under the supplied trusted reads. -/
public def Readback.observe (read : Readback Binding Work) (request : Request Binding Work)
    (check : String → String → Option Evidence) : Option (Observation Evidence) :=
  read.phase.map fun phase => ⟨phase, (read.result request check).map Except.ok⟩

/-- Successful observation recovers the exact terminal result for the same
managed binding and selection. The phase remains the original local reading. -/
public theorem Readback.result_exact (read : Readback Binding Work) (request : Request Binding Work)
    (check : String → String → Option Evidence) (evidence : Evidence) :
    read.result request check = some evidence ↔
      ∃ phase transcript, read.phase = some phase ∧ read.terminal = .joined (some transcript) ∧
        phase ≠ .held ∧ phase ≠ .pending ∧ read.claim = some request.binding ∧
        transcript.binding = request.binding ∧ transcript.work = request.work ∧
        check transcript.derivation transcript.report = some evidence := by
  cases phase : read.phase with
  | none => simp [result, phase]
  | some observed =>
    cases terminal : read.terminal with
    | unavailable | prevented => simp [result, phase, terminal]
    | joined retained =>
      cases retained with
      | none => simp [result, phase, terminal]
      | some transcript => simp [result, phase, terminal, and_assoc]

/-- In the cold reply carrying a success, the phase remains the local read
and the named result comes from the exact terminal transcript. -/
public theorem Readback.observed_success_iff (read : Readback Binding Work) (request : Request Binding Work)
    (check : String → String → Option Evidence) (phase : Phase) (evidence : Evidence) :
    read.observe request check = some ⟨phase, some (.ok evidence)⟩ ↔
      read.phase = some phase ∧ read.result request check = some evidence := by
  cases localPhase : read.phase <;> cases checked : read.result request check <;>
    simp [observe, localPhase, checked]

/-- Instantiating the cold reader with the native checker identifies the
recorded occurrence and the exact Nix bundle supplying a successful reply. -/
public theorem Readback.observed_nix_result (read : Readback Binding Work) (request : Request Binding Work)
    (resolve : Work → NixSelection) {phase : Phase} {evidence : Evidence}
    (observed : read.observe request (checkNix (resolve request.work)) = some ⟨phase, some (.ok evidence)⟩) :
    let selection := resolve request.work
    ∃ transcript bundle,
      read.phase = some phase ∧ read.claim = some request.binding ∧
      read.terminal = .joined (some transcript) ∧ transcript.binding = request.binding ∧
      transcript.work = request.work ∧
      Hydra.Agent.interpretRealization selection.target selection.storeDir selection.job selection.output
        transcript.derivation transcript.report = .ok bundle ∧
      bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  let selection := resolve request.work
  obtain ⟨phaseRead, returned⟩ := (read.observed_success_iff request (checkNix selection) phase evidence).mp observed
  obtain ⟨_, transcript, _, terminal, _, _, claim, binding, work, checked⟩ :=
    (read.result_exact request (checkNix selection) evidence).mp returned
  obtain ⟨bundle, interpreted, derivation, outputs⟩ := checkNix_recovers_bundle _ _ _ checked
  exact ⟨transcript, bundle, phaseRead, claim, terminal, binding, work, interpreted, derivation, outputs⟩

/-- The worker's logical success proposal requires equality with the checked
result. The completion authority separately accepts or rejects that proposal. -/
public def Readback.propose (read : Readback Binding Work) (request : Request Binding Work)
    (check : String → String → Option Evidence) (submitted : Evidence) : Option Completion.Outcome :=
  if read.result request check = some submitted then some .succeeded else none

/-- The same physical phase admits success only on an exact checked payload.
A legacy joined marker can still justify quiescence outside this result check. -/
public theorem Readback.quiescence_without_result (request : Request Binding Work)
    (check : String → String → Option Evidence) (submitted : Evidence) :
    let read : Readback Binding Work := ⟨some .quiescent, some request.binding, .joined none⟩
    read.observe request check = some ⟨.quiescent, none⟩ ∧
      read.propose request check submitted = none := by
  exact ⟨rfl, rfl⟩

/-- A result may be recovered while the local claim is still charged. The
same payload is refused for another binding or selection, even if quiescent. -/
public theorem Readback.result_and_phase_cuts (request : Request Binding Work)
    (check : String → String → Option Evidence) (transcript : Transcript Binding Work) (evidence : Evidence)
    (binding : transcript.binding = request.binding) (work : transcript.work = request.work)
    (checked : check transcript.derivation transcript.report = some evidence) :
    let read : Readback Binding Work := ⟨some .active, some request.binding, .joined (some transcript)⟩
    read.observe request check = some ⟨.active, some (.ok evidence)⟩ ∧
      read.propose request check evidence = some .succeeded ∧
      ∀ (foreign : Request Binding Work),
        (foreign.binding ≠ request.binding ∨ foreign.work ≠ request.work) →
        ({ read with phase := some .quiescent }).propose foreign check evidence = none := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [observe, result, binding, work, checked]
  · simp [propose, result, binding, work, checked]
  · intro foreign different
    rcases different with mismatch | mismatch
    · simp [propose, result, Ne.symm mismatch]
    · simp [propose, result, work, Ne.symm mismatch]

end Hydra.Protocol.WorkerControl.ColdResult
