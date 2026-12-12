module

public import Hydra.Denotation.WorkerExecution

/-!
A cold worker reads its local attachment before reading the protected
execution boundary. Model the reply at that local phase observation. The
managed journal must recognize the dispatch and the boundary must return the
exact terminal record and selected work. These observations concern historical
realization. Physical settlement and logical resolution use their own guards.
-/

namespace Hydra.Protocol.WorkerControl.ColdResult

open Hydra.WorkerExecution (Phase)

/-- The exact dispatch and occurrence that the caller asks to recover,
together with the immutable work named by that dispatch. -/
public structure Request (Binding Work : Type) where
  /-- The held dispatch and protected execution occurrence. -/
  binding : Binding
  /-- The selection declared for that occurrence. -/
  work : Work

/-- The terminal record and its original attribution. The adapter supplies
the payload interpreted under the original selection. -/
public structure Transcript (Binding Work Payload : Type) where
  /-- The dispatch and execution occurrence included with the result. -/
  binding : Binding
  /-- The selected work retained by the executor. -/
  work : Work
  /-- What the protecting boundary retained from that execution. -/
  payload : Payload

/-- The observations distinguished by the protecting boundary. -/
public inductive Terminal (Binding Work Payload : Type) where
  /-- The reader has no trusted terminal record. -/
  | unavailable
  /-- The protecting boundary closed before physical admission. -/
  | prevented
  /-- Whole-action termination was recorded, with a result if one was retained. -/
  | joined (result : Option (Transcript Binding Work Payload))

/-- Inputs to one cold observation after checking the exact local handle.
The local phase may precede the terminal read. -/
public structure Readback (Binding Work Payload : Type) where
  /-- The worker's local phase, if the handle was attached. -/
  phase : Option Phase
  /-- The binding recovered by the protected managed journal lookup. -/
  claim : Option Binding
  /-- The boundary's retained terminal observation. -/
  terminal : Terminal Binding Work Payload

variable {Binding Work Payload Evidence : Type} [DecidableEq Binding] [DecidableEq Work]

/-- Apply the selected work's checker only to a transcript attributed to the
requested binding and immutable selection. -/
public def Request.checkTranscript (request : Request Binding Work)
    (transcript : Transcript Binding Work Payload) (check : Payload → Option Evidence) :
    Option Evidence :=
  if transcript.binding = request.binding ∧ transcript.work = request.work then
    check transcript.payload
  else none

/-- Accepted evidence identifies the exact binding, work, and checked payload. -/
public theorem Request.checkTranscript_exact (request : Request Binding Work)
    (transcript : Transcript Binding Work Payload) (check : Payload → Option Evidence)
    (evidence : Evidence) :
    request.checkTranscript transcript check = some evidence ↔
      transcript.binding = request.binding ∧ transcript.work = request.work ∧
        check transcript.payload = some evidence := by
  simp [checkTranscript, and_assoc]

/-- A further interpretation of an accepted payload commutes with checking
its attribution. -/
public theorem Request.checkTranscript_bind {Result : Type} (request : Request Binding Work)
    (transcript : Transcript Binding Work Payload) (check : Payload → Option Evidence)
    (project : Evidence → Option Result) :
    (request.checkTranscript transcript check).bind project =
      request.checkTranscript transcript (fun payload => (check payload).bind project) := by
  by_cases attributed : transcript.binding = request.binding ∧ transcript.work = request.work <;>
    simp [checkTranscript, attributed]

/-- A closed or joined occurrence with no matching checked payload supplies
no successful result. Use the decoded, checked logical identities here. -/
public def Readback.result (read : Readback Binding Work Payload) (request : Request Binding Work)
    (check : Payload → Option Evidence) : Option Evidence :=
  match read.phase, read.terminal with
  | some phase, .joined (some transcript) =>
    if phase ≠ .held ∧ phase ≠ .pending ∧ read.claim = some request.binding then
      request.checkTranscript transcript check
    else none
  | _, _ => none

/-- Project a cold observation at the phase read before fallback. The
projection concerns historical evidence supplied by the trusted reads. -/
public def Readback.observe (read : Readback Binding Work Payload) (request : Request Binding Work)
    (check : Payload → Option Evidence) : Option (Phase × Option Evidence) :=
  read.phase.map fun phase => (phase, read.result request check)

/-- Projecting accepted evidence preserves the observed phase and agrees
with performing both interpretations inside the cold observation. -/
public theorem Readback.observe_bind {Result : Type} (read : Readback Binding Work Payload)
    (request : Request Binding Work) (check : Payload → Option Evidence)
    (project : Evidence → Option Result) :
    (read.observe request check).map (fun observed => (observed.1, observed.2.bind project)) =
      read.observe request (fun payload => (check payload).bind project) := by
  have binds : (read.result request check).bind project =
      read.result request (fun payload => (check payload).bind project) := by
    cases phase : read.phase with
    | none => simp [result, phase]
    | some observed =>
      cases terminal : read.terminal with
      | unavailable | prevented => simp [result, phase, terminal]
      | joined retained =>
        cases retained with
        | none => simp [result, phase, terminal]
        | some transcript =>
          simp only [result, phase, terminal]
          split <;> simp [Request.checkTranscript_bind]
  simp [observe, Option.map_map, Function.comp_def, binds]

/-- Successful observation recovers the exact terminal result for the same
managed binding and selection. The phase remains the original local reading. -/
public theorem Readback.result_exact (read : Readback Binding Work Payload) (request : Request Binding Work)
    (check : Payload → Option Evidence) (evidence : Evidence) :
    read.result request check = some evidence ↔
      ∃ phase transcript, read.phase = some phase ∧ read.terminal = .joined (some transcript) ∧
        phase ≠ .held ∧ phase ≠ .pending ∧ read.claim = some request.binding ∧
        transcript.binding = request.binding ∧ transcript.work = request.work ∧
        check transcript.payload = some evidence := by
  cases phase : read.phase with
  | none => simp [result, phase]
  | some observed =>
    cases terminal : read.terminal with
    | unavailable | prevented => simp [result, phase, terminal]
    | joined retained =>
      cases retained with
      | none => simp [result, phase, terminal]
      | some transcript => simp [result, phase, terminal, Request.checkTranscript_exact, and_assoc]

/-- In the cold reply carrying a success, the phase remains the local read
and the evidence comes from the exact terminal transcript. -/
public theorem Readback.observed_success_iff (read : Readback Binding Work Payload)
    (request : Request Binding Work) (check : Payload → Option Evidence) (phase : Phase) (evidence : Evidence) :
    read.observe request check = some (phase, some evidence) ↔
      read.phase = some phase ∧ read.result request check = some evidence := by
  cases localPhase : read.phase <;> cases checked : read.result request check <;>
    simp [observe, localPhase, checked]

/-- The worker's logical success proposal requires equality with the checked
result. The completion authority separately accepts or rejects that proposal. -/
public def Readback.propose [DecidableEq Evidence] (read : Readback Binding Work Payload)
    (request : Request Binding Work) (check : Payload → Option Evidence)
    (submitted : Evidence) : Option Completion.Outcome :=
  if read.result request check = some submitted then some .succeeded else none

/-- The same physical phase admits success only on an exact checked payload.
A terminal marker can still justify quiescence outside this result check. -/
public theorem Readback.quiescence_without_result [DecidableEq Evidence] (request : Request Binding Work)
    (check : Payload → Option Evidence) (submitted : Evidence) :
    let read : Readback Binding Work Payload := ⟨some .quiescent, some request.binding, .joined none⟩
    read.observe request check = some ⟨.quiescent, none⟩ ∧
      read.propose request check submitted = none := by
  exact ⟨rfl, rfl⟩

/-- A result may be recovered while the local claim is still charged. The
same payload is refused for another binding or selection, even if quiescent. -/
public theorem Readback.result_and_phase_cuts [DecidableEq Evidence] (request : Request Binding Work)
    (check : Payload → Option Evidence) (transcript : Transcript Binding Work Payload) (evidence : Evidence)
    (binding : transcript.binding = request.binding) (work : transcript.work = request.work)
    (checked : check transcript.payload = some evidence) :
    let read : Readback Binding Work Payload := ⟨some .active, some request.binding, .joined (some transcript)⟩
    read.observe request check = some (.active, some evidence) ∧
      read.propose request check evidence = some .succeeded ∧
      ∀ (foreign : Request Binding Work),
        (foreign.binding ≠ request.binding ∨ foreign.work ≠ request.work) →
        ({ read with phase := some .quiescent }).propose foreign check evidence = none := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [observe, result, Request.checkTranscript, binding, work, checked]
  · simp [propose, result, Request.checkTranscript, binding, work, checked]
  · intro foreign different
    rcases different with mismatch | mismatch
    · simp [propose, result, Ne.symm mismatch]
    · simp [propose, result, Request.checkTranscript, work, Ne.symm mismatch]

end Hydra.Protocol.WorkerControl.ColdResult
