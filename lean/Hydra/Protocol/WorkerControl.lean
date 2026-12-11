module

public import Hydra.Denotation.WorkerExecution
import all Hydra.Denotation.WorkerExecution

/-!
# Worker control session

These commands are scoped to one exact held dispatch. The local session
records what the worker establishes at each operation. Observing a result or
committing logical completion leaves the execution phase alone. A positive
quiescence step requires an observation from the execution boundary.
-/

namespace Hydra.Protocol.WorkerControl

open Hydra.WorkerExecution

/-- The checked result of one named output at the selected store. -/
public structure Evidence where
  /-- The selected derivation path. -/
  derivationPath : String
  /-- The output selected from that derivation. -/
  outputName : String
  /-- The path reported for the selected output. -/
  outputPath : String
  deriving DecidableEq, Repr

/-- Commands affecting one bound dispatch. -/
public inductive Command where
  /-- Bind one exact dispatch to the live worker. -/
  | bind
  /-- Start work or observe an existing start. -/
  | start
  /-- Read the worker phase and local result. -/
  | observe
  /-- Disable future starts under the bound identity. -/
  | revoke
  /-- Consult the whole-attempt quiescence observation. -/
  | confirmQuiescence
  /-- Propose success with the exact reported evidence. -/
  | complete (evidence : Evidence)
  /-- Release a hold after quiescence. -/
  | settle
  deriving DecidableEq, Repr

/-- A successful local step or an observation that leaves the execution phase
unchanged. `Confirmed` stands for positive evidence about this exact attempt
at the execution boundary. -/
public inductive Step (Confirmed : Prop) : Phase → Command → Phase → Prop where
  /-- Arm the exact launch identity. -/
  | bound : Step Confirmed .held .bind (Phase.held.advance (.begin : Event Unit))
  /-- Apply the reference start operation for this identity. -/
  | started (phase : Phase) : Step Confirmed phase .start phase.start.2
  /-- Read the current execution phase and result. -/
  | observed (phase : Phase) : Step Confirmed phase .observe phase
  /-- Observe logical completion through the existing evidenced completion type. -/
  | completed (phase : Phase) (evidence : Evidence) :
    Step Confirmed phase (.complete evidence) (phase.advance (.completion (.terminal (.succeeded evidence))))
  /-- Disable future starts and retain any active execution. -/
  | revoked (phase : Phase) :
    Step Confirmed phase .revoke (phase.advance (.revoke : Event Unit))
  /-- A quiescence query supplies no positive observation. -/
  | waiting (phase : Phase) : Step Confirmed phase .confirmQuiescence phase
  /-- A trusted positive observation establishes quiescence. -/
  | confirmed (phase : Phase) (observed : Confirmed) :
    Step Confirmed phase .confirmQuiescence (phase.advance (.confirmQuiescence : Event Unit))
  /-- The settlement command did not release a hold. -/
  | retained (phase : Phase) : Step Confirmed phase .settle phase
  /-- The exact hold is released in the quiescent phase. -/
  | released (phase : Phase) (quiescent : phase = .quiescent) :
    Step Confirmed phase .settle (phase.advance (.settle : Event Unit))

/-- A finite command trace with a checked execution phase at each boundary. -/
public inductive Trace (Confirmed : Prop) : Phase → List Command → Phase → Prop where
  /-- The empty trace remains in its starting phase. -/
  | nil (phase : Phase) : Trace Confirmed phase [] phase
  /-- Compose a command step with the rest of the session. -/
  | cons : Step Confirmed before command next → Trace Confirmed next commands final →
      Trace Confirmed before (command :: commands) final

/-- A live attempt reaches settlement in this sequence only with the explicit
quiescence premise for the step after revocation. -/
public theorem verified_settlement_trace {Confirmed : Prop} (verified : Confirmed) (evidence : Evidence) :
    Trace Confirmed .held [.bind, .start, .start, .observe, .complete evidence,
      .revoke, .confirmQuiescence, .settle] .settled := by
  exact .cons .bound (.cons (.started .pending) (.cons (.started .active)
    (.cons (.observed .active) (.cons (.completed .active evidence)
      (.cons (.revoked .active) (.cons (.confirmed .stopping verified)
        (.cons (.released .quiescent rfl) (.nil .settled))))))))

private theorem Step.keeps_live_without_quiescence {before after : Phase} {command : Command}
    (step : Step False before command after) (live : before.live) : after.live := by
  cases step with
  | bound => simp [Phase.live] at live
  | started => cases before <;> simp_all [Phase.live, Phase.start]
  | observed | waiting | retained => exact live
  | completed phase evidence =>
    rw [Phase.completion_keeps_phase]
    exact live
  | revoked => cases before <;> simp_all [Phase.live, Phase.advance]
  | confirmed _ impossible => exact impossible.elim
  | released _ ready => simp [ready, Phase.live] at live

/-- With no positive physical observation, every trace from live work
preserves potentially active execution and its hold. -/
public theorem live_without_quiescence {before after : Phase} {commands : List Command}
    (trace : Trace False before commands after) (live : before.live) : after.live ∧ after.holds := by
  have afterLive : after.live := by
    induction trace with
    | nil => exact live
    | cons step _ ih => exact ih (step.keeps_live_without_quiescence live)
  exact ⟨afterLive, Phase.outstanding_holds (.inl afterLive)⟩

end Hydra.Protocol.WorkerControl
