module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Hydra.Denotation.WorkerRecovery
import Cslib.Foundations.Semantics.LTS.MapHom
import Cslib.Foundations.Semantics.LTS.Simulation
import all Hydra.Denotation.WorkerExecution
import all Hydra.Denotation.WorkerRecovery

/-!
# Worker control session

These commands are scoped to one exact held dispatch. The local session
records one cache's observations. A pending cache may predate another
worker's durable launch claim. Phase steps omit journal ownership, so
their composition alone cannot authorize a new claim or settlement. Observing a result or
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
  /-- Recover the exact binding of this live worker without arming it again. -/
  | rebound (phase : Phase) (boundAlready : phase ≠ .held) : Step Confirmed phase .bind phase
  /-- A refused start leaves this cache pending. The phase alone cannot
  distinguish preflight failure from a lost race for a shared claim. -/
  | preflightRefused : Step Confirmed .pending .start .pending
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
  /-- A managed claim can outlive a retirement request. The handoff
  still needs a whole-attempt observation at the execution boundary. -/
  | revokeDeferred : Step Confirmed .active .revoke .active
  /-- A managed worker found a prior claim even though this cache
  still shows the binding from before that claim. -/
  | pendingRevokeDeferred : Step Confirmed .pending .revoke .pending
  /-- A quiescence query supplies no positive observation. -/
  | waiting (phase : Phase) : Step Confirmed phase .confirmQuiescence phase
  /-- A trusted positive observation establishes quiescence. -/
  | confirmed (phase : Phase) (observed : Confirmed) :
    Step Confirmed phase .confirmQuiescence (phase.advance (.confirmQuiescence : Event Unit))
  /-- Whole-attempt evidence for a consumed managed claim can reach
  the stale cache directly, without a local start or local reply. -/
  | pendingConfirmed (observed : Confirmed) :
    Step Confirmed .pending .confirmQuiescence .quiescent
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
  | observed | waiting | retained | rebound | preflightRefused | revokeDeferred
  | pendingRevokeDeferred => exact live
  | pendingConfirmed impossible => exact impossible.elim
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

/-- The command-labelled view of one held execution. -/
public def session (Confirmed : Prop) : Cslib.LTS Phase Command := ⟨Step Confirmed⟩

/-- Local traces and CSLib multi-step transitions describe exactly the same
command lists and endpoint phases for one cache. -/
public theorem trace_iff_mtr {Confirmed : Prop} {before after : Phase} {commands : List Command} :
    Trace Confirmed before commands after ↔ (session Confirmed).MTr before commands after := by
  constructor
  · intro trace
    induction trace with
    | nil => exact .refl
    | cons step _ ih => exact .stepL step ih
  · intro path
    induction path with
    | refl => exact .nil _
    | stepL step _ ih => exact .cons step ih

section Replay

variable {Confirmed : Prop} {before after : Phase} {commands : List Command}

/-- The first bind arms the held reservation. Every other exact bind at
this worker recovers the same phase, including the settled tombstone. -/
public theorem bind_iff :
    Step Confirmed before .bind after ↔ after = before.advance (.begin : Event Unit) := by
  constructor
  · intro step
    cases step with
    | bound => rfl
    | rebound _ boundAlready => cases before <;> simp_all [Phase.advance]
  · rintro rfl
    cases before
    · exact .bound
    all_goals exact .rebound _ (by decide)

/-- A live rebind preserves both the next start response and the capacity
charge. The phase rules here assume one exact handle and one authority. -/
public theorem rebind_stutters (bound : before ≠ .held) (step : Step Confirmed before .bind after) :
    after = before ∧ after.start = before.start ∧ (after.holds ↔ before.holds) := by
  cases step with
  | bound => contradiction
  | rebound => exact ⟨rfl, rfl, Iff.rfl⟩

/-- Local result when the pending cache's launch guard allows or refuses
a fresh start. A refusal does not establish global claim availability. -/
@[expose] public def pendingStart (admitted : Bool) : StartResult × Phase :=
  if admitted then Phase.pending.start else (.unavailable, .pending)

/-- Both outcomes of a pending Start and only those outcomes occur in the
command projection. Only the accepted branch exercises the permission. -/
public theorem pending_start_iff :
    Step Confirmed .pending .start after ↔ ∃ admitted, after = (pendingStart admitted).2 := by
  constructor
  · intro step
    cases step with
    | preflightRefused => exact ⟨false, rfl⟩
    | started => exact ⟨true, rfl⟩
  · rintro ⟨(_ | _), rfl⟩
    · exact .preflightRefused
    · exact .started _

/-- A preflight refusal preserves the local pending phase and hold.
The reference phase would admit a start. The actual worker must still
acquire any required shared claim. -/
public theorem refusal_preserves_permission :
    let refused := pendingStart false
    refused.1 = .unavailable ∧ refused.2.holds ∧ refused.2.outstanding ∧
      refused.2.start = (.started, .active) ∧ ¬ Step Confirmed refused.2 .settle .settled := by
  refine ⟨rfl, Phase.outstanding_holds (.inr rfl), .inr rfl, rfl, ?_⟩
  intro released
  change Step Confirmed .pending .settle .settled at released
  cases released

/-- The same command sequence can leave a permission pending or consumed.
Dropping the Start outcome and phase observations loses this distinction. -/
public theorem advance_outcomes :
    let commands := [Command.bind, .observe, .start, .observe]
    Trace Confirmed .held commands .pending ∧ Trace Confirmed .held commands .active ∧
      Phase.pending.start.1 ≠ Phase.active.start.1 := by
  exact ⟨.cons .bound (.cons (.observed _) (.cons .preflightRefused
      (.cons (.observed _) (.nil _)))),
    .cons .bound (.cons (.observed _) (.cons (.started _) (.cons (.observed _) (.nil _)))),
    by decide⟩

/-- Retry after refusal can start the same permission. Another advance
recovers only the active observation. Retirement rebinds once more and
keeps the managed claim charged without a positive boundary observation. -/
public theorem retry_and_defer :
    Trace False .held [.bind, .observe, .start, .observe,
      .bind, .observe, .start, .observe, .bind, .observe,
      .bind, .revoke, .confirmQuiescence] .active ∧ Phase.active.holds := by
  refine ⟨?_, Phase.outstanding_holds (.inl trivial)⟩
  exact .cons .bound (.cons (.observed _) (.cons .preflightRefused (.cons (.observed _)
    (.cons (.rebound _ (by decide)) (.cons (.observed _) (.cons (.started _)
      (.cons (.observed _) (.cons (.rebound _ (by decide)) (.cons (.observed _)
        (.cons (.rebound _ (by decide)) (.cons .revokeDeferred
          (.cons (.waiting _) (.nil _)))))))))))))

/-- The final local phase is reachable in the reference phase machine.
The witness does not reconstruct actual physical events. In particular,
a confirmation from a stale pending cache can account for a start already
consumed elsewhere. It does not exercise another permission. -/
public theorem Trace.effects (trace : Trace Confirmed before commands after) :
    ∃ events : List (Event Unit), events.foldl Phase.advance before = after := by
  induction trace with
  | nil => exact ⟨[], rfl⟩
  | @cons phase _ _ _ _ step _ ih =>
    obtain ⟨events, effects⟩ := ih
    cases step with
    | bound => exact ⟨.begin :: events, effects⟩
    | started =>
      refine ⟨.start :: events, ?_⟩
      cases phase <;> exact effects
    | completed =>
      rw [Phase.completion_keeps_phase] at effects
      exact ⟨events, effects⟩
    | revoked => exact ⟨.revoke :: events, effects⟩
    | confirmed => exact ⟨.confirmQuiescence :: events, effects⟩
    | pendingConfirmed => exact ⟨.start :: .confirmQuiescence :: events, effects⟩
    | released => exact ⟨.settle :: events, effects⟩
    | _ => exact ⟨events, effects⟩

/-- Even with arbitrarily many intervening rebinds, an already consumed
launch cannot start again. -/
public theorem no_second_start (trace : Trace Confirmed .active commands after) :
    after.start.1 ≠ .started := by
  obtain ⟨events, rfl⟩ := trace.effects
  exact Phase.no_second_start .pending events rfl

/-- Delayed retries cannot rearm a retired identity, even after settlement. -/
public theorem retired_stays_disabled (trace : Trace Confirmed before commands after)
    (closed : before.retired) : after.start = (.unavailable, after) := by
  obtain ⟨events, reached⟩ := trace.effects
  have retired : after.retired := reached ▸ Phase.retired_through_events events closed
  cases after <;> simp_all [Phase.start, Phase.retired]

end Replay

namespace Managed

open Cslib

/-- The attempt, execution boundary occurrence, and recovery epoch already
recorded by the authority that consumed the launch permission. -/
public structure Binding (Attempt Occurrence : Type) where
  /-- The exact immutable dispatch whose hold was charged. -/
  attempt : Attempt
  /-- The execution occurrence within the protecting boundary. -/
  occurrence : Occurrence
  /-- The recovery authority epoch retained at the effect. -/
  epoch : Nat

/-- A candidate from the execution boundary and its whole-attempt snapshot.
The deployment interprets the occurrence, inventory, and closure evidence. -/
public structure Quiescence (Attempt Occurrence : Type) where
  /-- The execution occurrence that the boundary has closed. -/
  occurrence : Occurrence
  /-- The bound attempt's scoped snapshot of work and launch permissions. -/
  observation : WorkerRecovery.Observation Attempt Occurrence

variable {Attempt Occurrence : Type}

/-- Retain a candidate only for the exact occurrence and epoch of this attempt,
with coverage of every required occurrence and a closed launch boundary. -/
public def Quiescence.Exact (evidence : Quiescence Attempt Occurrence)
    (binding : Binding Attempt Occurrence) (required : Set Occurrence) (closed : Prop) : Prop :=
  evidence.occurrence = binding.occurrence ∧ evidence.observation.epoch = binding.epoch ∧
    evidence.observation.Eligible binding.attempt required closed

/-- The durable part of the session begins after consumption. The potentially
active case includes a lost reply before physical handoff is known to occur. -/
public inductive Retained (Evidence : Type) where
  /-- The claim is consumed and may still account for work. -/
  | consumed
  /-- The retained evidence authorizes release of the charged hold. -/
  | quiescent (evidence : Evidence)
  /-- The hold has been released and the same evidence remains available. -/
  | settled (evidence : Evidence)

/-- The authority's phase for capacity and launch accounting. -/
public def Retained.phase {Evidence : Type} : Retained Evidence → Phase
  | .consumed => .active
  | .quiescent _ => .quiescent
  | .settled _ => .settled

/-- Evidence survives both loss of the local attachment and settlement. -/
public def Retained.evidence {Evidence : Type} : Retained Evidence → Option Evidence
  | .consumed => none
  | .quiescent evidence | .settled evidence => some evidence

/-- Process replacement discards the attachment and preserves the journal. -/
public structure State (Attempt Occurrence : Type) where
  /-- The observation retained by the launch and reservation authorities. -/
  retained : Retained (Quiescence Attempt Occurrence)
  /-- Whether this supervisor has recovered the exact dispatch locally. -/
  attached : Bool

/-- The subscriber has lost its local binding after the launch claim committed. -/
public def State.initial : State Attempt Occurrence := ⟨.consumed, false⟩

/-- Distinguish a fresh release from observation of an already released hold. -/
public inductive Settlement where
  /-- The worker has no matching local attachment. -/
  | unknown
  /-- The consumed claim has no retained evidence authorizing release. -/
  | busy
  /-- The hold is settled. An exact repeat reports that it released no new hold. -/
  | settled (releasedNow : Bool)

/-- Local replies and separately recorded authority effects. A binding reply
identifies the dispatch and the occurrence it recovers. -/
public inductive Label (Attempt Occurrence : Type) where
  /-- Supervisor loss forgets local attachment. -/
  | loseAttachment
  /-- Report whether the requested binding was locally recovered. -/
  | binding (requested : Binding Attempt Occurrence) (attached : Bool)
  /-- Reply to an attempted start after consumption. -/
  | start (reply : StartResult)
  /-- Retain the closure observation before emitting any confirmation reply. -/
  | recordQuiet
  /-- Report whether the worker observed retained quiescence evidence. -/
  | confirmation (recorded : Bool)
  /-- Reply to an exact request to settle the hold. -/
  | settlement (reply : Settlement)

variable {binding : Binding Attempt Occurrence} {required : Set Occurrence}
  {closed : Quiescence Attempt Occurrence → Prop}

/-- A replacement reads the retained claim, refuses a fresh start, and only
authorizes settlement after evidence has been retained at the boundary. -/
public inductive Step (binding : Binding Attempt Occurrence) (required : Set Occurrence)
    (closed : Quiescence Attempt Occurrence → Prop) :
    State Attempt Occurrence → Label Attempt Occurrence → State Attempt Occurrence → Prop where
  | detached (state) : Step binding required closed state .loseAttachment { state with attached := false }
  | attached (state) :
      Step binding required closed state (.binding binding true) { state with attached := true }
  | attachUnavailable (state) (requested) :
      Step binding required closed state (.binding requested false) state
  | startUnavailable (state) : Step binding required closed state (.start .unavailable) state
  | recordQuiet (evidence) (exact : evidence.Exact binding required (closed evidence)) :
      Step binding required closed ⟨.consumed, true⟩ .recordQuiet ⟨.quiescent evidence, true⟩
  | confirmUnavailable (state) : Step binding required closed state (.confirmation false) state
  | confirmed (state) (bound : state.attached = true) (recorded : state.retained.evidence.isSome) :
      Step binding required closed state (.confirmation true) state
  | unknown (retained) : Step binding required closed ⟨retained, false⟩ (.settlement .unknown) ⟨retained, false⟩
  | busy : Step binding required closed ⟨.consumed, true⟩ (.settlement .busy) ⟨.consumed, true⟩
  | released (evidence) :
      Step binding required closed ⟨.quiescent evidence, true⟩ (.settlement (.settled true)) ⟨.settled evidence, true⟩
  | replayed (evidence) :
      Step binding required closed ⟨.settled evidence, true⟩ (.settlement (.settled false)) ⟨.settled evidence, true⟩

/-- The response-labelled local recovery session. -/
public def session (binding : Binding Attempt Occurrence) (required : Set Occurrence)
    (closed : Quiescence Attempt Occurrence → Prop) :
    LTS (State Attempt Occurrence) (Label Attempt Occurrence) := ⟨Step binding required closed⟩

/-- Successful attachment matches the retained identity and does not change
the durable claim, its quiescence evidence, or the charged phase. -/
public theorem attachment_preserves_execution {before after : State Attempt Occurrence}
    {requested : Binding Attempt Occurrence}
    (step : (session binding required closed).Tr before (.binding requested true) after) :
    requested = binding ∧ after.retained = before.retained ∧ after.attached = true := by
  change Step binding required closed before (.binding requested true) after at step
  cases step
  exact ⟨rfl, rfl, rfl⟩

private theorem Step.exact_evidence {before after : State Attempt Occurrence} {label}
    (step : Step binding required closed before label after)
    (prior : ∀ evidence, before.retained.evidence = some evidence → evidence.Exact binding required (closed evidence)) :
    ∀ evidence, after.retained.evidence = some evidence → evidence.Exact binding required (closed evidence) := by
  cases step with
  | recordQuiet recorded exact =>
    intro evidence same
    have equal : recorded = evidence := Option.some.inj same
    exact equal ▸ exact
  | _ => exact prior

/-- Whatever replies were lost, any reachable released hold carries the
retained observation for that exact attempt, occurrence, and epoch. -/
public theorem settlement_requires_exact_evidence {after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr .initial labels after)
    (released : ¬ after.retained.phase.holds) :
    ∃ evidence, after.retained.evidence = some evidence ∧ evidence.Exact binding required (closed evidence) := by
  have inductiveProof {before final : State Attempt Occurrence} {events}
      (steps : (session binding required closed).MTr before events final)
      (prior : ∀ evidence, before.retained.evidence = some evidence →
        evidence.Exact binding required (closed evidence)) :
      ∀ evidence, final.retained.evidence = some evidence → evidence.Exact binding required (closed evidence) := by
    induction steps with
    | refl => exact prior
    | stepL step _ ih => exact ih (Step.exact_evidence step prior)
  have retained := inductiveProof trace (by intro _ impossible; cases impossible)
  cases phase : after.retained with
  | consumed => exact (released (by simp [phase, Retained.phase, Phase.holds])).elim
  | quiescent =>
    exact (released (by simp [phase, Retained.phase, Phase.holds])).elim
  | settled evidence => exact ⟨evidence, rfl, retained evidence (by rw [phase]; rfl)⟩

/-- A finite recovery prefix never makes the old permission exercisable and
never observes a fresh start. -/
public theorem consumed_never_rearms {before after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr before labels after) :
    after.retained.phase.start.1 ≠ .started ∧ .start .started ∉ labels := by
  constructor
  · cases after.retained <;> simp [Retained.phase, Phase.start]
  · induction trace with
    | refl => simp
    | stepL step _ ih => cases step <;> simp [ih]

/-- A faithful execution-boundary reading and a complete occurrence scope
make a released hold sound for both physical work and exercisable permissions. -/
public theorem settlement_accounts_for_occurrences {after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr .initial labels after)
    (released : ¬ after.retained.phase.holds) (actual : WorkerRecovery.Inventory Occurrence)
    (coherent : ∀ evidence, after.retained.evidence = some evidence → evidence.observation.Interprets actual)
    (coverage : actual.outstanding ⊆ required) :
    ∃ evidence, after.retained.evidence = some evidence ∧ actual.outstanding = ∅ ∧ closed evidence := by
  obtain ⟨evidence, retained, _, _, eligible⟩ := settlement_requires_exact_evidence trace released
  exact ⟨evidence, retained, evidence.observation.no_outstanding eligible (coherent evidence retained) coverage,
    eligible.2.2.2⟩

/-- A supervisor can lose its attachment after evidence commits and recover
settlement through the original retained identity without a new launch. -/
public theorem recover_committed_quiescence (evidence : Quiescence Attempt Occurrence)
    (exact : evidence.Exact binding required (closed evidence)) :
    (session binding required closed).MTr .initial
      [.binding binding true, .start .unavailable, .recordQuiet, .loseAttachment,
        .binding binding true, .confirmation true, .settlement (.settled true)]
      ⟨.settled evidence, true⟩ := by
  exact .stepL (.attached _) (.stepL (.startUnavailable _) (.stepL (.recordQuiet evidence exact)
    (.stepL (.detached _) (.stepL (.attached _) (.stepL (.confirmed _ rfl rfl)
      (.stepL (.released evidence) .refl))))))

/-- Attachment and process replacement have no command in the physical-phase
view. The quiescence effect projects even if its caller never receives a reply. -/
public def Label.commands : Label Attempt Occurrence → List Command
  | .loseAttachment | .binding .. => []
  | .start _ => [.start]
  | .recordQuiet | .confirmation _ => [.confirmQuiescence]
  | .settlement _ => [.settle]

private theorem project_step {before after : State Attempt Occurrence} {label}
    (step : Step binding required closed before label after) :
    (WorkerControl.session (∃ evidence : Quiescence Attempt Occurrence,
      evidence.Exact binding required (closed evidence))).MTr
      before.retained.phase label.commands after.retained.phase := by
  cases step with
  | detached | attached | attachUnavailable => exact .refl
  | startUnavailable =>
    rcases before with ⟨retained, _⟩
    cases retained <;> exact .stepL (.started _) .refl
  | recordQuiet evidence exact =>
    exact .stepL (.confirmed .active ⟨evidence, exact⟩) .refl
  | confirmUnavailable | confirmed => exact .stepL (.waiting _) .refl
  | unknown | busy | replayed => exact .stepL (.retained _) .refl
  | released => exact .stepL (.released .quiescent rfl) .refl

/-- The recovery session simulates the physical-phase command session. The
response-level invariants are retained in the finer recovery trace. -/
public theorem project_trace {before after : State Attempt Occurrence} {labels}
    (trace : (session binding required closed).MTr before labels after) :
    (WorkerControl.session (∃ evidence : Quiescence Attempt Occurrence,
      evidence.Exact binding required (closed evidence))).MTr
      before.retained.phase (labels.flatMap Label.commands) after.retained.phase := by
  let map := Language.Hom.lift (Label.commands (Attempt := Attempt) (Occurrence := Occurrence))
  have simulation : (session binding required closed).IsSimulationMap
      ((WorkerControl.session (∃ evidence : Quiescence Attempt Occurrence,
        evidence.Exact binding required (closed evidence))).mapHom map)
      (·.retained.phase) := by
    intro source label target step
    simpa [map, Language.Hom.lift_eq_flatMap] using project_step step
  simpa only [map, Language.Hom.lift_eq_flatMap] using LTS.mapHom_mTr.mp (simulation.sim_trace trace)

namespace Stale

/-!
One cache bound before another worker consumed the shared claim. A cache
can learn quiescence from fresh or retained evidence. Its view can lag
the authority. All starts consult the same durable claim history.
-/

/-- This cache still displays pending until it learns the exact evidence. -/
@[expose] public def phase : Retained (Quiescence Attempt Occurrence) → Phase
  | .consumed => .pending
  | .quiescent _ => .quiescent
  | .settled _ => .settled

/-- Local observations of one cache after the shared claim was consumed.
The command projection alone cannot distinguish a claimed revoke from
retirement of an unused permission. -/
public inductive Step (binding : Binding Attempt Occurrence) (required : Set Occurrence)
    (closed : Quiescence Attempt Occurrence → Prop) :
    Retained (Quiescence Attempt Occurrence) → Command → Retained (Quiescence Attempt Occurrence) → Prop where
  /-- Recover the binding in this cache. -/
  | rebound (state) : Step binding required closed state .bind state
  /-- A consumed claim cannot be awarded again. -/
  | unavailable (state) : Step binding required closed state .start state
  /-- Read the cached phase. -/
  | observed (state) : Step binding required closed state .observe state
  /-- The retirement authority found a prior claim. -/
  | claimed (state) : Step binding required closed state .revoke state
  /-- No new evidence became available to this cache. -/
  | waiting (state) : Step binding required closed state .confirmQuiescence state
  /-- Learn the exact retained evidence before reporting quiescence. -/
  | confirmed (evidence) (exact : evidence.Exact binding required (closed evidence)) :
      Step binding required closed .consumed .confirmQuiescence (.quiescent evidence)
  /-- Settlement did not change the cached phase. -/
  | retained (state) : Step binding required closed state .settle state
  /-- A successful settlement keeps the evidence that authorized it. -/
  | settled (evidence) :
      Step binding required closed (.quiescent evidence) .settle (.settled evidence)

/-- Retirement and replay on one stale cache. -/
@[expose] public def session (binding : Binding Attempt Occurrence) (required : Set Occurrence)
    (closed : Quiescence Attempt Occurrence → Prop) :
    LTS (Retained (Quiescence Attempt Occurrence)) Command := ⟨Step binding required closed⟩

variable {before after : Retained (Quiescence Attempt Occurrence)} {c : Command} {cs : List Command}

/-- Projection keeps the pending reply to retirement and the subsequent
positive confirmation as separate observations. -/
public theorem Step.project (step : Step binding required closed before c after) :
    WorkerControl.Step (∃ e : Quiescence Attempt Occurrence, e.Exact binding required (closed e))
      (phase before) c (phase after) := by
  cases step with
  | rebound state => exact .rebound _ (by cases before <;> simp [phase])
  | unavailable state =>
    cases before
    · exact .preflightRefused
    · exact .started .quiescent
    · exact .started .settled
  | observed => exact .observed _
  | claimed state =>
    cases before
    · exact .pendingRevokeDeferred
    · exact .revoked .quiescent
    · exact .revoked .settled
  | waiting => exact .waiting _
  | confirmed e exact => exact .pendingConfirmed ⟨e, exact⟩
  | retained => exact .retained _
  | settled => exact .released _ rfl

/-- A stale cache establishes a legal phase sequence at every prefix. -/
public theorem project_trace (trace : (session binding required closed).MTr before cs after) :
    Trace (∃ e : Quiescence Attempt Occurrence, e.Exact binding required (closed e))
      (phase before) cs (phase after) := by
  induction trace with
  | refl => exact .nil _
  | stepL step _ ih => exact .cons (Step.project step) ih

/-- On this cache, Start always stutters. The corresponding shared
permission has already been consumed even while the cache is pending. -/
public theorem no_launch (step : Step binding required closed before .start after) :
    after = before ∧ phase after ≠ .active ∧ after.phase.start.1 ≠ .started := by
  cases step
  cases before <;> exact ⟨rfl, by simp [phase], by simp [Retained.phase, Phase.start]⟩

/-- Without the exact retained evidence, repeated retirement and settlement
attempts leave this cache pending. Other caches can be ahead of this one. -/
public theorem exact_or_pending (trace : (session binding required closed).MTr .consumed cs after) :
    after = .consumed ∨ ∃ e, after.evidence = some e ∧ e.Exact binding required (closed e) := by
  let valid := fun state : Retained (Quiescence Attempt Occurrence) =>
    state = .consumed ∨ ∃ e, state.evidence = some e ∧ e.Exact binding required (closed e)
  suffices ∀ {a b cmds}, (session binding required closed).MTr a cmds b → valid a → valid b from
    this trace (.inl rfl)
  intro a b cmds steps
  induction steps with
  | refl => exact id
  | stepL step _ ih =>
    intro h
    apply ih
    change Step _ _ _ _ _ _ at step
    cases step with
    | confirmed e exact => exact .inr ⟨e, rfl, exact⟩
    | settled e => exact .inr (h.resolve_left (by intro h; cases h))
    | _ => exact h

/-- A positive trace through the stale cache includes the pending reply
to retirement and still needs a distinct confirmation to settle. -/
public theorem retire (e : Quiescence Attempt Occurrence)
    (exact : e.Exact binding required (closed e)) :
    (session binding required closed).MTr .consumed
      [.start, .revoke, .confirmQuiescence, .settle] (.settled e) := by
  exact .stepL (.unavailable _) (.stepL (.claimed _) (.stepL (.confirmed e exact)
    (.stepL (.settled _) .refl)))

/-- Phase-only composition forgets the shared claim. It permits a later
fresh launch or unused retirement after a deferred revoke. Neither is
justified for this consumed claim. -/
public theorem phase_only_ablation :
    Trace False .pending [.revoke, .start] .active ∧
    Trace False .pending [.revoke, .revoke, .settle] .settled ∧
    ¬ WorkerControl.Step False .pending .confirmQuiescence .quiescent := by
  refine ⟨.cons .pendingRevokeDeferred (.cons (.started .pending) (.nil _)),
    .cons .pendingRevokeDeferred (.cons (.revoked .pending)
      (.cons (.released .quiescent rfl) (.nil _))), ?_⟩
  intro step
  cases step with
  | pendingConfirmed impossible => exact impossible

end Stale

end Managed
end Hydra.Protocol.WorkerControl
