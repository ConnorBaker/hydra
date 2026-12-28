module

public import HydraCompletionApi.EvidencedCompletion
public import HydraAuthority.ExecutionAdmission

/-!
# One physical execution per reservation

The scope is a fixed reservation and execution identity. A durable permission
can exist before the physical start. The execution boundary must arbitrate
starting and revocation for that identity. A revocation disables every future
start under that permission. Already active work can continue until a trusted
observation establishes quiescence for the whole attempt.

A completion observation records the request decision. An execution may
still occupy capacity after that observation. To interpret containment or an
external worker attestation, the caller must account for all physically active
work and every permission that can still be exercised, with distinct physical
occurrences represented by distinct model identities. A worker that loses its
local state still needs a way to recover the execution identity or disable its
outstanding starts before granting new permissions.
-/

namespace Hydra.WorkerExecution

/-- The execution authority for one held reservation and its fixed identity. -/
public inductive Phase where
  /-- The reservation is held and no launch permission has been issued. -/
  | held
  /-- A launch permission is outstanding. -/
  | pending
  /-- The first physical start consumed the launch permission. -/
  | active
  /-- Further starts are disabled and the running work awaits quiescence. -/
  | stopping
  /-- Further starts are disabled and physical work is absent. -/
  | quiescent
  /-- The reservation was released while the identity remained retired. -/
  | settled
  deriving DecidableEq, Repr

/-- The authority's response to a start under the fixed execution identity. -/
public inductive StartResult where
  /-- This call performed the transition to physical execution. -/
  | started
  /-- The start for this identity was recorded and the execution is still in its active phase. -/
  | existing
  /-- The identity has no permission to start. -/
  | unavailable
  deriving DecidableEq, Repr

/-- Operations and observations affecting one execution identity. -/
public inductive Event (Reference : Type*) where
  /-- Issue the durable permission for this identity. -/
  | begin
  /-- Exercise the permission at the physical execution boundary. -/
  | start
  /-- Disable future starts at that boundary. -/
  | revoke
  /-- Observe, through containment or trusted attestation, that the attempt is quiescent. -/
  | confirmQuiescence
  /-- Release the hold after confirmed quiescence. -/
  | settle
  /-- Observe the request's logical completion, including its accepted success evidence. -/
  | completion (observed : Completion.Observation (Completion.Evidenced.Decision Reference))

namespace Phase

variable {Reference : Type*}

/-- The physical execution may still be active in these phases. -/
public def live : Phase → Prop
  | .active | .stopping => True
  | _ => False

/-- Future starts are disabled in these phases. -/
public def retired : Phase → Prop
  | .stopping | .quiescent | .settled => True
  | _ => False

/-- The capacity hold remains charged until settlement. -/
public def holds (phase : Phase) : Prop := phase ≠ .settled

/-- An outstanding identity is active or has a launch permission. -/
public def outstanding (phase : Phase) : Prop := phase.live ∨ phase = .pending

/-- Both active work and an outstanding permission retain their capacity hold. -/
public theorem outstanding_holds {phase : Phase} (accounted : phase.outstanding) : phase.holds := by
  cases phase <;> simp_all [outstanding, live, holds]

/-- Exercise or repeat the launch for this identity. An active repeat observes
the existing execution. -/
public def start : Phase → StartResult × Phase
  | .pending => (.started, .active)
  | .active => (.existing, .active)
  | phase => (.unavailable, phase)

/-- Observe the reply when it arrives while retaining the actual state change. -/
public def observeStart (phase : Phase) (delivered : Bool) : Option StartResult × Phase :=
  let result := phase.start
  (if delivered then some result.1 else none, result.2)

/-- Advance execution authority for an event scoped to its fixed identity. -/
public def advance : Phase → Event Reference → Phase
  | .held, .begin => .pending
  | phase, .start => phase.start.2
  | .held, .revoke | .pending, .revoke => .quiescent
  | .active, .revoke => .stopping
  | .active, .confirmQuiescence | .stopping, .confirmQuiescence => .quiescent
  | .quiescent, .settle => .settled
  | phase, _ => phase

/-- Reply delivery leaves the actual start transition unchanged. -/
public theorem observeStart_state (phase : Phase) (delivered : Bool) :
    (phase.observeStart delivered).2 = phase.start.2 := by
  simp [observeStart]

/-- Moving a fixed identity from pending to active preserves its contribution
to the outstanding attempts. -/
public theorem start_keeps_outstanding (phase : Phase) :
    phase.start.2.outstanding ↔ phase.outstanding := by
  cases phase <;> simp [start, outstanding, live]

/-- If the original call never reached the physical start transition, the
permission remains pending and the exact retry performs its first start. -/
public theorem retry_without_prior_start :
    Phase.pending.observeStart true = (some .started, .active) := by
  simp [observeStart, start]

/-- Retrying after the first physical start lost its reply observes that
execution with the same identity. -/
public theorem lost_start_reply_repeat :
    (Phase.pending.observeStart false).2.observeStart true = (some .existing, .active) := by
  simp [observeStart, start]

/-- A completion observation leaves execution authority and its hold intact. -/
public theorem completion_keeps_phase (phase : Phase) (observed : Completion.Observation (Completion.Evidenced.Decision Reference)) :
    phase.advance (.completion observed) = phase := by
  cases phase <;> rfl

/-- Revocation of active work keeps its execution and allocation accounted for. -/
public theorem revoke_active_retains_capacity :
    let revoked := Phase.active.advance (.revoke : Event Unit)
    revoked.retired ∧ revoked.live ∧ revoked.holds := by
  simp [advance, retired, live, holds]

/-- A settlement command releases a hold exactly from confirmed quiescence. -/
public theorem settle_releases_iff (phase : Phase) :
    phase.holds ∧ ¬ (phase.advance (.settle : Event Unit)).holds ↔ phase = .quiescent := by
  cases phase <;> simp [holds, advance]

private theorem retired_start {phase : Phase} (closed : phase.retired) :
    phase.start = (.unavailable, phase) := by
  cases phase <;> simp_all [retired, start]

/-- Once retired, the same execution identity remains retired after every event. -/
public theorem retired_through_events {phase : Phase} (events : List (Event Reference))
    (closed : phase.retired) :
    (events.foldl Phase.advance phase).retired := by
  apply List.foldlRecOn events Phase.advance closed
  intro current invariant event _
  cases current <;> cases event <;> simp_all [advance, retired, start]

/-- A delayed start under a retired identity creates no execution, including
after later begin requests, completion observations, or settlement. -/
public theorem delayed_start_after_retirement {phase : Phase} (events : List (Event Reference))
    (closed : phase.retired) :
    let current := events.foldl Phase.advance phase
    current.start.1 ≠ .started ∧ current.start.2 = current := by
  dsimp only
  simp [retired_start (retired_through_events events closed)]

/-- After the first physical start, exact repetitions and intervening events
under this identity cannot create another execution. -/
public theorem no_second_start (phase : Phase) (events : List (Event Reference))
    (started : phase.start.1 = .started) :
    (events.foldl Phase.advance phase.start.2).start.1 ≠ .started := by
  have active : phase.start.2 = .active := by
    cases phase <;> simp_all [start]
  have consumed : let current := events.foldl Phase.advance phase.start.2
      current = .active ∨ current.retired := by
    apply List.foldlRecOn (motive := fun current => current = .active ∨ current.retired)
      events Phase.advance (.inl active)
    intro current invariant event _
    cases current <;> cases event <;> simp_all [advance, retired, start]
  dsimp only at consumed
  rcases consumed with activeNow | closed
  · rw [activeNow]
    simp [start]
  · rw [retired_start closed]
    simp

end Phase

/-- A coherent observation transfers the held capacity bound to all actual
active attempts and exercisable permissions. The occurrence inventory must
cover the whole physical scope, and its interpretation preserves distinct
physical occurrences even when they present the same logical handle. -/
public theorem observed_outstanding_capacity {Physical Attempt Allocation : Type*}
    (phase : Attempt → Phase) (allocation : Attempt → Allocation)
    (observe : Physical → Attempt) (active pending : Set Physical) (occurrences : Finset Physical)
    (actualHolds : Set Allocation) (held : Finset Allocation) (limit : ℕ)
    (complete : (↑occurrences : Set Physical) = active ∪ pending)
    (faithful : Set.InjOn observe (active ∪ pending))
    (activeRepresents : ∀ occurrence ∈ active, (phase (observe occurrence)).live)
    (pendingRepresents : ∀ occurrence ∈ pending, phase (observe occurrence) = .pending)
    (coherentHolds : (↑held : Set Allocation) = actualHolds)
    (requiredHolds : ∀ attempt, (phase attempt).holds → allocation attempt ∈ actualHolds)
    (exclusive : Set.InjOn allocation {attempt | (phase attempt).outstanding})
    (within : held.card ≤ limit) :
    Set.MapsTo (allocation ∘ observe) ↑occurrences ↑held ∧
      Set.InjOn (allocation ∘ observe) ↑occurrences ∧ occurrences.card ≤ limit := by
  have included : Set.MapsTo observe ↑occurrences {attempt | (phase attempt).outstanding} := by
    intro occurrence member
    rw [complete] at member
    rcases (Set.mem_union (x := occurrence) (a := active) (b := pending)).mp member with live | ready
    · exact Or.inl (activeRepresents occurrence live)
    · exact Or.inr (pendingRepresents occurrence ready)
  have covered : Set.MapsTo (allocation ∘ observe) ↑occurrences ↑held := by
    intro occurrence member
    rw [coherentHolds]
    exact requiredHolds _ (Phase.outstanding_holds (included member))
  have injective := exclusive.comp (complete.symm ▸ faithful) included
  exact ⟨covered, injective,
    ExecutionAdmission.active_card_le _ occurrences held limit covered injective within⟩

end Hydra.WorkerExecution
