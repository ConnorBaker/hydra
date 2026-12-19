module

public import HydraAuthority.Fencing
public import HydraAuthority.WorkerExecution
import all HydraAuthority.Fencing
import all HydraAuthority.WorkerExecution

/-!
# Recovery of a held execution

A recovering caller observes physical work and still-exercisable launch
permissions. Positive evidence can identify an existing execution. An absence
claim needs coverage of the required scope and a closed launch boundary. The
boundary guard checks the exact held attempt and the current recovery epoch
when confirming quiescence. An adapter supplies authentication, coherent
inventory readings, and evidence for closure of the launch boundary.
-/

namespace Hydra.WorkerRecovery

open WorkerExecution

/-- Physical occurrences for one attempt at a single observation. Identities
distinguish distinct work, including work behind an external executor. -/
public structure Inventory (Occurrence : Type*) where
  /-- Physical work that is still active. -/
  live : Set Occurrence
  /-- Launch rights that can still be exercised, including an in-flight start. -/
  permissions : Set Occurrence

/-- Both kinds of outstanding occurrence prevent settling the allocation. -/
public def Inventory.outstanding {Occurrence : Type*} (inventory : Inventory Occurrence) :
    Set Occurrence :=
  inventory.live ∪ inventory.permissions

/-- A snapshot about one held attempt at one authority epoch. -/
public structure Observation (Attempt Occurrence : Type*) where
  /-- The identity of the held execution, independent of the caller. -/
  attempt : Attempt
  /-- The recovery authority's epoch at the snapshot. -/
  epoch : Nat
  /-- The physical occurrence domain inspected by this snapshot. -/
  scope : Set Occurrence
  /-- The active work and pending starts observed within this domain. -/
  inventory : Inventory Occurrence

variable {Attempt Occurrence : Type*}

/-- Interpret this snapshot as an exact restriction of one physical inventory.
Obtaining that inventory and authenticating its binding are adapter obligations. -/
public def Observation.Interprets (observation : Observation Attempt Occurrence)
    (actual : Inventory Occurrence) : Prop :=
  observation.inventory.live = observation.scope ∩ actual.live ∧
    observation.inventory.permissions = observation.scope ∩ actual.permissions

/-- An authenticated positive observation can support attaching to one
existing physical occurrence at the current attempt and epoch. Unobserved
occurrences elsewhere in the scope need not be resolved to make this claim. -/
public def Observation.Adoptable (observation : Observation Attempt Occurrence)
    (attempt : Attempt) (epoch : Nat) (occurrence : Occurrence) : Prop :=
  observation.attempt = attempt ∧ observation.epoch = epoch ∧
    occurrence ∈ observation.inventory.live

/-- A faithful adoption observation identifies exactly an inspected live
occurrence under the asserted binding. It conveys no new launch permission. -/
public theorem Observation.adoptable_iff (observation : Observation Attempt Occurrence)
    {actual : Inventory Occurrence} (faithful : observation.Interprets actual)
    (attempt : Attempt) (epoch : Nat) (occurrence : Occurrence) :
    observation.Adoptable attempt epoch occurrence ↔
      observation.attempt = attempt ∧ observation.epoch = epoch ∧
        occurrence ∈ observation.scope ∧ occurrence ∈ actual.live := by
  rw [Observation.Adoptable, faithful.1, Set.mem_inter_iff]

/-- At one physical inventory, checking a union of scopes for quietness
agrees with checking the separate scopes. The same inventory is essential. -/
public theorem quiet_union_iff (inventory : Inventory Occurrence) (left right : Set Occurrence) :
    (left ∪ right) ∩ inventory.outstanding = ∅ ↔
      left ∩ inventory.outstanding = ∅ ∧ right ∩ inventory.outstanding = ∅ := by
  rw [Set.union_inter_distrib_right]
  simp

/-- This candidate covers the required scope and sees no outstanding work or
permission. The caller must also establish that future launch is disabled.
A missing or incomplete report supplies no candidate. -/
public def Observation.Eligible (observation : Observation Attempt Occurrence)
    (attempt : Attempt) (required : Set Occurrence) (launchClosed : Prop) : Prop :=
  observation.attempt = attempt ∧ required ⊆ observation.scope ∧
    observation.inventory.outstanding = ∅ ∧ launchClosed

/-- The declared scope contains all outstanding occurrences for this attempt
at the effect. Exact coverage and absence imply actual absence. -/
public theorem Observation.no_outstanding (observation : Observation Attempt Occurrence)
    {actual : Inventory Occurrence} {attempt : Attempt} {required : Set Occurrence}
    {launchClosed : Prop} (eligible : observation.Eligible attempt required launchClosed)
    (faithful : observation.Interprets actual) (all : actual.outstanding ⊆ required) :
    actual.outstanding = ∅ := by
  apply Set.subset_empty_iff.mp
  intro occurrence member
  have inside := eligible.2.1 (all member)
  have observed : occurrence ∈ observation.inventory.outstanding := by
    rcases member with active | pending
    · exact .inl (by rw [faithful.1]; exact ⟨inside, active⟩)
    · exact .inr (by rw [faithful.2]; exact ⟨inside, pending⟩)
  rw [eligible.2.2.1] at observed
  exact observed

/-- The attempt retained with the phase at the authority that tracks its hold. -/
public structure HeldExecution (Attempt : Type*) where
  /-- Immutable identity of the held execution in this state. -/
  attempt : Attempt
  /-- Its physical execution and reservation phase. -/
  phase : Phase

private def quiesce (phase : Phase) : Phase :=
  (phase.advance (.revoke : Event Unit)).advance (.confirmQuiescence : Event Unit)

private theorem quiesce_ready {phase : Phase} (held : phase.holds) :
    quiesce phase = .quiescent := by
  cases phase <;> simp_all [quiesce, Phase.advance, Phase.holds]

/-- The authority checks the evidence against the attempt it holds, at the
effect that records the confirmation. Confirmation precedes settlement.

Specification-only (`noncomputable`): `Observation.Eligible` branches on `Set Occurrence`
membership/subset, `Attempt` equality without `[DecidableEq Attempt]`, and an arbitrary
`launchClosed : Prop`, so this is a semantic model transition rather than a runtime op. -/
public noncomputable def confirm (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence) :
    Fencing.State (HeldExecution Attempt) :=
  open Classical in
  if observation.Eligible state.observation.attempt required launchClosed then
    state.publish observation.epoch { state.observation with phase := quiesce state.observation.phase }
  else state

/-- Epoch mismatch or missing eligibility leaves the entire state unchanged. -/
public theorem confirm_refused (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (refused : observation.epoch ≠ state.epoch ∨
      ¬ observation.Eligible state.observation.attempt required launchClosed) :
    confirm state required launchClosed observation = state := by
  classical
  rcases refused with stale | incomplete
  · by_cases eligible : observation.Eligible state.observation.attempt required launchClosed
    · simp [confirm, eligible, Fencing.State.publish, stale]
    · simp [confirm, eligible]
  · simp [confirm, incomplete]

/-- A report for a different attempt cannot change this hold, even at the
correct epoch with complete inventory and a closed launch boundary. -/
public theorem confirm_wrong_attempt (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (mismatch : observation.attempt ≠ state.observation.attempt) :
    confirm state required launchClosed observation = state :=
  confirm_refused state required launchClosed observation (.inr fun eligible => mismatch eligible.1)

/-- Confirmation leaves the identity retained at the effect unchanged. -/
public theorem confirm_preserves_attempt (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence) :
    (confirm state required launchClosed observation).observation.attempt = state.observation.attempt := by
  classical
  by_cases eligible : observation.Eligible state.observation.attempt required launchClosed
  · by_cases authorized : observation.epoch = state.epoch <;>
      simp [confirm, eligible, Fencing.State.publish, authorized]
  · simp [confirm, eligible]

/-- A matched confirmation records quiescence. Measuring a snapshot alone
does not modify the phase or release the reservation. -/
public theorem confirm_accepted (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (held : state.observation.phase.holds) (epoch : observation.epoch = state.epoch)
    (eligible : observation.Eligible state.observation.attempt required launchClosed) :
    (confirm state required launchClosed observation).observation.phase = .quiescent := by
  classical
  simp [confirm, eligible, Fencing.State.publish, epoch, quiesce_ready held]

/-- An accepted recovery confirmation retires the exact identity for all
subsequent events. A delayed start cannot create another execution. -/
public theorem confirmed_attempt_stays_retired (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (held : state.observation.phase.holds) (epoch : observation.epoch = state.epoch)
    (eligible : observation.Eligible state.observation.attempt required launchClosed) {Reference : Type*}
    (events : List (Event Reference)) :
    let phase := (confirm state required launchClosed observation).observation.phase
    let current := events.foldl Phase.advance phase
    current.start.1 ≠ .started ∧ current.start.2 = current := by
  rw [confirm_accepted state required launchClosed observation held epoch eligible]
  exact Phase.delayed_start_after_retirement events (by simp [Phase.retired])

/-- Once a newer epoch has been installed, the older snapshot cannot change
the hold even after more authority or publication steps at the boundary. -/
public theorem stale_confirmation_after_install {before after : Fencing.State (HeldExecution Attempt)}
    {installed : Nat} (required : Set Occurrence) (launchClosed : Prop)
    (observation : Observation Attempt Occurrence) (older : observation.epoch < installed)
    (steps : Relation.ReflTransGen Fencing.State.Step (before.install installed) after) :
    confirm after required launchClosed observation = after := by
  classical
  by_cases eligible : observation.Eligible after.observation.attempt required launchClosed
  · simp only [confirm, ite_eq_left eligible]
    exact Fencing.State.stale_after_install older steps _
  · simp [confirm, eligible]

/-- From a potentially live phase, recovery followed by settlement releases
the hold exactly when the candidate passes the whole-attempt guard. Under a
faithful snapshot the accepted release has no remaining physical work or
exercisable permission at that boundary. -/
public theorem recovery_releases_iff (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (live : state.observation.phase.live) :
    ¬ ((confirm state required launchClosed observation).observation.phase.advance
      (.settle : Event Unit)).holds ↔
      observation.epoch = state.epoch ∧ observation.Eligible state.observation.attempt required launchClosed := by
  classical
  have held := Phase.outstanding_holds (.inl live)
  constructor
  · intro released
    by_cases verified :
        observation.epoch = state.epoch ∧ observation.Eligible state.observation.attempt required launchClosed
    · exact verified
    · have unchanged := confirm_refused state required launchClosed observation
        (not_and_or.mp verified)
      rw [unchanged] at released
      have ready := (Phase.settle_releases_iff state.observation.phase).mp ⟨held, released⟩
      rw [ready] at live
      simp [Phase.live] at live
  · rintro ⟨epoch, eligible⟩
    rw [confirm_accepted state required launchClosed observation held epoch eligible]
    exact ((Phase.settle_releases_iff .quiescent).mpr rfl).2

/-- Releasing a formerly live hold under a valid recovery observation accounts
for both kinds of occurrence and establishes the closed launch boundary. -/
public theorem recovery_release_sound (state : Fencing.State (HeldExecution Attempt))
    (required : Set Occurrence) (launchClosed : Prop) (observation : Observation Attempt Occurrence)
    (actual : Inventory Occurrence) (live : state.observation.phase.live)
    (faithful : observation.Interprets actual) (all : actual.outstanding ⊆ required)
    (released : ¬ ((confirm state required launchClosed observation).observation.phase.advance
      (.settle : Event Unit)).holds) :
    actual.outstanding = ∅ ∧ launchClosed := by
  have eligible := ((recovery_releases_iff state required launchClosed observation live).mp released).2
  exact ⟨observation.no_outstanding eligible faithful all, eligible.2.2.2⟩

/-- Durable retirement of an unused permission can establish quiescence
without an inventory query. Retirement after a consumed permission requires
separate evidence, even when the start reply was lost and a logical decision
has already been observed. The execution boundary must implement the race as
one comparison between consumption and retirement. -/
public theorem consumed_permission_remains_held {Reference : Type*}
    (decision : Completion.Evidenced.Observation Reference) (delivered : Bool) :
    (Phase.pending.advance (.revoke : Event Unit)) = .quiescent ∧
      let recovered := ((Phase.pending.observeStart delivered).2.advance (.completion decision))
        |>.advance (.revoke : Event Unit)
      recovered.live ∧ recovered.retired ∧ recovered.holds := by
  rw [Phase.completion_keeps_phase, Phase.observeStart_state]
  exact ⟨rfl, Phase.revoke_active_retains_capacity.2.1,
    Phase.revoke_active_retains_capacity.1, Phase.revoke_active_retains_capacity.2.2⟩

/-- An exact empty view of part of the domain is compatible with a launch
permission outside that view. Missing work is not a release observation. -/
public theorem partial_empty_inventory_counterexample :
    let actual : Inventory Bool := ⟨∅, {true}⟩
    let observation : Observation Unit Bool := ⟨(), 0, {false}, ⟨∅, ∅⟩⟩
    observation.Interprets actual ∧ observation.inventory.outstanding = ∅ ∧
      true ∈ actual.outstanding ∧ ¬ observation.Eligible () Set.univ True := by
  simp [Observation.Interprets, Observation.Eligible, Inventory.outstanding]

end Hydra.WorkerRecovery
