module

public import HydraCompletionApi.GrantRecovery

/-!
# Discovery of currently granted work

After losing its hints and remembered keys, a controller can observe the
generations in its scope that have a current recoverable dispatch. The
observation concerns one committed state. Each dispatch descriptor comes
from a grant. Admission before the first grant has its own observations.
Eligibility can change after discovery, so a caller still looks up the
current dispatch before it attempts work.
-/

namespace Hydra.Completion.DispatchDiscovery

open GrantRecovery (Receipt Request State)

variable {OperationId Claimant Descriptor : Type*}

/-- Every generation for which current authority selects a recoverable dispatch. -/
public def eligibleKeys (state : State OperationId Claimant Descriptor) : Set Key :=
  Prod.fst '' state.eligibleDispatches

/-- An exact finite enumeration of eligible generations within the caller's
scope. Its order is immaterial. -/
public def Observes (scope : Set Key) (state : State OperationId Claimant Descriptor)
    (keys : List Key) : Prop :=
  keys.Nodup ∧ {key | key ∈ keys} = scope ∩ eligibleKeys state

/-- Discovery and the per-key observation identify the same generations. -/
public theorem mem_eligibleKeys_iff (state : State OperationId Claimant Descriptor) (key : Key) :
    key ∈ eligibleKeys state ↔ ∃ dispatch, state.pendingDispatch key = some dispatch := by
  constructor
  · rintro ⟨⟨_, operation⟩, eligible, rfl⟩
    obtain ⟨dispatch, pending, _⟩ := (state.mem_eligibleDispatches_iff _ operation).mp eligible
    exact ⟨dispatch, pending⟩
  · rintro ⟨dispatch, pending⟩
    exact ⟨(key, dispatch.operation),
      (state.mem_eligibleDispatches_iff key dispatch.operation).mpr ⟨dispatch, pending, rfl⟩, rfl⟩

/-- In any reachable state, every pending assignment can be discovered. An
unassigned reservation and a terminal generation have no pending assignment. -/
public theorem mem_eligibleKeys_iff_authority
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    {state : State OperationId Claimant Descriptor}
    (history : Relation.ReflTransGen State.Step State.empty state) (key : Key) :
    key ∈ eligibleKeys state ↔ ∃ assignment, state.authority key = .pending (some assignment) := by
  rw [mem_eligibleKeys_iff]
  constructor
  · rintro ⟨dispatch, found⟩
    exact ⟨dispatch.assignment, state.pending_dispatch_authority key found⟩
  · rintro ⟨assignment, pending⟩
    obtain ⟨_, _, _, found⟩ := State.pending_dispatch_of_steps history key assignment pending
    exact ⟨_, found⟩

/-- A finite list denotes the observation when it contains each in-scope
generation with a current dispatch exactly once. -/
public theorem observes_iff (scope : Set Key) (state : State OperationId Claimant Descriptor)
    (keys : List Key) :
    Observes scope state keys ↔ keys.Nodup ∧
      ∀ key, key ∈ keys ↔ key ∈ scope ∧ ∃ dispatch, state.pendingDispatch key = some dispatch := by
  unfold Observes
  rw [Set.ext_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_eligibleKeys_iff]

/-- An exact observation includes a key precisely when it is in scope and has
a recoverable dispatch at the observed state. -/
public theorem Observes.mem_iff {scope : Set Key} {state : State OperationId Claimant Descriptor}
    {keys : List Key} (observed : Observes scope state keys) (key : Key) :
    key ∈ keys ↔ key ∈ scope ∧ ∃ dispatch, state.pendingDispatch key = some dispatch :=
  ((observes_iff scope state keys).mp observed).2 key

/-- Recovering a recorded receipt preserves the discovery observation, including
when a successful receipt belongs to an older assignment. -/
public theorem observes_replay_iff
    [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
    (scope : Set Key) (keys : List Key) (state : State OperationId Claimant Descriptor)
    (key : Key) (operation : OperationId) (request : Request Claimant Descriptor) (receipt : Receipt)
    (recorded : state.records (key, operation) = some ⟨request, receipt⟩) :
    Observes scope (state.grant key operation request).2 keys ↔ Observes scope state keys := by
  rw [State.replay state key operation request receipt recorded]

end Hydra.Completion.DispatchDiscovery
