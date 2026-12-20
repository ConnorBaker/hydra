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
  { key | ∃ dispatch, state.pendingDispatch key = some dispatch }

/-- An exact finite enumeration of eligible generations within the caller's
scope. Its order is immaterial. -/
public def Observes (scope : Set Key) (state : State OperationId Claimant Descriptor)
    (keys : List Key) : Prop :=
  keys.Nodup ∧ {key | key ∈ keys} = scope ∩ eligibleKeys state

/-- Discovery and the per-key observation identify the same generations. -/
public theorem mem_eligibleKeys_iff (state : State OperationId Claimant Descriptor) (key : Key) :
    key ∈ eligibleKeys state ↔ ∃ dispatch, state.pendingDispatch key = some dispatch :=
  Iff.rfl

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

end Hydra.Completion.DispatchDiscovery
