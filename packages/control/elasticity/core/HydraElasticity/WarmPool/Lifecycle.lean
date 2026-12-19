module

public import HydraElasticity.WarmPool
public import HydraWorkerRecovery.WorkerInstance

/-! A serialized provider for one installation. No grant or launch authority
is inferred from the provider's view. The caller must separately authorize
the transition and account for the whole execution boundary. -/

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)

/-- The opaque provider version identifies both the writer and its subject. -/
public structure Version where
  /-- Unique identity of the provisioned provider resource. -/
  installation : String
  /-- Stable worker key in the configured fleet. -/
  claimant : UInt64
  /-- Generation of the controller allowed to write. -/
  owner : Nat
  /-- Number of acknowledged writes, including unchanged desired state. -/
  revision : Nat
  /-- Observed worker lifetime, absent when stopped. -/
  actor : Option WorkerInstance
  deriving DecidableEq

/-- A conditional request carries the complete observation, including absence. -/
public structure Request where
  /-- Exact provider version observed before submitting the request. -/
  before : Version
  /-- Request one replica when true and zero otherwise. -/
  desired : Bool
  deriving DecidableEq

/-- A pending request has an unknown outcome until the actuator acknowledges it.
Only the latest acknowledged request is available for receipt lookup. -/
public inductive State where
  /-- A confirmed occurrence with an optional last acknowledgment. -/
  | stable (current : Version) (receipt : Option Request)
  /-- The recorded request may have reached the manager. -/
  | pending (request : Request)
  deriving DecidableEq

/-- Acquire ownership by comparison. Do not carry acknowledgments across owners. -/
public def replace : State → Version → Option State
  | .stable v _, expected =>
    if v = expected then some (.stable {v with owner := v.owner + 1} none) else none
  | .pending _, _ => none

/-- Reserve the exact effect before submitting anything to the external manager. -/
public def beginWrite : State → Request → Option State
  | .stable v _, r => if v = r.before then some (.pending r) else none
  | .pending _, _ => none

/-- Return only a retained acknowledgment. This operation cannot issue a write. -/
public def receipt : State → Request → Option Version
  | .stable v (some prior), r => if prior = r then some v else none
  | _, _ => none

/-- Match the state after synchronous completion. A repeated request for
one must preserve an existing actor. The provider must allocate a fresh
identity on each start from absence. -/
public def acknowledge (r : Request) (observed : Option WorkerInstance) : Option State :=
  if observed.isSome = r.desired ∧ (r.desired = true → r.before.actor.isSome = true →
      observed = r.before.actor) then
    some (.stable {r.before with revision := r.before.revision + 1, actor := observed} (some r))
  else none

/-- Every field of the comparison is necessary, even for a no-op. -/
public theorem accepted {s r t} (h : beginWrite s r = some t) :
    (∃ prior, s = .stable r.before prior) ∧ t = .pending r := by
  cases s <;> simp [beginWrite] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨_, rfl⟩, rfl⟩

/-- The unknown interval refuses stable ownership, effects and receipts. -/
public theorem blocked (pending r : Request) (expected : Version) :
    replace (.pending pending) expected = none ∧ beginWrite (.pending pending) r = none ∧
      receipt (.pending pending) r = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Handoff fences every delayed request from a previous owner, even if
the worker itself has not changed. -/
public theorem handedOver {s v t} (h : replace s v = some t)
    (r : Request) (old : r.before.owner ≤ v.owner) : beginWrite t r = none := by
  cases s <;> simp [replace] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [beginWrite]
  split
  · rename_i eq
    have := congrArg Version.owner eq
    simp only at this
    omega
  · rfl

/-- Success consumes the observed version, including same-state writes.
The exact request can retrieve its receipt but cannot execute again. -/
public theorem consumed {r actor s} (h : acknowledge r actor = some s) :
    beginWrite s r = none ∧ receipt s r =
      some {r.before with revision := r.before.revision + 1, actor := actor} := by
  unfold acknowledge at h
  split at h <;> simp at h
  subst s
  simp only [beginWrite, receipt, ite_true, and_true]
  split
  · rename_i eq
    have := congrArg Version.revision eq
    simp at this
  · rfl

end Hydra.Controller.WarmPool.Lifecycle
