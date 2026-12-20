module

public import HydraElasticity.WarmPool
public import HydraFoundationAlgebras.FencedCell
public import HydraWorkerRecovery.WorkerInstance

/-! A serialized provider for one installation. No grant or launch authority
is inferred from the provider's view. The caller must separately authorize
the transition and account for the whole execution boundary. -/

namespace Hydra.Controller.WarmPool.Lifecycle

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell

/-- Subject payload carried by the versioned two-phase CAS cell. -/
public structure Payload where
  /-- Unique identity of the provisioned provider resource. -/
  installation : String
  /-- Stable worker key in the configured fleet. -/
  claimant : UInt64
  /-- Observed worker lifetime, absent when stopped. -/
  actor : Option WorkerInstance
  deriving DecidableEq, Repr

/-- The opaque provider version identifies both the writer and its subject. -/
public abbrev Version := TwoPhaseCAS.Version Payload

/-- A conditional request carries the complete observation, including absence. -/
public structure Request where
  /-- Exact provider version observed before submitting the request. -/
  before : Version
  /-- Request one replica when true and zero otherwise. -/
  desired : Bool
  deriving DecidableEq, Repr

/-- A pending request has an unknown outcome until the actuator acknowledges it.
Only the latest acknowledged request is available for receipt lookup. -/
public abbrev State := TwoPhaseCAS.Phase Payload Request

/-- Match the state after synchronous completion. A repeated request for
one must preserve an existing actor. The provider must allocate a fresh
identity on each start from absence. -/
public def acknowledge (r : Request) (observed : Option WorkerInstance) : Option State :=
  if observed.isSome = r.desired ∧ (r.desired = true → r.before.value.actor.isSome = true →
      observed = r.before.value.actor) then
    some (TwoPhaseCAS.commit r.before r { r.before.value with actor := observed })
  else none

end Hydra.Controller.WarmPool.Lifecycle
