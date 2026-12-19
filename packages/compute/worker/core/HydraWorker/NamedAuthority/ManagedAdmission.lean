module

public import HydraWorker.NamedAuthority

/-! The two observations needed by a managed worker bound to one admitted
instance. The authority owns comparison and recovery. The executor's
boundary owns physical entry and its exclusion with retirement. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.Recovery (Claim ExecutionIdentity)

/-- Bind managed permission to the selected route, worker lifetime,
dispatch and protected execution occurrence. -/
public structure ManagedAdmission where
  /-- Consume a pending permission. A fresh receipt may start the handoff. -/
  claimAt : Route → WorkerInstance → DispatchHandle → ExecutionIdentity → IO Claim
  /-- Observe the original consumed permission while it can still enter.
  The response identifies the occurrence from this read. A retired or
  superseded permission and an obsolete instance give no usable answer.
  A positive read leaves physical entry to the executor's local guard. -/
  readLaunchableAt : Route → WorkerInstance → DispatchHandle → (occurrence : ExecutionIdentity) →
    IO (Option { observed : ExecutionIdentity // observed = occurrence })

namespace ManagedAdmission

/-- A dispatch whose claimant matches the selected route. -/
public abbrev Handle (route : Route) := { handle : DispatchHandle // handle.dispatch.claimant = route.claimant }

/-- The admission operations at one fixed history, scope and claimant. -/
public structure At (route : Route) where
  /-- Consume the pending permission for this dispatch and occurrence. -/
  claim : WorkerInstance → Handle route → ExecutionIdentity → IO Claim
  /-- Read the exact occurrence if its consumed permission still permits entry. -/
  readLaunchable : WorkerInstance → Handle route → (occurrence : ExecutionIdentity) →
    IO (Option { observed : ExecutionIdentity // observed = occurrence })

end ManagedAdmission

end Hydra.Agent.NamedAuthority
