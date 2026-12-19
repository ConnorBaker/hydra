module

public import HydraNixExecution.ExecutionAuthority
public import HydraWorker.NamedAuthority.Completion

/-! Direct Nix realization using a remote authority. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.ExecutionAuthority

/-- Resolve the immutable grant locally and run Nix on the worker host. -/
public def openNix (route : Route) (call : Call) (nix : System.FilePath)
    (resolve : String → IO NixSelection) (trustDirectSuccess := false) (source : ClaimSource := .direct)
    (observe : Option (NixObserver UInt64 UInt64 String) := none) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle) :=
  openWorker route call (fun h => do
    let job ← resolve h.dispatch.descriptor
    job.run nix h observe)
    trustDirectSuccess source

end Hydra.Agent.NamedAuthority
