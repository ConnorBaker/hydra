module

public import Hydra.Agent.ExecutionAuthority
public import Hydra.Agent.NamedAuthority.Completion

/-! Direct Nix realization using a remote authority. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.ExecutionAuthority

/-- Resolve the immutable grant locally and run Nix on the worker host. -/
public def openNix (route : Route) (call : Call) (nix : System.FilePath)
    (resolve : String → IO NixSelection) (trustDirectSuccess := false) :
    IO (Worker UInt64 UInt64 String Store.Realization.Bundle) :=
  openWorker route call (fun h => do
    let job ← resolve h.dispatch.descriptor
    Hydra.Agent.realizeFrom nix job.origin job.target job.storeDir job.job job.output) trustDirectSuccess

/-- Nix realization changes the selected local action and retains the
dispatch-specific guard used for completion. -/
public theorem openNix_uses_execution {route : Route} {call : Call} {nix : System.FilePath}
    {resolve : String → IO NixSelection} {trust : Bool}
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle}
    {s t : ST.Internal.Void IO.RealWorld}
    (opened : openNix route call nix resolve trust s = .ok worker t) (h : Control.DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) := by
  unfold openNix at opened
  exact openWorker_uses_execution opened h

end Hydra.Agent.NamedAuthority
