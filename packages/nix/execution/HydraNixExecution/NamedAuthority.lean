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

variable {route : Route} {call : Call} {nix : System.FilePath}
    {resolve : String → IO NixSelection} {trust : Bool} {source : ClaimSource} {observe : Option (NixObserver UInt64 UInt64 String)}
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle}
    {s t : ST.Internal.Void IO.RealWorld}

/-- The Nix worker uses the configured direct claim source. -/
public theorem openNix_uses_journal
    (opened : openNix route call nix resolve trust source observe s = .ok worker t) :
    UsesJournal worker route call source := by
  unfold openNix at opened
  exact openWorker_uses_journal opened

/-- Nix realization changes the selected local action and retains the
dispatch-specific guard used for completion. -/
public theorem openNix_uses_execution
    (opened : openNix route call nix resolve trust source observe s = .ok worker t) (h : Control.DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) := by
  unfold openNix at opened
  exact openWorker_uses_execution opened h

end Hydra.Agent.NamedAuthority
