module

public import HydraWorkerRpc.NamedAuthority.Worker
public import HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerRpc.NamedAuthority.Worker
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import HydraFoundation.EST

/-! Attribute a returned guarded receipt to the original remote dispatch. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {route : Route} {call : Call} {worker : Worker UInt64 UInt64 String Output}
  {h : DispatchHandle} {s t : Token}

/-- A direct worker uses this exact journal and has no managed claim path. -/
public def UsesJournal (worker : Worker UInt64 UInt64 String Output)
    (route : Route) (call : Call) (source : ClaimSource) : Prop :=
  worker.launches = some (route.journal call source) ∧ worker.managed = none

/-- Installing a local admission check preserves the configured claim source. -/
public theorem UsesJournal.withLaunchCheck {source : ClaimSource}
    (uses : UsesJournal worker route call source) (check : DispatchHandle → IO Bool) :
    UsesJournal (worker.withLaunchCheck check) route call source := uses

variable {execute : DispatchHandle → IO Output} {trust : Bool} {source : ClaimSource}

private theorem installed
    (opened : openWorker route call execute trust source s = .ok worker t) :
    UsesJournal worker route call source ∧
    ∀ h, worker.UsesExecutionAt h (route.execution call h) := by
  unfold openWorker openDirectWorker at opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp rest
  cases ret
  exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Opening the worker fixes the claim source in its launch journal. -/
public theorem openWorker_uses_journal
    (opened : openWorker route call execute trust source s = .ok worker t) :
    UsesJournal worker route call source :=
  (installed opened).1

/-- The direct worker keeps the original handle when constructing the guard. -/
public theorem openWorker_uses_execution
    (opened : openWorker route call execute trust source s = .ok worker t) (h : DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) :=
  (installed opened).2 h

/-- Any returned guard receipt for this handle comes from the corresponding
typed resolve call, including the immutable operation and descriptor. The
transport must establish attribution to its configured server. -/
public theorem complete_resolve {classify : Except IO.Error Output → IO (Option Outcome)}
    {decision : Outcome} {receipt : Authorized.ResolveResult}
    (uses : worker.UsesExecutionAt h (route.execution call h))
    (completed : worker.complete h classify s = .ok (.proposed decision (.ok receipt)) t) :
    ∃ u, call route (.resolve h decision) u = .ok (.resolve receipt) t := by
  obtain ⟨_, _, _, u, _, _, _, _, guard⟩ := Worker.complete_proposed completed
  have called := guard.call_at uses
  simp only [Route.execution, and_self, ↓reduceIte] at called
  obtain ⟨reply, _, ran, ret⟩ := EST.bind_ok.mp called
  cases reply <;> cases ret
  exact ⟨_, ran⟩

end Hydra.Agent.NamedAuthority
