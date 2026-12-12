module

public import Hydra.Agent.NamedAuthority.Worker
public import Hydra.Agent.ExecutionAuthority.Completion
import all Hydra.Agent.NamedAuthority.Worker
import all Hydra.Agent.ExecutionAuthority.Core
import all Hydra.Agent.ExecutionAuthority.Completion
import Hydra.EST

/-! Attribute a returned guarded receipt to the original remote dispatch. -/

namespace Hydra.Agent.NamedAuthority

open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {route : Route} {call : Call} {worker : Worker UInt64 UInt64 String Output}
  {h : DispatchHandle} {s t : Token}

/-- The direct worker keeps the original handle when constructing the guard. -/
public theorem openWorker_uses_execution {execute : DispatchHandle → IO Output} {trust : Bool}
    (opened : openWorker route call execute trust s = .ok worker t) (h : DispatchHandle) :
    worker.UsesExecutionAt h (route.execution call h) := by
  unfold openWorker openDirectWorker at opened
  obtain ⟨_, _, _, rest⟩ := EST.bind_ok.mp opened
  obtain ⟨_, _, _, ret⟩ := EST.bind_ok.mp rest
  cases ret
  rfl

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
