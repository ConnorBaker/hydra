module

public import HydraWorker.ExecutionAuthority.Observation
import all HydraWorker.ExecutionAuthority.Core

/-! A proposal is an observation, classification and call of the worker's
own completion authority, in order. A successful IO return from the outer
operation can still contain a failed guard call or a refusal. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Completion

open Hydra.Agent.Control (DispatchHandle)

/-- The exact execution authority installed in this worker. Establishing
which durable history its methods implement is an adapter obligation. -/
public def UsesExecution (worker : Worker UInt64 UInt64 String Output Decision)
    (authority : Execution UInt64 UInt64 String Decision) : Prop :=
  ∀ handle, worker.execution handle = authority

/-- The guard installed for this handle. A remote service can retain the
original operation and descriptor when forwarding the call. -/
public def UsesExecutionAt (worker : Worker UInt64 UInt64 String Output Decision)
    (handle : DispatchHandle) (authority : Execution UInt64 UInt64 String Decision) : Prop :=
  worker.execution handle = authority

end Hydra.Agent.ExecutionAuthority.Worker
