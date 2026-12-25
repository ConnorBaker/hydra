module

public import HydraWorker.ExecutionAuthority.Observation
import all HydraWorker.ExecutionAuthority.Core

/-! A proposal is an observation, classification and call of the worker's
own completion authority, in order. A successful IO return from the outer
operation can still contain a failed guard call or a refusal. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Completion

open Hydra.Agent.Control (DispatchHandle)

variable {OperationId Claimant Descriptor Output Decision : Type}

/-- The exact execution authority installed in this worker. Establishing
which durable history its methods implement is an adapter obligation. -/
public def UsesExecution (worker : Worker OperationId Claimant Descriptor Output Decision)
    (authority : Execution OperationId Claimant Descriptor Decision) : Prop :=
  ∀ handle, worker.execution handle = authority

/-- The guard installed for this handle. A remote service can retain the
original operation and descriptor when forwarding the call. -/
public def UsesExecutionAt (worker : Worker OperationId Claimant Descriptor Output Decision)
    (handle : Handle OperationId Claimant Descriptor)
    (authority : Execution OperationId Claimant Descriptor Decision) : Prop :=
  worker.execution handle = authority

end Hydra.Agent.ExecutionAuthority.Worker
