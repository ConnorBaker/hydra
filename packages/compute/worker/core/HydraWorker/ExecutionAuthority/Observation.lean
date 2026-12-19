module

public import HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Core

/-! The phase of a positive observation is the one read from the locked
cache for this exact handle. Managed result recovery can change the reply.
The cache may advance as soon as the lock is released. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.WorkerExecution (Phase)

open Hydra.Agent.Control (DispatchHandle)

end Hydra.Agent.ExecutionAuthority.Worker
