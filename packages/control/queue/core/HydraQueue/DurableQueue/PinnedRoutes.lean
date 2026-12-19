module

public import HydraAdmission.LiveAdmission
public import HydraWorkerRecovery.ReservationIdentity

namespace Hydra.Controller.DurableQueue

/-- Bind a route reader to the exact named ledger and worker activation
observed when the directory was opened. -/
public structure PinnedRoutes where
  /-- The reservation history and worker activation expected by the queue. -/
  identity : Hydra.Agent.ReservationIdentity
  /-- Read the routes currently eligible for admission. -/
  read : IO (LiveAdmission.Routes UInt64 UInt64 String)

end Hydra.Controller.DurableQueue
