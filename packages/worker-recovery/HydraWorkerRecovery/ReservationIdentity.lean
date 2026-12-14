module

namespace Hydra.Agent

/-- The reservation origin and worker activation observed together.
A worker can move to another address while both remain unchanged. -/
public structure ReservationIdentity where
  /-- The family of reservation ledgers. -/
  domain : String
  /-- The durable ledger shared by the reservation and launch handles. -/
  history : String
  /-- The active worker routing token within that history. -/
  scope : String
  deriving DecidableEq

end Hydra.Agent
