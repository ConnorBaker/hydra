module

public import Lean.Data.Json

namespace Hydra.Controller.NamedRealizationConsumer

open Lean (FromJson)

/-- Endpoint for one claimant of a protected worker ledger. -/
public structure Route where
  claimant : UInt64
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  deriving FromJson

/-- Shared endpoint shape. The selected transport validates the address syntax. -/
public def Route.valid (r : Route) : Bool :=
  !r.host.trimAscii.isEmpty && 0 < r.port && r.port < UInt16.size && 0 < r.timeoutMs.getD 5000

end Hydra.Controller.NamedRealizationConsumer
