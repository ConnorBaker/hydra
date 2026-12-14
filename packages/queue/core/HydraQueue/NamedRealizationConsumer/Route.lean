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

end Hydra.Controller.NamedRealizationConsumer
