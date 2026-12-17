module

public import HydraQueuePostgres.NamedEvaluationMaterialization.ScheduledObservation
public import HydraSqlPostgres.Service
import HydraCompletionPostgres.ResourceReserved.HeldPage

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledConfig

open Lean Hydra.Completion DurableQueue
open Hydra.Sql.Postgres (ServiceTarget)

public structure History where
  registry : ServiceTarget
  ledger : ServiceTarget
  evaluationOrigin : String
  realizationOrigin : String
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  admissionPolicy : Option RegistrationAdmission.ManagedPolicy := none
  deriving FromJson

public structure Config where
  evaluator : History
  destination : History
  wireHistory : String
  scope : String
  evaluationPlacement : EvaluationEnrollment.Placement
  rule : NamedEvaluationMaterialization.Rule
  deriving FromJson

public def History.open (h : History) (psql : System.FilePath) (scopes : Array String)
    (mode : ResourceReservedPostgres.Mode) : IO ScheduledObservation.History := do
  let source := (h.registry.connection psql).transaction
  let ledger := (h.ledger.connection psql).transaction
  let limits := h.resourceLimits.qsort (fun a b => a.name < b.name)
  -- An empty request interval in this dedicated namespace still checks
  -- the native UUID and the mode-specific pool header.
  let window : ResourceReservedPostgres.HeldPage.Window := ⟨h.ledgerHistory, h.pool, limits, 0, 0, mode⟩
  let verify := do
    let page ← ResourceReservedPostgres.HeldPage.query ledger window none 1
    discard <| IO.ofExcept (ResourceReservedPostgres.HeldPage.checked window none 1
      page.history page.binding page.rows)
  let config : PostgresAdmission.Identity.Config :=
    ⟨⟨"hydra_resource_reserved", h.ledgerHistory, verify⟩,
      ⟨h.evaluationOrigin, h.realizationOrigin⟩, h.pool, h.resourceLimits, scopes, h.admissionPolicy⟩
  config.pin.verify
  return ⟨(source · true), (ledger · true), config⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.ScheduledConfig
