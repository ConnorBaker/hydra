module

public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation

/-! Issuer-side observation of a successful placement and its retired
execution. The caller authenticates the selected intent and key. The
guarded journal takes locks on the protected writer. This operation
neither obtains a retention handle nor issues a publication. -/

namespace Hydra.Controller.NamedDelivery.Postgres.Managed

open Hydra.Agent Hydra.Completion NamedEvaluationMaterialization

open NamedRealizationConsumer.Postgres.ManagedObservation

open DurableQueue.PostgresAdmission

open RealizationHandoff (SelectedIntent)

local notation "Tx" => Sql.Postgres.Transaction

/-- The decoded result and the original journal identity. The actor may
have left the fleet before this read. -/
public structure RetiredPlacement (r : Rule) (limits : Array ResourceReservation.Limit)
    (item : SelectedIntent) (key : Key) where
  /-- Ordered decisions for the enrolled alternatives. -/
  group : Observation r limits item key
  /-- The named receipt checked against the exact successful dispatch. -/
  result : PlacementResult (fun h => NativeResult.Receipt h .named) group
  /-- The worker instance recorded on the original claim. -/
  actor : WorkerInstance
  /-- Original execution identity and its recorded quiescence evidence. -/
  quiet : Recovery.Quiescence

/-- Reuse the entire enrollment when reopening the worker journal.
Open the journal for the enrolled claimant at the winning index. -/
public def originalFleet {r : Rule} {item : SelectedIntent} {key : Key}
    (c : Identity.Config) (history scope : String) (o : Observation r c.limits item key) :
    WarmPool.Postgres.Config :=
  ⟨c.pin.identity, history, c.pool, c.limits, scope,
    Array.ofFn (fun i => (o.inputs i).call.request.claimant)⟩

/-- Use the same PostgreSQL authority for the read-only result and
the guarded retirement lookup. A success without the original retired
claim and actor fails before any local worker state could be used. -/
public def readRetiredPlacement (tx : Tx) (c : Identity.Config) (history scope : String)
    (r : Rule) (item : SelectedIntent) (key : Key) :
    IO (Option (RetiredPlacement r c.limits item key)) := do
  let ⟨group, some result⟩ ← readPlacementResult (fun h b => NativeResult.read h b .named)
      (fun sql => tx sql true) c history scope r item key | return none
  let call := result.grant.row.call
  let a := result.grant.row.assignment
  let pool ← WarmPool.Postgres.Managed.reopen tx (originalFleet c history scope group)
    call.request.claimant
  let (actor, quiet) ← retired pool (dispatch call a)
  return some ⟨group, result, actor, quiet⟩

/-- Variant of `readRetiredPlacement` accepting an explicit current fleet roster
so pre-expansion realizations remain publishable and recoverable after a fenced
shared group expansion. -/
public def readRetiredPlacementWithRoster (tx : Tx) (c : Identity.Config) (history scope : String)
    (r : Rule) (item : SelectedIntent) (key : Key) (fleetClaimants : Array UInt64) :
    IO (Option (RetiredPlacement r c.limits item key)) := do
  let ⟨group, some result⟩ ← readPlacementResultWithRoster (fun h b => NativeResult.read h b .named)
      (fun sql => tx sql true) c history scope r item key fleetClaimants | return none
  let call := result.grant.row.call
  let a := result.grant.row.assignment
  let fleet : WarmPool.Postgres.Config :=
    ⟨c.pin.identity, history, c.pool, c.limits, scope, fleetClaimants⟩
  let pool ← WarmPool.Postgres.Managed.reopen tx fleet call.request.claimant
  let (actor, quiet) ← retired pool (dispatch call a)
  return some ⟨group, result, actor, quiet⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
