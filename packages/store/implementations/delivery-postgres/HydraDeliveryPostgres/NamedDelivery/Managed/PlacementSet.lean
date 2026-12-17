module

public import HydraDeliveryPostgres.NamedDelivery.Managed
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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
  let call := (group.inputs result.index).call
  let pool ← WarmPool.Postgres.Managed.reopen tx (originalFleet c history scope group)
    call.request.claimant
  let (actor, quiet) ← retired pool (dispatch call 0)
  return some ⟨group, result, actor, quiet⟩

/-- The winning dispatch indexes both the checked receipt and the original
retired launch. The journal reads the actor for the same occurrence for
which it supplied quiescence. These observations assume one immutable
claim and terminal decision across the ordered transactions. -/
public theorem retiredPlacement_read {tx c history scope r item key o s t}
    (ok : readRetiredPlacement tx c history scope r item key s = .ok (some o) t) :
    let call := (o.group.inputs o.result.index).call
    let h := dispatch call 0
    let read := fun sql => tx sql true
    ∃ u v pool w x journal claim y,
      Observed read c history scope r item key o.group s u ∧
      o.result.grant.row.call = call ∧ call.key = key ∧ o.result.grant.row.assignment = 0 ∧
      Recorded (fun h b => NativeResult.read h b .named) (resultReader read c)
        item call 0 u o.result.evidence v ∧
      WarmPool.Postgres.Managed.reopen tx (originalFleet c history scope o.group)
        call.request.claimant v = .ok pool w ∧
      pool.journal.read h.key h.dispatch w = .ok .retiredClaimed x ∧
      pool.journal.managed = some journal ∧ journal.read h.key h.dispatch x = .ok (some claim) y ∧
      o.quiet.identity = claim.identity ∧ claim.quiescence = some o.quiet.evidence ∧
      pool.readInstance h.key h.dispatch claim.identity y = .ok (some o.actor) t := by
  unfold readRetiredPlacement at ok
  obtain ⟨⟨group, _ | result⟩, v, read, ok⟩ := EST.bind_ok.mp ok
  · cases ok
  obtain ⟨pool, w, reopened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨⟨actor, quiet⟩, _, retiredOk, ok⟩ := EST.bind_ok.mp ok
  cases ok
  obtain ⟨u, observed, same, address, first, _, receipt⟩ := placementResult_read read
  obtain ⟨x, journal, claim, y, state, managed, seen, identity, evidence, instanceId⟩ :=
    retired_read retiredOk
  exact ⟨u, v, pool, w, x, journal, claim, y, observed, same, same ▸ address, first,
    receipt, reopened, state, managed, seen, identity, evidence, instanceId⟩

end Hydra.Controller.NamedDelivery.Postgres.Managed
