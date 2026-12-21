module

public import HydraQueueSQLite.BuildIngress.Read
import HydraFoundation.Distinct
import all HydraQueueSQLite.BuildIngress.Read
import HydraQueueSQLite.DurableQueue.Pins
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraQueueSQLite.DurableQueue.Identity
import HydraQueue.DurableQueue.RequestRange
import HydraRegistrySQLite.RealizationRegistration
import HydraSqlSQLite.Client

/-! Use the scheduler's append-only registration allocator. Invocation zero
is reserved for direct enrollments, outside the positive evaluator interval.
The deployment protects both paths, keeps one writable history per identity,
and provisions the approved inputs independently of the submission service. -/

namespace Hydra.Controller.BuildIngress.SQLite

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Lean (Json FromJson ToJson fromJson? toJson)

private def submit (db : Backend) (approved : Array (Build × ByteArray)) (id : Identity)
    (build : Build) : IO Result := do
  if let some (saved, key, _) ← lookup db id then return replay saved build key
  let some (_, bytes) := approved.find? (·.1 == build) | return .rejected
  match ← SQLiteRealizationRegistration.ensure db.sqlite db.queue.registrations (sourceGuard db)
      ⟨⟨⟨0, 0⟩, name id, ""⟩, 0, bytes⟩ with
  | .registered key => return .registered key
  | .exhausted => return .exhausted
  | .conflict =>
    -- A concurrent writer could have frozen different placements for the same work.
    let some (saved, key, _) ← lookup db id | throw invalid
    return replay saved build key

/-- Require an initialized, named queue and explicitly supplied history and
worker scope. Pin an empty registration source once before accepting work. -/
public def openService (json : Json) : IO (Scope × Service) := do
  let queue : DurableQueue.Config ← IO.ofExcept (json.getObjValAs? _ "queue")
  let some limits := queue.resourceLimits | throw invalid
  let sqlite ← DurableQueue.resolveSQLite queue.sqlite "configure an absolute SQLite executable"
  let scope : Scope := ⟨← IO.ofExcept (json.getObjValAs? String "authority"),
    ← IO.ofExcept (json.getObjValAs? String "history"), ← IO.ofExcept (json.getObjValAs? String "scope")⟩
  let targets ← IO.ofExcept (json.getObjValAs? (Array Json) "targets" >>= (·.mapM (readTarget limits)))
  DurableQueue.ensure (validText scope.authority && targets.allDistinctBy (buildKey ∘ Prod.fst) &&
    (← IO.ofExcept json.getObj?).size == 5) "invalid build ingress configuration"
  let (pins, expected, observed) ← DurableQueue.Pins.readBound sqlite queue.registrations queue.ledger queue.pool limits
  unless pins.history == scope.history && pins.scope == scope.scope do throw invalid
  -- The scheduler owns provisioning. Check its existing range and journal
  -- in the pin transaction. A concurrent opener may have installed this pin.
  DurableQueue.SQLiteIdentity.pinWhen sqlite queue.registrations scope.scope
    (DurableQueue.Pins.provisioned observed expected
      (SQLiteRealizationRegistration.encodeRequest DurableQueue.firstRealization)
      (SQLiteRealizationRegistration.encodeRequest DurableQueue.lastRealization))
  let db : Backend := ⟨sqlite, ⟨queue.registrations, queue.ledger, queue.pool⟩, expected, limits, scope⟩
  return (scope, ⟨submit db targets, observe db⟩)

end Hydra.Controller.BuildIngress.SQLite
