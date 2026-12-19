module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueuePostgres.HeldRound.Cursor
import all HydraQueuePostgres.RegistrationAdmission.Identity
import HydraFoundation.Distinct
import HydraQueue.NamedEvaluationConsumer

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres

open Hydra.Evaluator Hydra.Completion Hydra.Controller.DurableQueue RemoteEvaluationWork

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Tx" => Hydra.Sql.Postgres.Transaction

/-- One fixed roster of protected evaluator endpoints. -/
public def role (routes : Array (Endpoint ε)) : HeldRound.Role :=
  .evaluation lastEvaluation (routes.map fun endpoint => (endpoint.authority, toString endpoint.claimant))

/-- Require one protected endpoint per authority before opening the held cursor. -/
public def validate (routes : Array (Endpoint ε)) : IO Unit := do
  unless !routes.isEmpty && routes.allDistinctBy Endpoint.authority do
    throw (IO.userError "configure distinct protected evaluator authorities")
  for endpoint in routes do
    let .bound _ := endpoint | throw (IO.userError "a protected evaluator endpoint is required")

private def guarded (source writer : Tx) (c : Config) : Tx :=
  let s := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer s) s

/-- Install the evaluation observer once on this ordinary named ledger.
The installation may include other roles that also need held cursors. -/
public def provision (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (others : Array HeldRound.Role := #[]) : IO Unit := do
  validate routes
  (PostgresAdmission.Identity.scope source writer c).binding.verify
  HeldRound.Postgres.Cursor.provision (guarded source writer c) c.pin c.pool c.limits
    (others.push (role routes))

/-- Even an enrolled explicit placement can name a different attempt.
First grants must address the registered invocation and generation. -/
public def select (routes : Array (Endpoint ε)) (call : GrantCall) (assignment : Nat) :
    Except String (Endpoint ε) := do
  let work ← PostgresEnrollment.evaluationWork call
  unless assignment = 0 do throw "expected the original evaluation assignment"
  let some endpoint := routes.find? (·.authority == work.authority)
    | throw "missing evaluator route"
  let .bound _ := endpoint | throw "unprotected evaluator"
  unless endpoint.claimant = call.request.claimant do throw "wrong evaluator claimant"
  return endpoint

/-- Recheck the retained enrollment and its source before any journal
effect. The common consumer confirms the receipt and current dispatch
before Start and requires positive quiescence before ordinary release. -/
public def visitWithPolicy (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (store : ResourceReservation.Store)
    (row : HeldRound.Grant (role routes) c.pin) (mode : PolicyMode) : IO Unit := do
  let endpoint ← IO.ofExcept (select routes row.call row.assignment)
  let policy ← policyAt source writer c row.call row.assignment mode
  advanceWithPolicy decode store endpoint row.call row.assignment quiescent false policy

/-- Advance a legacy enrollment with the original one-shot interpretation. -/
public def visit (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (store : ResourceReservation.Store)
    (row : HeldRound.Grant (role routes) c.pin) : IO Unit :=
  visitWithPolicy source writer c routes decode quiescent store row .legacy

/-- Reopen the same store and held cursor for one bounded evaluation
round. Failed visits report an error even if the marker has advanced. -/
public def runOnceWithPolicy (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (batch : Nat) (mode : PolicyMode) : IO Unit := do
  validate routes
  let verify := (PostgresAdmission.Identity.scope source writer c).binding.verify
  verify
  let tx := guarded source writer c
  let held ← HeldRound.Postgres.Cursor.openSource tx ⟨role routes, c.pin, c.pool, c.limits, .ordinary⟩ batch
  let store ← ResourceReservedPostgres.openWith tx c.pool c.limits
  HeldRound.run held (fun row => visitWithPolicy source writer c routes decode quiescent store row mode) verify true

/-- Run the legacy round for registrations carrying no explicit policy. -/
public def runOnce (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (batch : Nat) : IO Unit :=
  runOnceWithPolicy source writer c routes decode quiescent batch .legacy

end Hydra.Controller.NamedEvaluationConsumer.Postgres
