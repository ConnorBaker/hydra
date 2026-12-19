module

public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

/-- Select one bound route for the original evaluator and compare the full
recovered successor with the observed row. The row conveys no authority. -/
public def select (routes : Array (Endpoint ε)) {pin : LedgerLineage}
    {intent : JoinedRetry.Intent} (history : Provenance intent)
    (row : HeldRound.Grant (role routes) pin) : Option (Endpoint ε) := do
  guard (row.call == history.successor && row.assignment == intent.assignment.succ)
  let authority := history.failure.failure.val.descriptor.authority
  let [endpoint] := (routes.filter (·.authority == authority)).toList | none
  let .bound _ := endpoint | none
  guard (endpoint.claimant == row.call.request.claimant)
  return endpoint

/-- The exact current dispatch that permits this held row to resume. -/
public def dispatch {r : HeldRound.Role} {pin : LedgerLineage}
    (row : HeldRound.Grant r pin) : GrantRecovery.Dispatch UInt64 UInt64 String :=
  ⟨row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩

private def transaction (source writer : Tx) (c : Config) : Tx :=
  let scope := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer scope) scope

/-- Visit a single explicit successor of the original headless registration.
Historical receipt recovery, route selection and the current charged
dispatch each gate the visit. A true result reports a completed visit.
Physical Start still uses the protected endpoint and its replay semantics. -/
public def visit (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (intent : JoinedRetry.Intent)
    (row : HeldRound.Grant (role routes) c.pin) : IO Bool := do
  let some history ← recover source writer c intent | return false
  let some endpoint := select routes history row | return false
  let store ← ResourceReservedPostgres.reopen (transaction source writer c) c.pool c.limits c.pin.identity
  unless (← store.authority.dispatch row.call.key) == some (dispatch row) do return false
  advanceWithPolicy decode store endpoint row.call row.assignment quiescent false
    (some fun _ => pure .abstain)
  return true

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor
