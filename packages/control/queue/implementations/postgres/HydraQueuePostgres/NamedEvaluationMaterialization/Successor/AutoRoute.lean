module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery

/-! Automatic, deterministic in-flight Iets successor routing.

When the original evaluator host+disk vanishes after committing one or more
prefix reports (`1 ≤ frontier ≤ 256`, unsealed, pending, and held), an
authorized reconciler derives a deterministic successor request from the
protected PostgreSQL state and delegates directly to `Successor.reserveScheduled`.
Concurrent or retried reconcilers compute the exact same `(nextAttempt,
nextOperation, nextToken)` so reservation is crash-safe and idempotent. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.AutoRoute

open Hydra.Evaluator Hydra.Completion RemoteEvaluationWork

open ManagedWarm (Transfer)

/-- Outcome of automatic in-flight successor routing for one registered trigger. -/
public inductive Outcome where
  /-- A successor transfer was already recorded for this trigger. -/
  | existing (discovery : Discovery)
  /-- The original evaluation is not an open in-flight prefix (`1 ≤ frontier ≤ 256`). -/
  | ineligible
  /-- Reserved a deterministic assignment-1 successor citing the retained prefix. -/
  | reserved (receipt : Receipt)

/-- Read the open in-flight prefix frontier and derive the deterministic
32-byte producer token via PostgreSQL's `sha256` in a single read-only query. -/
private def openPrefix (l : Transfer grouped) (scope : String) (token : ByteArray)
    (call : GrantCall) (target : JournalAuthority.Id) : IO (Option (Nat × ByteArray)) := OptionT.run do
  guard (call.key.generation == 0 && call.operation.toNat + 1 < UInt64.size)
  let seed := (Lean.toJson ("auto-successor-v1", l.evaluator.config.pin.identity, scope,
    Sql.encodeBlob token, call.key.request, call.key.generation, call.operation, target.val)).compress
  let seedHex := Sql.encodeBlob seed.toUTF8
  let ruleNameHex := Sql.encodeBlob (Lean.toJson l.rule.name).compress.toUTF8
  let answer ← l.tx s!"SELECT CASE
      WHEN r.state = 'pending' AND r.winning_operation = {call.operation}
        AND s.held AND c.frontier BETWEEN 1 AND 256
        AND c.total IS NULL AND c.outcome IS NULL AND c.pending IS NULL
        AND NOT EXISTS (
          SELECT 1 FROM hydra_resource_reserved.report_rows rr
          WHERE rr.request_id = k.request_id AND rr.generation = k.generation
            AND rr.operation = k.operation AND rr.name = decode('{ruleNameHex}', 'hex'))
      THEN concat(c.frontier, ':', encode(sha256(decode('{seedHex}', 'hex') || c.frontier::text::bytea), 'hex'))
      ELSE 'ineligible' END
    FROM (VALUES ({call.key.request}::numeric, {call.key.generation}::numeric, {call.operation}::numeric))
      AS k(request_id, generation, operation)
    LEFT JOIN hydra_resource_reserved.recoverable_requests r USING (request_id, generation)
    LEFT JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
    LEFT JOIN hydra_resource_reserved.report_cursor c USING (request_id, generation, operation)" true
  guard (answer != "ineligible")
  let [sizeStr, tokHex] := answer.splitOn ":"
    | OptionT.lift <| throw (IO.userError "invalid open prefix observation")
  let some frontier := sizeStr.toNat?
    | OptionT.lift <| throw (IO.userError "invalid open prefix frontier")
  unless 0 < frontier && frontier ≤ 256 do
    OptionT.lift <| throw (IO.userError "open prefix frontier out of range")
  let some tok := Sql.decodeBlob tokHex
    | OptionT.lift <| throw (IO.userError "invalid deterministic successor token")
  unless tok.size == 32 do
    OptionT.lift <| throw (IO.userError "expected 32-byte deterministic successor token")
  return (frontier, tok)

/-- Automatically reserve a deterministic assignment-1 successor for an
in-flight evaluation whose original authority has vanished after committing
at least one prefix report. Delegates directly to `Successor.reserveScheduled`. -/
public def reserveInFlight (l : Transfer grouped) (scope : String)
    (placement : EvaluationEnrollment.Placement) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray) : IO Outcome := do
  if let some d ← discover l scope placement original id token then
    return .existing d
  let trigger ← checkedTrigger l scope token placement
  let (call, _) ← Scheduled.proposalAt l trigger original route.claimant
  let some (frontier, nextToken) ← openPrefix l scope token call id | return .ineligible
  let req : Request :=
    ⟨token, call.key.request, call.key.generation, call.operation,
      frontier, 1, call.operation + 1, nextToken⟩
  let receipt ← reserveScheduled l scope placement original route req
  return .reserved receipt

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.AutoRoute
