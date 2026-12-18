module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.ScheduledReserve
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

local notation "Token" => ST.Internal.Void IO.RealWorld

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
    (call : GrantCall) (target : JournalAuthority.Id) : IO (Option (Nat × ByteArray)) := do
  unless call.key.generation == 0 && call.operation.toNat + 1 < UInt64.size do
    return none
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
  if answer == "ineligible" then return none
  let [sizeStr, tokHex] := answer.splitOn ":" | throw (IO.userError "invalid open prefix observation")
  let some frontier := sizeStr.toNat? | throw (IO.userError "invalid open prefix frontier")
  unless 0 < frontier && frontier ≤ 256 do
    throw (IO.userError "open prefix frontier out of range")
  let some tok := Sql.decodeBlob tokHex | throw (IO.userError "invalid deterministic successor token")
  unless tok.size == 32 do throw (IO.userError "expected 32-byte deterministic successor token")
  return some (frontier, tok)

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

/-- Every newly reserved automatic successor passes through `reserveScheduled`
and therefore establishes full `Successor.Qualified` provenance for the exact
original trigger, retained prefix frontier, and assignment-1 grant. -/
public theorem reserved_qualified {l : Transfer grouped} {scope placement original}
    {id : JournalAuthority.Id} {route : Protected ε id} {token receipt} {s t : Token}
    (ok : reserveInFlight l scope placement original route token s = .ok (.reserved receipt) t) :
    ∃ req u trigger prior a b,
      req.trigger = token ∧
      reserveScheduled l scope placement original route req u = .ok receipt t ∧
      Registered l scope placement req trigger u a ∧
      trigger.scope = scope ∧ trigger.token = token ∧
      Scheduled.proposalAt l trigger original route.claimant a = .ok (receipt.original.call, prior) b ∧
      receipt.successor.key = receipt.original.call.key ∧
      receipt.successor.operation = req.nextOperation ∧
      reserve l (req.intent trigger original) route b = .ok receipt t ∧
      Qualified l (req.intent trigger original) route receipt b t := by
  unfold reserveInFlight at ok
  obtain ⟨disc, u₁, _, ok⟩ := Hydra.EST.bind_ok.mp ok
  cases disc with
  | some _ => cases ok
  | none =>
    obtain ⟨trig, u₂, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    obtain ⟨⟨call, _⟩, u₃, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    dsimp only at ok
    obtain ⟨pref, u₄, _, ok⟩ := Hydra.EST.bind_ok.mp ok
    cases pref with
    | none => cases ok
    | some pair =>
      rcases pair with ⟨frontier, nextToken⟩
      dsimp only at ok
      obtain ⟨res, u₅, hres, ok⟩ := Hydra.EST.bind_ok.mp ok
      cases ok
      obtain ⟨trigger, prior, a, b, hreg, hscope, htok, hprop, _, _, _, hkey, hop, hrv, hqual⟩ :=
        scheduled_reserved hres
      exact ⟨_, u₄, trigger, prior, a, b, rfl, hres, hreg, hscope, htok, hprop, hkey, hop, hrv, hqual⟩

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor.AutoRoute
