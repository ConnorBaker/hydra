module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
import all HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraCompletionPostgres.ResourceReserved.Turnover
import HydraSql.Identifier
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Config" => PostgresAdmission.Identity.Config
local notation "Token" => ST.Internal.Void IO.RealWorld

-- Include historical successful grants and unobserved caller proposals.
-- Hex keeps the comparison exact even for descriptor bytes PostgreSQL
-- cannot project through its JSON operators.
private def inventory : String := "
  WITH reservations AS (
    SELECT request_id, generation, operation, descriptor
    FROM hydra_resource_reserved.recoverable_grants WHERE assignment IS NOT NULL
    UNION ALL
    SELECT request_id, generation, operation, descriptor
    FROM hydra_grant_proposals.calls WHERE receipt IS NULL
  )
  SELECT coalesce(string_agg(concat(request_id, ':', generation, ':', operation, ':', encode(descriptor, 'hex')),
    chr(10) ORDER BY request_id, generation, operation, descriptor), '') FROM reservations"

private def collides (next : GrantCall) (work : Descriptor) (row : String) : IO Bool := do
  let [request, generation, operation, bytes] := row.splitOn ":"
    | throw (IO.userError "invalid PostgreSQL retry inventory row")
  let key : Key := ⟨← Hydra.Sql.decodeUInt64 request, ← Hydra.Sql.decodeUInt64 generation⟩
  let operation ← Hydra.Sql.decodeUInt64 operation
  let some text := Hydra.Sql.decodeBlob bytes >>= String.fromUTF8?
    | throw (IO.userError "invalid PostgreSQL retry inventory descriptor")
  let prior := (NamedCapacity.interpret text).toOption
  return JoinedRetry.collision (· && ·) (· || ·) (key == next.key && operation == next.operation)
    (prior.any (·.authority == work.authority)) (prior.any (·.attempt == work.attempt))
    (prior.any (·.operation == work.operation))

-- The pool row serializes grant writers. Caller preparations only write
-- their journal. Row locks on old preparations would miss a fresh owner
-- in another scope, so freeze that table while rechecking the exact image.
private def unchanged (snapshot : String) : ResourceReservedPostgres.TurnoverGuard :=
  ⟨"LOCK TABLE hydra_grant_proposals.calls IN SHARE MODE;",
    s!"convert_to(({inventory}), 'UTF8') = decode('{Hydra.Sql.encodeBlob snapshot.toUTF8}', 'hex')"⟩

private def headless (binding : ByteArray) : Except String Bool := do
  let some text := String.fromUTF8? binding | throw "invalid original evaluation binding"
  let object ← (← Lean.Json.parse text).getObj?
  match object.get? "selections" with
  | none => return true
  | some (.arr entries) => return entries.isEmpty
  | some _ => throw "invalid original evaluation selections"

/-- Check the protected original registration and its retained permission to
abstain. An explicit retry instruction needs separate authorization. This
operation covers one headless predecessor with no selected children. -/
public def predecessor (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent) :
    IO PostgresAdmission.Expected :=
  if intent.assignment = 0 then do
    let some item ← PostgresAdmission.Identity.checkedEnrollment source writer c intent.old
      | throw (IO.userError "missing original evaluator enrollment")
    let .evaluation _ _ binding attempt := item.entry
      | throw (IO.userError "expected the original evaluator registration")
    let .some .abstain ← IO.ofExcept (FailureRule.read binding)
      | throw (IO.userError "original evaluator policy does not authorize abstention")
    let .true ← IO.ofExcept (headless binding)
      | throw (IO.userError "retry requires headless evaluator enrollment")
    let read := PostgresRealizationRegistration.inRange (PostgresAdmission.Identity.read source c)
      firstRealization lastRealization
    let rows ← PostgresRealizationRegistration.byAttemptUsing read attempt
    if rows.isEmpty then return item
    else throw (IO.userError "original evaluator already registered a realization")
  else throw (IO.userError "expected the original evaluator assignment")

private def transaction (source writer : Tx) (c : Config) : Tx :=
  let scope := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer scope) scope

private def transfer (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent)
    (item : PostgresAdmission.Expected) : JoinedRetry.Transfer := fun old assignment next => do
  unless (← predecessor source writer c intent) = item do return false
  let work ← IO.ofExcept (NamedCapacity.interpret next.request.descriptor)
  let tx := transaction source writer c
  let snapshot ← tx inventory true
  let rows := if snapshot.isEmpty then [] else snapshot.splitOn "\n"
  if ← rows.anyM (collides next work) then return false
  ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity old assignment next (unchanged snapshot)

/-- Apply one trusted retry instruction against the original abstaining
registration. The caller authenticates the instruction and whole-attempt
quiescence independently. A cold reply can recover the exact successor
receipt without repeating turnover or consulting physical evidence again.
This operation has no successor Start or enrollment capability. -/
public def run {id : JournalAuthority.Id} (source writer : Tx) (c : Config) (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (intent : JoinedRetry.Intent)
    (authorize : JoinedRetry.Intent → Seal → Bool) : IO JoinedRetry.Result := do
  let item ← predecessor source writer c intent
  let store ← ResourceReservedPostgres.reopen (transaction source writer c) c.pool c.limits c.pin.identity
  JoinedRetry.run decode store route quiescent intent authorize (transfer source writer c intent item)

/-- Every retry answer follows a checked observation of the original
abstaining registration, including a historical successor receipt answer. -/
public theorem accepted {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize result} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok result t) :
    ∃ item u, predecessor source writer c intent s = .ok item u := by
  unfold run at ran
  obtain ⟨item, u, accepted, _⟩ := EST.bind_ok.mp ran
  exact ⟨item, u, accepted⟩

/-- A missing or changed original policy ends even a historical retry at
the failed predecessor check. No inspection or turnover follows. -/
public theorem refused_at_predecessor {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize cause} {s t : Token}
    (denied : predecessor source writer c intent s = .error cause t) :
    run source writer c route decode quiescent intent authorize s = .error cause t := by
  unfold run
  exact EST.bind_error.mpr (.inl denied)

/-- A confirmed predecessor obtains the explicit original rule from the
same exact enrollment that was compared with the protected source. -/
public theorem retained_policy {source writer : Tx} {c : Config}
    {intent item} {s t : Token}
    (ok : predecessor source writer c intent s = .ok item t) :
    ∃ scope request binding attempt u,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧ FailureRule.read binding = .ok (some .abstain) := by
  unfold predecessor at ok
  split at ok
  case isFalse => cases ok
  obtain ⟨saved, u, enrollment, body⟩ := EST.bind_ok.mp ok
  cases saved with
  | none => cases body
  | some saved =>
    dsimp only at body
    cases entry : saved.entry with
    | realization => rw [entry] at body; cases body
    | evaluation scope request binding attempt =>
      rw [entry] at body
      obtain ⟨rule, w, decoded, body⟩ := EST.bind_ok.mp body
      obtain ⟨parsed, rfl⟩ := PostgresCursor.ofExcept_ok.mp decoded
      cases rule with
      | none => cases body
      | some rule =>
        cases rule with
        | oneShot => cases body
        | abstain =>
          dsimp only at body
          obtain ⟨allowed, x, _, body⟩ := EST.bind_ok.mp body
          cases allowed
          · cases body
          · obtain ⟨rows, y, _, body⟩ := EST.bind_ok.mp body
            split at body
            · cases body
              exact ⟨scope, request, binding, attempt, u, enrollment, entry, parsed⟩
            · cases body

/-- A successful retry used the fresh proposal, with the original policy
rechecked, and obtained a positive compare result from the guarded adapter.
SQL atomicity and fidelity of the provider's locked inventory are external
premises. The callback cannot stand in for a successor launch. -/
public theorem transferred {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    assignment = intent.assignment.succ ∧ ∃ item store evidence next u v w x y guard,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed evidence next) w ∧
      predecessor source writer c intent w = .ok item x ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity intent.old intent.assignment next guard y =
        .ok true t := by
  unfold run at ran
  obtain ⟨item, u, accepted, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨store, v, reopened, ran⟩ := EST.bind_ok.mp ran
  unfold JoinedRetry.run at ran
  obtain ⟨result, w, inspected, ran⟩ := EST.bind_ok.mp ran
  cases result with
  | refused | recorded => cases ran
  | proposed evidence next =>
    obtain ⟨won, z, compared, returned⟩ := EST.bind_ok.mp ran
    cases won
    · cases returned
    · cases returned
      unfold transfer at compared
      obtain ⟨current, x, currentEntry, compared⟩ := EST.bind_ok.mp compared
      split at compared
      case isFalse => cases compared
      rename_i same
      have equal : current = item := by simpa using same
      subst current
      obtain ⟨work, _, _, compared⟩ := EST.bind_ok.mp compared
      obtain ⟨snapshot, _, _, compared⟩ := EST.bind_ok.mp compared
      obtain ⟨conflict, y, _, compared⟩ := EST.bind_ok.mp compared
      cases conflict
      · exact ⟨rfl, item, store, evidence, next, u, v, w, x, y, unchanged snapshot,
          accepted, reopened, inspected, currentEntry, compared⟩
      · cases compared

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry
