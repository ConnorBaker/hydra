module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Eligibility
public import HydraCompletionPostgres.ResourceReserved.Turnover
import HydraEvaluation.IetsJournal.Reader
import HydraSqlApi.Identifier
import HydraRegistryPostgres.RealizationRegistration
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationPage.Cursor

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

open Lean (FromJson ToJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Config" => PostgresAdmission.Identity.Config

/-- Use only a provisioned turnover ledger without a legacy held
observer. The dedicated database role must exclude DDL by ordinary writers.
This guard provisions nothing and applies to each scoped retry transaction. -/
public def dedicated (writer : Tx) : Tx := fun sql readOnly =>
  writer s!"
    DO $retry_scope$ BEGIN
      IF to_regclass('hydra_resource_reserved.turnover_receipts') IS NULL
          OR to_regclass('hydra_resource_reserved.held_cursor') IS NOT NULL THEN
        RAISE EXCEPTION 'expected a dedicated evaluator retry history';
      END IF;
    END $retry_scope$;
    {sql}" readOnly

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

/-- Check the original registration's retained abstention rule, explicit
retry permission and empty materialization selection. Check for registered
children independently. A retry instruction needs its own authorization. -/
public def predecessor (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent) :
    IO PostgresAdmission.Expected :=
  if intent.assignment = 0 then do
    let some item ← PostgresAdmission.Identity.checkedEnrollment source writer c intent.old
      | throw (IO.userError "missing original evaluator enrollment")
    let .evaluation _ _ binding attempt := item.entry
      | throw (IO.userError "expected the original evaluator registration")
    let .some .abstain ← IO.ofExcept (FailureRule.read binding)
      | throw (IO.userError "original evaluator policy does not authorize abstention")
    IO.ofExcept (JoinedRetry.Eligibility.verify binding)
    let read := PostgresRealizationRegistration.inRange (PostgresAdmission.Identity.read source c)
      firstRealization lastRealization
    let rows ← PostgresRealizationRegistration.byAttemptUsing read attempt
    if rows.isEmpty then return item
    else throw (IO.userError "original evaluator already registered a realization")
  else throw (IO.userError "expected the original evaluator assignment")

private def transaction (source writer : Tx) (c : Config) : Tx :=
  let scope := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer scope) scope

private structure Citation where
  version : Nat
  enrollment : String
  reportCount : Nat
  joined : String
  deriving FromJson, ToJson

private def encode (c : Citation) : ByteArray := (Lean.toJson c).compress.toUTF8

/-- Historical evidence from a protected atomic transfer for this intent.
This evidence grants no current authority and allows no physical execution. -/
public structure Provenance (intent : JoinedRetry.Intent) where
  private mk ::
  /-- Original command failure and joined execution marker. -/
  failure : FailureAt intent.old intent.assignment
  /-- Exact producer occurrence recorded by the predecessor. -/
  join : IetsJournal.ExecutionJoin
  /-- The retained result contains this occurrence. -/
  joined : failure.failure.val.joined = some join
  /-- Exact conditional successor recorded by the same transaction. -/
  successor : GrantCall
  /-- This is the conditional call obtained from the exact retry intent. -/
  candidate : (intent.successor failure.failure.val.descriptor).map (intent.call ∘ Prod.snd) =
    .ok successor

private def origin (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent)
    (item : PostgresAdmission.Expected) : String :=
  PostgresAdmission.Enrollment.encode (PostgresAdmission.Identity.scope source writer c) intent.old item

/-- Encode the checked enrollment and its exact joined producer report for the
atomic turnover write. The supplied observation must already be authenticated. -/
private def encodeCitation (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent)
    (item : PostgresAdmission.Expected) (prior : Descriptor) (evidence : Seal) : Except String ByteArray := do
  unless evidence.call == intent.old && evidence.assignment == intent.assignment && evidence.descriptor == prior do
    throw "turnover evidence belongs to another evaluator grant"
  let .commandFailed .. := evidence.terminal.outcome | throw "turnover requires a command failure"
  let some join := evidence.joined | throw "turnover requires a joined command"
  let some joined := IetsJournal.encodeJoined prior.attempt prior.source join.unit
    (IetsJournal.encodeTerminal evidence.terminal.outcome) | throw "cannot retain the joined command"
  return encode ⟨1, origin source writer c intent item, evidence.terminal.reportCount, Hydra.Sql.encodeBlob joined⟩

private def decodeCitation (intent : JoinedRetry.Intent) (prior : Descriptor) (enrollment : String)
    (next : GrantCall) (candidate : (intent.successor prior).map (intent.call ∘ Prod.snd) = .ok next)
    (raw : ByteArray) : Except String { evidence : Provenance intent //
      evidence.successor = next ∧ evidence.failure.failure.val.descriptor = prior } := do
  let some text := String.fromUTF8? raw | throw "turnover receipt is not UTF-8"
  let citation : Citation ← Lean.fromJson? (← Lean.Json.parse text)
  unless citation.version == 1 && citation.enrollment == enrollment && encode citation == raw do
    throw "turnover receipt belongs to another enrollment or is not canonical"
  let some joined := Hydra.Sql.decodeBlob citation.joined | throw "invalid turnover join marker"
  unless Hydra.Sql.encodeBlob joined == citation.joined do throw "noncanonical turnover join marker"
  let terminal ← IetsJournal.decodeObservedTerminal prior.attempt prior.source joined
  let some join := terminal.joined | throw "missing turnover join marker"
  let .commandFailed code diagnostic := terminal.outcome | throw "missing turnover command failure"
  let outcome := IetsJournal.TerminalOutcome.commandFailed code diagnostic
  unless IetsJournal.encodeJoined prior.attempt prior.source join.unit (IetsJournal.encodeTerminal outcome) == some joined do
    throw "noncanonical turnover outcome"
  let evidence : Seal := ⟨intent.old, intent.assignment, prior, ⟨citation.reportCount, outcome⟩, some join⟩
  return ⟨⟨⟨⟨evidence, code, diagnostic, rfl⟩, rfl, rfl⟩, join, rfl, next, candidate⟩, rfl, rfl⟩

private def successor (intent : JoinedRetry.Intent) (prior : Descriptor) :
    Except String { next : GrantCall // (intent.successor prior).map (intent.call ∘ Prod.snd) = .ok next } :=
  match (intent.successor prior).map (intent.call ∘ Prod.snd) with
  | .error cause => .error cause
  | .ok call => .ok ⟨call, rfl⟩

private instance : DecidableEq Seal := fun a b => by
  cases a
  cases b
  rw [SealOf.mk.injEq]
  infer_instance

/-- Admit a citation for the proposed successor only if the cold reader
reconstructs the entire inspected seal under the same enrollment. This checks
representation, assuming independent authentication of the observation. -/
public def cite (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent)
    (item : PostgresAdmission.Expected) (evidence : Seal) (next : GrantCall) : Except String ByteArray := do
  let prior ← NamedCapacity.interpret intent.old.request.descriptor
  let raw ← encodeCitation source writer c intent item prior evidence
  let proposed ← successor intent prior
  let restored ← decodeCitation intent prior (origin source writer c intent item)
    proposed.val proposed.property raw
  unless restored.val.successor = next ∧ restored.val.failure.failure.val = evidence do
    throw "turnover citation does not preserve the proposed retry"
  return raw

/-- Recover the exact joined predecessor and successor after checking the
original enrollment and both grant receipts. The retained record belongs
to the trusted history of the protected ledger. -/
public def recover (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent) :
    IO (Option (Provenance intent)) := do
  let item ← predecessor source writer c intent
  let prior ← IO.ofExcept (NamedCapacity.interpret intent.old.request.descriptor)
  let next ← IO.ofExcept (successor intent prior)
  let some raw ← ResourceReservedPostgres.readTurnoverReceipt (transaction source writer c)
    c.pool c.limits c.pin.identity intent.old intent.assignment next.val | return none
  let evidence ← IO.ofExcept (decodeCitation intent prior (origin source writer c intent item) next.val next.property raw)
  return some evidence.val

private def transfer (source writer : Tx) (c : Config) (intent : JoinedRetry.Intent)
    (item : PostgresAdmission.Expected) (evidence : Seal) (next : GrantCall) : IO Bool := do
  unless (← predecessor source writer c intent) = item do return false
  let citation ← IO.ofExcept (cite source writer c intent item evidence next)
  let work ← IO.ofExcept (NamedCapacity.interpret next.request.descriptor)
  let tx := transaction source writer c
  let snapshot ← tx inventory true
  let rows := if snapshot.isEmpty then [] else snapshot.splitOn "\n"
  if ← rows.anyM (collides next work) then return false
  ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity intent.old intent.assignment next
    (unchanged snapshot) citation

/-- Apply one trusted retry instruction against the original abstaining
registration. The caller authenticates the instruction and whole-attempt
quiescence independently. A cold reply requires this exact same-transaction
record. It repeats no turnover or physical evidence check. -/
public def run {id : JournalAuthority.Id} (source writer : Tx) (c : Config) (route : Protected ε id)
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (intent : JoinedRetry.Intent)
    (authorize : JoinedRetry.Intent → Seal → Bool) : IO JoinedRetry.Result := do
  let item ← predecessor source writer c intent
  let store ← ResourceReservedPostgres.reopen (transaction source writer c) c.pool c.limits c.pin.identity
  match ← JoinedRetry.inspect decode store route quiescent intent authorize with
  | .refused => return .refused
  | .recorded n =>
    let some _ ← recover source writer c intent | return .refused
    return .recorded n
  | .proposed evidence next =>
    if ← transfer source writer c intent item evidence next then return .transferred intent.assignment.succ
    return .refused

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry
