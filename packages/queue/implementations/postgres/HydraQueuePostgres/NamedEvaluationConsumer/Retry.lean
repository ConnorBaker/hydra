module

public import HydraQueuePostgres.NamedEvaluationConsumer.Policy
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Apply
public import HydraQueue.NamedEvaluationConsumer.JoinedRetry.Eligibility
public import HydraCompletionPostgres.ResourceReserved.Turnover
import HydraEvaluation.IetsJournal.Reader
import HydraSql.Identifier
import HydraRegistryPostgres.RealizationRegistration
import HydraFoundation.EST
import all HydraQueuePostgres.RegistrationAdmission.Identity
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationPage.Cursor
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue
open Lean (FromJson ToJson)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Config" => PostgresAdmission.Identity.Config
local notation "Token" => ST.Internal.Void IO.RealWorld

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

/-- A confirmed predecessor obtains abstention and retry permission from
the exact enrollment compared with the protected source. -/
public theorem retained_policy {source writer : Tx} {c : Config}
    {intent item} {s t : Token}
    (ok : predecessor source writer c intent s = .ok item t) :
    ∃ scope request binding attempt u,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧ FailureRule.read binding = .ok (some .abstain) ∧
      JoinedRetry.Eligibility.verify binding = .ok () := by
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
          obtain ⟨⟨⟩, x, checked, body⟩ := EST.bind_ok.mp body
          obtain ⟨eligible, _⟩ := PostgresCursor.ofExcept_ok.mp checked
          obtain ⟨rows, y, _, body⟩ := EST.bind_ok.mp body
          split at body
          · cases body
            exact ⟨scope, request, binding, attempt, u, enrollment, entry, parsed, eligible⟩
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
    assignment = intent.assignment.succ ∧ ∃ item store evidence next u v w x y guard citation,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed evidence next) w ∧
      predecessor source writer c intent w = .ok item x ∧
      cite source writer c intent item evidence next = .ok citation ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity intent.old intent.assignment next guard citation y =
        .ok true t := by
  unfold run at ran
  obtain ⟨item, u, accepted, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨store, v, reopened, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨result, w, inspected, ran⟩ := EST.bind_ok.mp ran
  cases result with
  | refused => cases ran
  | recorded =>
    obtain ⟨record, _, _, returned⟩ := EST.bind_ok.mp ran
    cases record <;> cases returned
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
      obtain ⟨citation, _, encoded, compared⟩ := EST.bind_ok.mp compared
      obtain ⟨cited, _⟩ := PostgresCursor.ofExcept_ok.mp encoded
      obtain ⟨work, _, _, compared⟩ := EST.bind_ok.mp compared
      obtain ⟨snapshot, _, _, compared⟩ := EST.bind_ok.mp compared
      obtain ⟨conflict, y, _, compared⟩ := EST.bind_ok.mp compared
      cases conflict
      · exact ⟨rfl, item, store, evidence, next, u, v, w, x, y, unchanged snapshot, citation,
          accepted, reopened, inspected, currentEntry, cited, compared⟩
      · cases compared

/-- A cold reader accepting the same enrollment and obtaining the cited bytes
from the paired receipts returns the exact proposed successor and inspected
seal. Protected receipt continuity and attribution of the observation to
the real command remain external. -/
public theorem cited_recovers {originalSource originalWriter source writer : Tx}
    {c : Config} {intent item observed next raw} {s u t : Token}
    (cited : cite originalSource originalWriter c intent item observed next = .ok raw)
    (accepted : predecessor source writer c intent s = .ok item u)
    (read :
      let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next u = .ok (some raw) t) :
    ∃ evidence, recover source writer c intent s = .ok (some evidence) t ∧
      evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  have same : origin originalSource originalWriter c intent item = origin source writer c intent item := rfl
  unfold cite at cited
  simp only [bind, Except.bind] at cited
  split at cited
  · cases cited
  rename_i prior interpreted
  split at cited
  · cases cited
  split at cited
  · cases cited
  rename_i proposed selected
  split at cited
  · cases cited
  rename_i actual restored
  rw [same] at restored
  split at cited
  case isFalse => cases cited
  rename_i matchesProposal
  cases cited
  refine ⟨actual.val, ?_, matchesProposal⟩
  unfold recover
  refine EST.bind_ok.mpr ⟨item, u, accepted, ?_⟩
  refine EST.bind_ok.mpr ⟨prior, u, PostgresCursor.ofExcept_ok.mpr ⟨interpreted, rfl⟩, ?_⟩
  refine EST.bind_ok.mpr ⟨proposed, u, PostgresCursor.ofExcept_ok.mpr ⟨selected, rfl⟩, ?_⟩
  rw [← matchesProposal.1, actual.property.1] at read
  refine EST.bind_ok.mpr ⟨_, t, read, ?_⟩
  exact EST.bind_ok.mpr ⟨actual, t, PostgresCursor.ofExcept_ok.mpr ⟨restored, rfl⟩, rfl⟩

/-- A confirmed transfer uses the abstaining registration's exact proposal.
Replacement connections recovering the same enrollment and protected receipt
obtain this proposal's failure and successor without re-inspecting the journal. -/
public theorem transferred_recovers {id : JournalAuthority.Id} {source writer : Tx} {c : Config}
    {route : Protected ε id} {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.transferred assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item scope request binding attempt u store v w observed next guard raw y,
      PostgresAdmission.Identity.checkedEnrollment source writer c intent.old s = .ok (some item) u ∧
      item.entry = .evaluation scope request binding attempt ∧
      FailureRule.read binding = .ok (some .abstain) ∧ JoinedRetry.Eligibility.verify binding = .ok () ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.proposed observed next) w ∧
      cite source writer c intent item observed next = .ok raw ∧
      ResourceReservedPostgres.turnoverWhen tx c.pool c.limits c.pin.identity
        intent.old intent.assignment next guard raw y = .ok true t ∧
      ∀ source' writer' a b d,
        let roster' := PostgresAdmission.Identity.scope source' writer' c
        let tx' := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer' roster') roster'
        predecessor source' writer' c intent a = .ok item b →
        ResourceReservedPostgres.readTurnoverReceipt tx' c.pool c.limits c.pin.identity
          intent.old intent.assignment next b = .ok (some raw) d →
        ∃ evidence, recover source' writer' c intent a = .ok (some evidence) d ∧
          evidence.successor = next ∧ evidence.failure.failure.val = observed := by
  obtain ⟨_, item, store, observed, next, _, v, w, _, y, guard, raw,
    accepted, _, inspected, _, cited, won⟩ := transferred ran
  obtain ⟨scope, request, binding, attempt, u, checked, entry, policy, eligible⟩ := retained_policy accepted
  exact ⟨item, scope, request, binding, attempt, u, store, v, w, observed, next, guard, raw, y,
    checked, entry, policy, eligible, inspected, cited, won,
    fun _ _ _ _ _ current paired => cited_recovers cited current paired⟩

/-- Every successful recovery reads the paired receipts and presents the
protected citation as the same retry intent's typed evidence. -/
public theorem recovered {source writer : Tx} {c : Config} {intent evidence} {s t : Token}
    (ran : recover source writer c intent s = .ok (some evidence) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item raw u v w,
      predecessor source writer c intent s = .ok item u ∧
      NamedCapacity.interpret intent.old.request.descriptor = .ok evidence.failure.failure.val.descriptor ∧
      ResourceReservedPostgres.readTurnoverReceipt tx c.pool c.limits c.pin.identity
        intent.old intent.assignment evidence.successor v = .ok (some raw) w := by
  unfold recover at ran
  obtain ⟨item, u, enrollment, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨prior, _, decoded, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨interpreted, _⟩ := PostgresCursor.ofExcept_ok.mp decoded
  obtain ⟨next, v, _, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨capsule, w, read, ran⟩ := EST.bind_ok.mp ran
  cases capsule with
  | none => cases ran
  | some raw =>
    obtain ⟨actual, _, _, returned⟩ := EST.bind_ok.mp ran
    cases returned
    exact ⟨item, raw, u, v, w, enrollment, by simpa [actual.property.2] using interpreted,
      by simpa [actual.property.1, transaction] using read⟩

/-- A replay first observed an exact successful conditional grant and then
recovered its typed historical evidence from the same retained intent. -/
public theorem recorded {id : JournalAuthority.Id} {source writer : Tx} {c : Config} {route : Protected ε id}
    {decode quiescent intent authorize assignment} {s t : Token}
    (ran : run source writer c route decode quiescent intent authorize s = .ok (.recorded assignment) t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ item store evidence u v w,
      predecessor source writer c intent s = .ok item u ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      JoinedRetry.inspect decode store route quiescent intent authorize v = .ok (.recorded assignment) w ∧
      recover source writer c intent w = .ok (some evidence) t := by
  unfold run at ran
  obtain ⟨item, u, accepted, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨store, v, reopened, ran⟩ := EST.bind_ok.mp ran
  obtain ⟨result, w, inspected, ran⟩ := EST.bind_ok.mp ran
  cases result with
  | refused => cases ran
  | proposed =>
    obtain ⟨won, _, _, returned⟩ := EST.bind_ok.mp ran
    cases won <;> cases returned
  | recorded n =>
    obtain ⟨record, x, recovered, returned⟩ := EST.bind_ok.mp ran
    cases record with
    | none => cases returned
    | some evidence =>
      cases returned
      exact ⟨item, store, evidence, u, v, w, accepted, reopened, inspected, recovered⟩

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry
