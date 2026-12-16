module

public import HydraQueuePostgres.RegistrationAdmission
import all HydraQueuePostgres.RegistrationAdmission
import all HydraQueue.DurableQueue.RegistrationAdmission
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
open Lean (Json fromJson? toJson FromJson ToJson)

local notation "Scope" => PostgresRegistration.Cursor.Scope
local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

private inductive Original where
  | evaluation (scope request binding : String) (invocation number : UInt64)
  | realization (invocation number : UInt64) (name : List String)
      (selection : String) (ordinal : Nat) (evidence : String)
  deriving FromJson, ToJson

private structure Record where
  scope : String
  request : UInt64
  generation : UInt64
  operation : UInt64
  claimant : UInt64
  descriptor : String
  placement : String
  worker : String
  original : Original
  deriving FromJson, ToJson

/-- Store the original registration, placement and exact first grant in
the immutable scope. Arbitrary registration bytes use hexadecimal. -/
public def encode (s : Scope) (call : Call) (item : Expected) : String :=
  let original : Original := match item.entry with
    | .evaluation scope request binding attempt =>
      .evaluation (Sql.encodeBlob scope) (Sql.encodeBlob request) (Sql.encodeBlob binding)
        attempt.invocation attempt.number
    | .realization i => .realization i.origin.attempt.invocation i.origin.attempt.number
        i.origin.name i.origin.selection i.ordinal (Sql.encodeBlob i.evidence)
  let row : Record := ⟨Sql.encodeBlob s.key, call.key.request, call.key.generation,
    call.operation, call.request.claimant, call.request.descriptor, item.id, item.worker, original⟩
  (toJson row).compress

private def bytes (text : String) : Except String ByteArray := do
  let some b := Sql.decodeBlob text | throw "invalid registration evidence"
  return b

/-- Decode only a canonical row for this exact caller, proposal and scope. -/
public def decode (s : Scope) (call : Call) (text : String) : Except String Expected := do
  let row : Record ← fromJson? (← Json.parse text)
  let entry ← match row.original with
    | .evaluation scope request binding invocation number => do
      pure (PostgresEnrollment.Entry.evaluation (← bytes scope) (← bytes request)
        (← bytes binding) ⟨invocation, number⟩)
    | .realization invocation number name selection ordinal evidence => do
      pure (PostgresEnrollment.Entry.realization ⟨⟨⟨invocation, number⟩, name, selection⟩,
        ordinal, ← bytes evidence⟩)
  let item : Expected := ⟨entry, row.placement, row.worker⟩
  unless call.request.expected.isNone && encode s call item == text do
    throw "mismatched proposal enrollment"
  return item

private def name (s : Scope) := s!"decode('{Sql.encodeBlob (journalName s).toUTF8}', 'hex')"

private def locked (s : Scope) :=
  s!"DO $scope$ BEGIN
     PERFORM FROM hydra_grant_proposals.scopes WHERE name = {name s} FOR UPDATE;
     IF NOT FOUND THEN RAISE EXCEPTION 'missing caller scope'; END IF;
   END $scope$;"

private def caller (s : Scope) :=
  s!"(SELECT id FROM hydra_grant_proposals.scopes WHERE name = {name s})"

private def address (s : Scope) (call : Call) :=
  s!"(scope, request_id, generation, operation) =
     ({caller s}, {call.key.request}, {call.key.generation}, {call.operation})"

/-- Install on an empty caller after provisioning the roster and journal.
An existing preparation cannot be assigned a new interpretation. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  let sql := s!"{locked s}
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE scope = {caller s}) THEN
        RAISE EXCEPTION 'migrate existing caller proposals before enrollment';
      END IF;
    END $fresh$;
    CREATE TABLE {table}.proposal_enrollment (
      scope bigint NOT NULL REFERENCES hydra_grant_proposals.scopes(id),
      request_id numeric(20,0), generation numeric(20,0), operation numeric(20,0),
      evidence bytea NOT NULL,
      PRIMARY KEY(scope, request_id, generation, operation));
    CREATE FUNCTION {table}.retain_enrollment() RETURNS trigger LANGUAGE plpgsql AS $keep$
    BEGIN RAISE EXCEPTION 'immutable proposal enrollment'; END $keep$;
    CREATE TRIGGER retain_enrollment BEFORE UPDATE OR DELETE OR TRUNCATE
      ON {table}.proposal_enrollment FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_enrollment();
    SELECT 'installed'"
  let result ← tx (← IO.ofExcept (scopedCommand s false true sql)) false
  unless result == "installed" do throw (IO.userError "unconfirmed enrollment installation")

/-- Require retained enrollment on each transaction under the same lock
used for the cursor and for installing this mode. -/
public def ledger (tx : Tx) (s : Scope) : Tx := fun sql _ => do
  tx (← IO.ofExcept (scopedCommand s true false sql)) false

/-- Compare against the original evidence at one address. Use a separate
statement after taking the caller lock to see concurrent commits. -/
public def insert (s : Scope) (call : Call) (item : Expected) : Except String String := do
  let text := encode s call item
  unless (decode s call text).toOption = some item do throw "unrepresentable proposal enrollment"
  let evidence := s!"decode('{Sql.encodeBlob text.toUTF8}', 'hex')"
  return s!"{locked s}
    INSERT INTO {table}.proposal_enrollment (scope, request_id, generation, operation, evidence)
      SELECT {caller s}, {call.key.request}, {call.key.generation}, {call.operation}, {evidence}
      WHERE NOT EXISTS (SELECT FROM hydra_grant_proposals.calls WHERE {address s call})
      ON CONFLICT DO NOTHING;
    SELECT CASE WHEN evidence = {evidence} THEN 'retained' ELSE 'conflict' END
      FROM {table}.proposal_enrollment WHERE {address s call}"

/-- The enrollment principal supplies the original expectation independently
of the current reader. A lost reply permits exact replay, never replacement. -/
public def retain (tx : Tx) (s : Scope) (read : String → IO String)
    (call : Call) (item : Expected) : IO Unit := do
  let sql ← IO.ofExcept (insert s call item)
  unless ← (PostgresAdmission.port tx s read 1 (fun _ => some item)).check call do
    throw (IO.userError "unauthorized proposal enrollment")
  let reply ← ledger tx s sql false
  unless reply == "retained" do throw (IO.userError "conflicting or missing proposal enrollment")

/-- Read the retained entry before consulting any current source.
A missing caller is an error. A missing expectation gives no permission. -/
public def statement (s : Scope) (call : Call) : String :=
  s!"SELECT coalesce((SELECT encode(evidence,'hex') FROM {table}.proposal_enrollment
      WHERE {address s call}), 'absent')
    FROM hydra_grant_proposals.scopes WHERE name = {name s}"

private def parse (s : Scope) (call : Call) (reply : String) : Except String (Option Expected) := do
  if reply == "absent" then return none
  let some text := Sql.decodeBlob reply >>= String.fromUTF8? | throw "missing enrollment response"
  return some (← decode s call text)

/-- Recovery never inserts an expectation. -/
public def recover (tx : Tx) (s : Scope) (call : Call) : IO (Option Expected) := do
  IO.ofExcept (parse s call (← ledger tx s (statement s call) true))

/-- Both pre-preparation and post-reservation checks use immutable ledger
evidence, including when the proposal predates the current page. -/
public def port (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat) :
    RegistrationAdmission.Port where
  page := PostgresRegistration.Cursor.page tx s read limit
  check := fun call => do
    let item ← recover tx s call
    (PostgresAdmission.port tx s read limit (fun _ => item)).check call

/-- Reopen the ordinary scheduler with durable original expectations. -/
public def runOnce (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (id : String) (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit :=
  runPort tx (ledger tx s) s limit (port tx s read limit) id planner observe

/-- A confirmed enrollment checked the supplied item and obtained the
writer's exact acknowledgement for that item. -/
public theorem retained {tx : Tx} {s : Scope} {read} {call : Call} {item a b}
    (ok : retain tx s read call item a = .ok () b) :
    ∃ sql u, insert s call item = .ok sql ∧
      (PostgresAdmission.port tx s read 1 (fun _ => some item)).check call a = .ok true u ∧
      ledger tx s sql false u = .ok "retained" b := by
  unfold retain at ok
  obtain ⟨sql, _, formed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨valid, rfl⟩ := PostgresCursor.ofExcept_ok.mp formed
  obtain ⟨checked, u, seen, ok⟩ := EST.bind_ok.mp ok
  cases checked
  · contradiction
  simp only [↓reduceIte] at ok
  obtain ⟨reply, _, ran, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · rename_i eq
    have := eq_of_beq eq
    subst reply
    cases ok
    exact ⟨sql, u, valid, seen, ran⟩
  · contradiction

/-- Every issued insertion checks that the proposed row decodes to the
same expectation before reaching the writer. -/
public theorem representable {s : Scope} {call : Call} {item sql}
    (ok : insert s call item = .ok sql) :
    (decode s call (encode s call item)).toOption = some item := by
  unfold insert at ok
  dsimp only at ok
  split at ok
  · assumption
  · contradiction

/-- Under exact comparison of a retained encoding, a second insert at
this address can only replay the original expectation. -/
public theorem unique {s : Scope} {call : Call} {left right x y}
    (first : insert s call left = .ok x) (second : insert s call right = .ok y)
    (same : encode s call left = encode s call right) : left = right := by
  have h := representable first
  rw [same, representable second] at h
  exact Option.some.inj h.symm

/-- A successful check used a retained entry followed by a successful
point comparison of precisely that entry. -/
public theorem compared {tx : Tx} {s : Scope} {read limit} {call : Call} {a b}
    (ok : (port tx s read limit).check call a = .ok true b) :
    ∃ item u, recover tx s call a = .ok (some item) u ∧
      (PostgresAdmission.port tx s read limit (fun _ => some item)).check call u = .ok true b := by
  simp only [port] at ok
  obtain ⟨opt, u, saved, checked⟩ := EST.bind_ok.mp ok
  obtain _ | item := opt
  · cases checked
  exact ⟨item, u, saved, checked⟩

/-- The recheck after reservation recovers the original expectation.
The same lookup and authorization theorem for external expectations
then applies to the exact returned grant. -/
public theorem granted {tx : Tx} {s : Scope} {read limit store} {call : Call} {a b result}
    (ok : ((port tx s read limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u, recover tx s call a = .ok (some item) u ∧
      ((PostgresAdmission.port tx s read limit (fun _ => some item)).guarded store).grant
        call.key call.operation call.request u = .ok result b := by
  obtain ⟨v, check, sent⟩ := RegistrationAdmission.Port.granted (call := call) ok
  obtain ⟨item, u, saved, checked⟩ := compared check
  refine ⟨item, u, saved, ?_⟩
  unfold RegistrationAdmission.Port.guarded
  exact EST.bind_ok.mpr ⟨true, v, checked, sent⟩

/-- Recovery of an entry requires a successful read at this address
and the exact decoding of its returned bytes. -/
public theorem recovered {tx : Tx} {s : Scope} {call : Call} {a b item}
    (ok : recover tx s call a = .ok (some item) b) :
    ∃ reply text, ledger tx s (statement s call) true a = .ok reply b ∧
      (Sql.decodeBlob reply >>= String.fromUTF8?) = some text ∧ decode s call text = .ok item := by
  unfold recover at ok
  obtain ⟨reply, u, read, parsed⟩ := EST.bind_ok.mp ok
  obtain ⟨h, rfl⟩ := PostgresCursor.ofExcept_ok.mp parsed
  unfold parse at h
  split at h
  · cases h
  split at h
  · rename_i text bytes
    cases valid : decode s call text with
    | error err => rw [valid] at h; contradiction
    | ok entry =>
      rw [valid] at h
      cases h
      exact ⟨reply, text, read, bytes, valid⟩
  · contradiction

/-- Given a faithful read of the bytes protected at insertion, even a
retry on a later page must use the same original entry for its grant. -/
public theorem original {tx : Tx} {s : Scope} {read limit store} {call : Call}
    {a b result item capture source start finish}
    (savedItem : retain capture s source call item start = .ok () finish)
    (protectedRead : ∀ reply u, ledger tx s (statement s call) true a = .ok reply u →
      (Sql.decodeBlob reply >>= String.fromUTF8?) = some (encode s call item))
    (ok : ((port tx s read limit).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ u, ((PostgresAdmission.port tx s read limit (fun _ => some item)).guarded store).grant
      call.key call.operation call.request u = .ok result b := by
  obtain ⟨current, u, saved, effect⟩ := granted (call := call) ok
  obtain ⟨reply, text, read, bytes, parsed⟩ := recovered saved
  rw [protectedRead _ _ read] at bytes
  cases bytes
  obtain ⟨_, _, issued, _, _⟩ := retained savedItem
  have h := representable issued
  rw [parsed] at h
  cases h
  exact ⟨u, effect⟩

end Hydra.Controller.DurableQueue.PostgresAdmission.Enrollment
