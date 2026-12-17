module

public import HydraDelivery.NamedDelivery.Command
import all HydraDelivery.NamedDelivery.Command
public import HydraDelivery.NamedDelivery.Publication.Managed
public import HydraSqlPostgres.Transaction
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation
import all HydraDelivery.NamedDelivery.Acknowledgement
import HydraSql.Batch
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Opt-in journal for named delivery. Supply the original protected issue
and independently authenticated winning selection, destination and terminal
artifact. Keep the database on one fenced history with trusted writers.
Neither delivery nor a fresh receiver read holds a database transaction. -/

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Controller.NamedDelivery.Publication

/-- One writer history pinned independently of the current connection. -/
public structure Journal where
  /-- Transaction provider for the current endpoint. -/
  run : Sql.Postgres.Transaction
  /-- Original provisioning result. Keep this outside the sender. -/
  identity : String

namespace Journal

/-- Authorization from the caller, independent of the journal and sender. -/
public structure Scope where
  /-- Original occurrence, complete registration and successful grant. -/
  query : Query
  /-- Authorized receiver registry. -/
  directory : String
  /-- Full artifact from the protected terminal result. -/
  artifact : Store.PublicationEvidence.Artifact

open NamedEvaluationMaterialization.Postgres NamedRealizationConsumer.Postgres

/-- Derive the logical publication query from the actual original or
ticketed evaluator and the initial realization assignment. This read
needs neither the issuing worker nor a writer lock on the fleet. -/
public def scheduled (reader : ScheduledObservation.Reader) (project jobset token : String)
    (placement : EvaluationEnrollment.Placement) (target : Issue.Target) : IO Scope := do
  reader.verifyPolicy
  let scope := (toJson (project, jobset)).compress
  let e := reader.evaluator
  let registry ← Scheduled.registry ⟨fun sql _ => e.source sql, fun sql _ => e.ledger sql, e.config⟩
  let some run ← registry.lookup scope.toUTF8 token.toUTF8
    | throw (IO.userError "missing scheduled trigger")
  let some text := String.fromUTF8? run.binding | throw (IO.userError "invalid scheduled binding")
  let registration ← IO.ofExcept (Json.parse text)
  let .single enrolled ← IO.ofExcept (EvaluationEnrollment.Schedule.decode registration)
    | throw (IO.userError "expected one scheduled evaluator")
  unless toJson enrolled == toJson placement do throw (IO.userError "changed evaluation placement")
  let trigger : Scheduled.Trigger := ⟨scope, token.toUTF8, run⟩
  let some (_, some (item, call)) ← Successor.Observation.inspect reader trigger
    | throw (IO.userError "missing scheduled managed realization")
  let some receipt ← ManagedObservation.readResult (fun h b => Agent.NativeResult.read h b .named)
      reader.results item call 0 | throw (IO.userError "missing successful managed terminal receipt")
  let q ← IO.ofExcept (Publication.Managed.query reader.evaluator.config.origin.evaluation
    project jobset token target.receiver reader.route registration item receipt)
  return ⟨q, target.directory, receipt.result.artifact⟩

/-- Recovery uses the actual scheduled producer and the linked child's
initial assignment. Its scope contains exactly the resulting query and
the artifact decoded from that same terminal result. -/
public theorem scheduled_read {reader project jobset token placement target s selected t}
    (ok : scheduled reader project jobset token placement target s = .ok selected t) :
    ∃ a registry b run c text registration enrolled producer item call receipt u v,
      reader.verifyPolicy s = .ok () a ∧
      Scheduled.registry ⟨fun sql _ => reader.evaluator.source sql,
        fun sql _ => reader.evaluator.ledger sql, reader.evaluator.config⟩ a = .ok registry b ∧
      registry.lookup (toJson (project, jobset)).compress.toUTF8 token.toUTF8 b = .ok (some run) c ∧
      String.fromUTF8? run.binding = some text ∧ Json.parse text = .ok registration ∧
      EvaluationEnrollment.Schedule.decode registration = .ok (.single enrolled) ∧
      (toJson enrolled == toJson placement) = true ∧
      Successor.Observation.Associated reader
        ⟨(toJson (project, jobset)).compress, token.toUTF8, run⟩ producer item call u v ∧
      ManagedObservation.Recorded (fun h b => Agent.NativeResult.read h b .named)
        reader.results item call 0 v receipt t ∧
      Publication.Managed.query reader.evaluator.config.origin.evaluation project jobset token
        target.receiver reader.route registration item receipt = .ok selected.query ∧
      selected.directory = target.directory ∧ selected.artifact = receipt.result.artifact := by
  unfold scheduled at ok
  obtain ⟨⟨⟩, _, valid, ok⟩ := EST.bind_ok.mp ok
  dsimp only at ok
  obtain ⟨registry, _, opened, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨_ | run, _, looked, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  cases decoded : String.fromUTF8? run.binding <;> rw [decoded] at ok
  · contradiction
  dsimp only at ok
  obtain ⟨registration, _, parsed, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨placement1 | _, _, schedule, ok⟩ := EST.bind_ok.mp ok
  case alternatives => contradiction
  dsimp only at ok
  by_cases eq : (toJson placement1 == toJson placement) = true
  case neg => rw [ite_eq_right eq] at ok; contradiction
  rw [ite_eq_left eq] at ok
  obtain ⟨_ | ⟨g, _ | ⟨i, c⟩⟩, _, seen, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  · contradiction
  dsimp only at ok
  obtain ⟨_ | r, _, read, ok⟩ := EST.bind_ok.mp ok
  · contradiction
  dsimp only at ok
  obtain ⟨q, _, got, ok⟩ := EST.bind_ok.mp ok
  obtain ⟨query, rfl⟩ := DurableQueue.PostgresCursor.ofExcept_ok.mp got
  cases ok
  exact ⟨_, registry, _, run, _, _, registration, placement1, _, _, _, _, _, _, valid, opened, looked,
    decoded, (DurableQueue.PostgresCursor.ofExcept_ok.mp parsed).1,
    (DurableQueue.PostgresCursor.ofExcept_ok.mp schedule).1, eq, Successor.Observation.inspected seen,
    ManagedObservation.recorded read, query, rfl, rfl⟩

/-- Provision exactly once. Reads and retries never create a new history. -/
public def provision (run : Sql.Postgres.Transaction) : IO String := do
  let id ← run "
CREATE SCHEMA hydra_named_publication;
CREATE TABLE hydra_named_publication.history (
  singleton boolean PRIMARY KEY CHECK (singleton), id uuid NOT NULL);
CREATE TABLE hydra_named_publication.issues (
  slot bytea PRIMARY KEY, event bytea NOT NULL CHECK (octet_length(event) > 0));
CREATE TABLE hydra_named_publication.confirmations (
  slot bytea PRIMARY KEY REFERENCES hydra_named_publication.issues,
  report bytea NOT NULL CHECK (octet_length(report) > 0));
CREATE FUNCTION hydra_named_publication.immutable() RETURNS trigger
LANGUAGE plpgsql AS $$ BEGIN RAISE EXCEPTION 'immutable named publication'; END $$;
CREATE TRIGGER immutable BEFORE UPDATE OR DELETE OR TRUNCATE ON hydra_named_publication.history
  FOR EACH STATEMENT EXECUTE FUNCTION hydra_named_publication.immutable();
CREATE TRIGGER immutable BEFORE UPDATE OR DELETE OR TRUNCATE ON hydra_named_publication.issues
  FOR EACH STATEMENT EXECUTE FUNCTION hydra_named_publication.immutable();
CREATE TRIGGER immutable BEFORE UPDATE OR DELETE OR TRUNCATE ON hydra_named_publication.confirmations
  FOR EACH STATEMENT EXECUTE FUNCTION hydra_named_publication.immutable();
INSERT INTO hydra_named_publication.history VALUES (true, gen_random_uuid()) RETURNING id" false
  unless id.length == 36 do throw (IO.userError "invalid named publication identity")
  return id

private def bytes (s : String) := s!"decode('{Sql.encodeBlob s.toUTF8}', 'hex')"

private def history (j : Journal) :=
  s!"FROM hydra_named_publication.history h WHERE convert_to(h.id::text, 'UTF8') = {bytes j.identity}"

-- The hash only narrows the search. Check the complete issue after every conflict.
private def slot (q : Query) := s!"sha256({bytes (toJson (q.selection, q.receiver)).compress})"

private def encode [ToJson α] (a : α) := Sql.encodeBlob (toJson a).compress.toUTF8

private def decode [FromJson α] [ToJson α] (s : String) : IO α := do
  let some txt := (Sql.decodeBlob s).bind String.fromUTF8?
    | throw (IO.userError "invalid named publication bytes")
  let a : α ← IO.ofExcept (Json.parse txt >>= fromJson?)
  unless encode a == s do throw (IO.userError "noncanonical named publication")
  return a

/-- The occurrence and protected result needed by both writer and reader.
JSON, citation and registration comparisons use the publication codec. -/
public def agrees (scope : Scope) (event : Issuance.Stored) (winner : Issue.Winner) : Bool :=
  let q := scope.query
  q.attempt == 0 && q.selection == event.request.selection &&
    q.receiver == event.request.receiver && scope.directory == event.request.directory &&
    q.citation == event.citation && q.evidence == event.evidence &&
    q.registration == event.registration? && event.winner? == some winner &&
    q.winner == handle winner &&
    q.workerPath == some winner.path && Publication.Managed.permits scope.artifact event.order

/-- Check a protected issue before either sending or attributing a confirmation. -/
public def validate (scope : Scope) (event : Issuance.Stored) :
    IO { winner // agrees scope event winner } := do
  let winner ← Command.validateEvent event.order event
  if ok : agrees scope event winner then return ⟨winner, ok⟩
  else throw (IO.userError "wrong named publication issue")

/-- Pin the complete original issue before delivery. Repeating this operation
requires identical evidence, including the worker observation. -/
public def reserve (j : Journal) (scope : Scope) (event : Issuance.Stored) : IO Unit := do
  discard <| validate scope event
  let key := slot scope.query
  let data := encode event
  let saved ← j.run s!"
INSERT INTO hydra_named_publication.issues
  SELECT {key}, decode('{data}', 'hex') {history j} ON CONFLICT DO NOTHING;
SELECT encode(event, 'hex') FROM hydra_named_publication.issues
  WHERE slot = {key} AND EXISTS (SELECT 1 {history j})" false
  unless saved == data do throw (IO.userError "named publication reservation changed")

/-- Read the protected issuer pair under the issuer lock, then reserve
the exact issue. Never import a local sender confirmation. -/
public def reserveFile (j : Journal) (scope : Scope) (file : System.FilePath) : IO Unit := do
  unless file.isAbsolute do throw (IO.userError "expected absolute managed order path")
  let event ← Command.withLock file do
    let binding := System.FilePath.mk (file.toString ++ ".issuance")
    unless (← Command.regular binding) && (← Command.regular file) &&
        !(← Command.regular (file.toString ++ ".direct")) do
      throw (IO.userError "missing managed issuance pair")
    let issued : Issuance.Stored ← Command.readExact binding
    unless (← Command.readExact file) == issued.order do
      throw (IO.userError "managed export differs from issuance")
    pure issued
  j.reserve scope event

/-- The validated reservation and its optional first confirmation. -/
public structure State (scope : Scope) where
  /-- Exact original issue, including the exported order. -/
  event : Issuance.Stored
  /-- Validated original dispatch and observation. -/
  winner : Issue.Winner
  /-- Revalidated at this read, including the full terminal root. -/
  checked : agrees scope event winner
  /-- Missing until a confirmed delivery commits. -/
  first : Option Json

/-- Read both immutable records at one database snapshot. -/
public def load (j : Journal) (scope : Scope) : IO (Option (State scope)) := do
  let row ← j.run s!"
SELECT COALESCE(encode(event, 'hex'), '') || ':' || COALESCE(encode(report, 'hex'), '')
FROM (SELECT 1 {history j}) pinned
LEFT JOIN hydra_named_publication.issues i ON i.slot = {slot scope.query}
LEFT JOIN hydra_named_publication.confirmations c ON c.slot = i.slot" true
  if row == ":" then return none
  let [data, ack] := row.splitOn ":" | throw (IO.userError "wrong named publication history")
  let event ← decode data
  let winner ← validate scope event
  let first ← if ack.isEmpty then pure none else do
    let report : Json ← decode ack
    discard <| IO.ofExcept (event.order.checkReport report)
    pure (some report)
  return some ⟨event, winner.val, winner.property, first⟩

/-- Even after loss of local sender state the loaded reservation must
match the complete occurrence, assignment, receiver and checked root. -/
public theorem State.bound {scope : Scope} (state : State scope) :
    scope.query.attempt = 0 ∧ scope.query.selection = state.event.request.selection ∧
    scope.query.receiver = state.event.request.receiver ∧
    scope.directory = state.event.request.directory ∧
    (scope.query.citation == state.event.citation) = true ∧
    (scope.query.evidence == state.event.evidence) = true ∧
    (scope.query.registration == state.event.registration?) = true ∧
    (state.event.winner? == some state.winner) = true ∧
    scope.query.winner = handle state.winner ∧ scope.query.workerPath = some state.winner.path ∧
    ∃ claim, state.event.order.check = .ok claim ∧ claim.root = scope.artifact := by
  have ok := state.checked
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, Publication.Managed.permits_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, w⟩, h⟩, i⟩, k⟩ := ok
  exact ⟨a, b, c, d, e, f, g, w, h, i, k⟩

private def commit (j : Journal) (scope : Scope) (event : Issuance.Stored) (report : Json) :
    IO Unit := do
  let ref ← IO.ofExcept (event.order.checkReport report)
  let guardIssue := s!"FROM hydra_named_publication.issues i
    WHERE i.slot = {slot scope.query} AND i.event = decode('{encode event}', 'hex')
    AND EXISTS (SELECT 1 {history j})"
  let saved ← j.run s!"
INSERT INTO hydra_named_publication.confirmations
  SELECT i.slot, decode('{encode report}', 'hex') {guardIssue} ON CONFLICT DO NOTHING;
SELECT encode(report, 'hex') FROM hydra_named_publication.confirmations
  WHERE slot IN (SELECT i.slot {guardIssue})" false
  let first ← IO.ofExcept (event.order.checkReport (← decode saved))
  unless first == ref do throw (IO.userError "named publication reference changed")

/-- Resume from shared state alone. A saved confirmation is historical. -/
public def retry (j : Journal) (scope : Scope) (call : Call) (stage : Publish) :
    IO Command.Resolution := do
  let some state ← j.load scope | throw (IO.userError "missing named publication issue")
  Command.retry state.event.order state.first call stage (j.commit scope state.event)

/-- Supply only the protected issue and first confirmation to the existing
reader. Positive answers require a separate pinned receiver observation. -/
public def lookup (j : Journal) (directory : String) (artifact : Store.PublicationEvidence.Artifact)
    (q : Query) : IO (Option Entry) := do
  let some state ← j.load ⟨q, directory, artifact⟩ | return none
  return state.first.map fun first =>
    ⟨state.event.toRecord, state.winner, first, state.event.registration?⟩

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The conditional insert and readback accepted this report. A concurrent
sender may have recorded the same reference under a different report tag. -/
public def Committed (j : Journal) (scope : Scope) (event : Issuance.Stored)
    (report : Json) (s t : Token) : Prop :=
  j.commit scope event report s = .ok () t

/-- Newly confirmed delivery used the pending journal order and committed
the report returned by this delivery. A historical skip cannot witness it. -/
public theorem retry_confirmed {j : Journal} {scope : Scope} {call : Call} {stage : Publish}
    {s t : Token} (ok : j.retry scope call stage s = .ok .confirmed t) :
    ∃ state u report v, j.load scope s = .ok (some state) u ∧ state.first = none ∧
      deliver state.event.order none call stage u = .ok report v ∧
      j.Committed scope state.event report v t := by
  unfold retry at ok
  obtain ⟨_ | state, u, read, rest⟩ := EST.bind_ok.mp ok
  · contradiction
  change Command.retry _ state.first _ _ _ u = .ok .confirmed t at rest
  cases h : state.first with
  | none =>
    rw [h] at rest
    obtain ⟨_, report, v, delivered, saved⟩ := Command.retry_pending rest
    exact ⟨state, u, report, v, read, h, delivered, saved⟩
  | some report =>
    rw [h] at rest
    cases check : state.event.order.checkReport report <;>
      simp only [Command.retry, check] at rest <;> cases rest

end Journal
end Hydra.Controller.NamedDelivery.Postgres
