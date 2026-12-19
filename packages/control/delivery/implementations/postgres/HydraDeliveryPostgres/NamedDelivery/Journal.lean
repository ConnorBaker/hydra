module

public import HydraDeliveryFiles.NamedDelivery.Command
public import HydraDeliveryPostgres.NamedDelivery.Journal.Read
import all HydraDeliveryPostgres.NamedDelivery.Journal.Read
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Observation

/-! Opt-in journal for named delivery. Supply the original protected issue
and independently authenticated winning selection, destination and terminal
artifact. Keep the database on one fenced history with trusted writers.
Neither delivery nor a fresh receiver read holds a database transaction. -/

namespace Hydra.Controller.NamedDelivery.Postgres

open Lean Sql Hydra.Controller.NamedDelivery.Publication

namespace Journal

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

end Journal

end Hydra.Controller.NamedDelivery.Postgres
