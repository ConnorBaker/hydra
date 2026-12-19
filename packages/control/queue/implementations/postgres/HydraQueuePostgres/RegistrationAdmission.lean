module

public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.Enrollment
public import HydraAdmissionPostgres.GrantProposalJournal
import HydraRegistryPostgres.RealizationRegistration
import HydraCompletionPostgres.ResourceReserved

namespace Hydra.Controller.DurableQueue.PostgresAdmission

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Retain this information independently of the grant proposal. An
identical call can be offered for a different registration. -/
public structure Expected where
  /-- Original run or selected intent. -/
  entry : PostgresEnrollment.Entry
  /-- Original placement identifier. -/
  id : String
  /-- Worker named by that placement. -/
  worker : String
  deriving DecidableEq

/-- The authorized roster must include the resumed jobset, even when
this pass reads a different source. -/
public def Expected.served (s : Scope) (expected : Expected) : Bool :=
  match expected.entry with
  | .evaluation scope .. => s.scopes.any (·.toUTF8 == scope)
  | .realization _ => true

/-- The source reader must check both original histories at the point
of the observation. Selection checks also require the exact key interval. -/
public def atKey (read : String → IO String) (call : Call) : String → IO String :=
  if isEvaluationRequest call.key.request then read
  else PostgresRealizationRegistration.inRange read firstRealization lastRealization

/-- One immutable expectation function applies to fresh offers and pending
calls, before preparation and immediately before the underlying grant. -/
public def port (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (expected : Call → Option Expected) : RegistrationAdmission.Port where
  page := PostgresRegistration.Cursor.page tx s read limit
  check := fun call => do
    let some item := expected call | return false
    unless item.served s do return false
    PostgresEnrollment.check (atKey read call) s.binding s.limits item.entry item.id item.worker call s.allocation

/-- Lock the exact roster and ledger authorization row for each journal
or store transaction. The pool writer still acquires its own grant lock.
Cursor movement uses a separate transaction and takes its own lock. -/
private def scopedCommand (s : Scope) (retained install : Bool) (sql : String) : Except String String := do
  let guard ← PostgresCursor.guardScope s.cursor
  let lock := if install then "UPDATE" else "SHARE"
  let required := if retained then "TRUE" else "FALSE"
  return s!"DO $roster$ BEGIN
    PERFORM FROM {table}.registration_cursor c, {table}.pool p
      WHERE {guard} FOR {lock} OF c;
    IF NOT FOUND THEN RAISE EXCEPTION 'missing or changed scheduler authorization'; END IF;
  END $roster$;
  DO $mode$ BEGIN
    IF EXISTS (SELECT FROM pg_attribute WHERE attrelid = '{table}.registration_cursor'::regclass
        AND attname = 'source_bound' AND NOT attisdropped) AND
        current_setting('hydra.registration_origin', true) IS DISTINCT FROM '{Sql.encodeBlob s.key}' THEN
      RAISE EXCEPTION 'protected registration source required';
    END IF;
    IF (to_regclass('{table}.proposal_enrollment') IS NOT NULL) <> {required} THEN
      RAISE EXCEPTION 'wrong scheduler enrollment mode';
    END IF;
  END $mode$;
  {sql}"

/-- A scheduler with externally supplied expectations can use only a
ledger that has not switched to retained enrollment. -/
public def command (s : Scope) (sql : String) : Except String String :=
  scopedCommand s false false sql

/-- Even observation transactions need write access for the row lock. -/
public def ledger (tx : Tx) (s : Scope) : Tx := fun sql _ => do
  tx (← IO.ofExcept (command s sql)) false

/-- One journal per exact roster and source authorization. This name
must fit the caller journal's 16384-byte descriptor bound. -/
public def journalName (s : Scope) : String :=
  "registration-admission-v1/" ++ (Lean.toJson s.identity).compress

/-- Install the caller scope explicitly, after provisioning the registration
cursor. Recovery never creates a new journal for a missing roster. -/
public def provision (tx : Tx) (s : Scope) : IO Unit := do
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  discard <| PostgresGrantProposalJournal.openWith (ledger tx s) (journalName s)

/-- Attach the authorized scheduler port to its protected caller,
cursor and ordinary pool. The caller must assemble this same scope. -/
private def runPort (tx guarded : Tx) (s : Scope) (limit : Nat) (service : RegistrationAdmission.Port)
    (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit := do
  unless 0 < limit && limit ≤ 256 && !id.trimAscii.isEmpty do
    throw (IO.userError "invalid registration page size or observation identifier")
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (journalName s)
  let store ← ResourceReservedPostgres.reopen guarded s.pool s.limits s.pin.identity
  RegistrationAdmission.runOnce service journal store id planner observe

/-- Run one pass against the previously provisioned ordinary pool, caller
and cursor. Supply independent original expectations covering pending
proposals as well as new work. Authentication of the registry reader and
stability of its separate history through application remain external. -/
public def runOnce (tx : Tx) (s : Scope) (read : String → IO String) (limit : Nat)
    (expected : Call → Option Expected) (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit) :
    IO AdmissionLoop.Exit :=
  runPort tx (ledger tx s) s limit (port tx s read limit expected) id planner observe

end Hydra.Controller.DurableQueue.PostgresAdmission
