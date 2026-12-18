module

public import HydraQueue.DurableQueue.RegistrationAdmission
public import HydraQueuePostgres.RegistrationPage.Cursor
public import HydraQueuePostgres.Enrollment
public import HydraAdmissionPostgres.GrantProposalJournal
import HydraRegistryPostgres.RealizationRegistration
import all HydraCompletionPostgres.ResourceReserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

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

/-- Each successful guarded transaction used the original roster
statement on a writable ledger connection. -/
public theorem executed {tx : Tx} {s : Scope} {sql ro a reply b}
    (ok : ledger tx s sql ro a = .ok reply b) :
    ∃ guarded, command s sql = .ok guarded ∧ tx guarded false a = .ok reply b := by
  unfold ledger at ok
  obtain ⟨guarded, _, valid, ran⟩ := EST.bind_ok.mp ok
  obtain ⟨formed, rfl⟩ := PostgresCursor.ofExcept_ok.mp valid
  exact ⟨guarded, formed, ran⟩

/-- Even after reservation, the actual underlying grant result requires
the independent entry, original alternative and both authorization reads
in order. The source remains independently protected through commit. -/
public theorem granted {tx : Tx} {s : Scope} {read limit expected store}
    {call : Call} {a b result}
    (ok : ((port tx s read limit expected).guarded store).grant
      call.key call.operation call.request a = .ok result b) :
    ∃ item u offers v view w x, expected call = some item ∧ item.served s ∧
      PostgresEnrollment.lookup (atKey read call) call.key s.allocation a = .ok (some item.entry) u ∧
      item.entry.offers s.limits u = .ok offers v ∧ call.request.expected = none ∧
      (∃ p ∈ offers, p.id = item.id ∧ p.worker = item.worker ∧ p.operation = call.operation ∧
        p.claimant = call.request.claimant ∧ p.descriptor = call.request.descriptor) ∧
      s.binding.observe v = .ok view w ∧ s.binding.permitted view ∧
      s.binding.authorize w = .ok s.binding.expected x ∧
      store.grant call.key call.operation call.request x = .ok result b := by
  obtain ⟨x, checked, granted⟩ := RegistrationAdmission.Port.granted (call := call) ok
  simp only [port] at checked
  cases found : expected call with
  | none => simp [found] at checked; cases checked
  | some item =>
    simp only [found] at checked
    split at checked
    · rename_i served
      obtain ⟨u, offers, v, view, w, lookup, alternatives, first, exactOffer, seen, permitted, auth⟩ :=
        PostgresEnrollment.checked checked
      exact ⟨item, u, offers, v, view, w, x, rfl, served, lookup, alternatives, first,
        exactOffer, seen, permitted, auth, granted⟩
    · cases checked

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

/-- Even a stopped pass may report failed attempts. Its setup nevertheless
reopened the original roster cursor, scoped journal and named store, and
used those handles for the shared pass. -/
public theorem opened {tx : Tx} {s : Scope} {read limit expected id planner observe a exit b}
    (ok : runOnce tx s read limit expected id planner observe a = .ok exit b) :
    ∃ u saved v journal w store x, s.binding.verify a = .ok () u ∧
      PostgresRegistration.Cursor.observe tx s u = .ok saved v ∧
      PostgresGrantProposalJournal.recoverWith (ledger tx s) (journalName s) v = .ok journal w ∧
      ResourceReservedPostgres.reopen (ledger tx s) s.pool s.limits s.pin.identity w = .ok store x ∧
      RegistrationAdmission.runOnce (port tx s read limit expected) journal store id planner observe x =
        .ok exit b := by
  unfold runOnce runPort at ok
  split at ok
  · obtain ⟨⟨⟩, u, valid, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨_, _, observed, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨saved, v, seen, h⟩ := EST.bind_ok.mp observed
    cases h
    obtain ⟨journal, w, recovered, ok⟩ := EST.bind_ok.mp ok
    obtain ⟨store, x, attached, ran⟩ := EST.bind_ok.mp ok
    exact ⟨u, saved, _, journal, w, store, x, valid, seen, recovered, attached, ran⟩
  · contradiction

end Hydra.Controller.DurableQueue.PostgresAdmission
