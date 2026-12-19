module

public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraCompletionPostgres.ResourceReserved.Decision
public import HydraCompletionPostgres.Evidence.Activation
public import HydraQueue.NamedRealizationConsumer
import all HydraQueuePostgres.RegistrationAdmission.Identity
import HydraCompletionPostgres.ResourceReserved

/-! Hold the original named charge while reserving one independent
managed slot for its exact selection. No local completion or release. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres

open Hydra.Completion.Postgres.Evidence (Activation ManagedPool)

local notation "Config" => PostgresAdmission.Identity.Config

local notation "Scope" => PostgresRegistration.Cursor.Scope

local notation "Tx" => Hydra.Sql.Postgres.Transaction

local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- One dedicated destination. Retain this binding independently of both
pools and use only its authenticated listener. -/
public structure Target where
  /-- Managed slot history, independent of the named ledger. -/
  history : String
  /-- Independent random token for the installed worker. -/
  token : String
  /-- Worker selected at named admission. -/
  worker : String
  /-- Original claimant before translation to the dedicated slot. -/
  claimant : UInt64

/-- The issuer binds its roster, ledger and source to one managed pool. -/
public def Target.activation (t : Target) (s : Scope) : Activation :=
  ⟨t.history, t.token, (Lean.toJson ("named-to-slot-v1", Sql.encodeBlob s.key,
    t.history, t.token, t.worker, t.claimant)).compress.toUTF8⟩

private def ledger (writer : Tx) (s : Scope) : Tx :=
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer s) s

private def value (t : Target) (s : Scope) :=
  s!"decode('{Sql.encodeBlob (t.activation s).binding}', 'hex')"

/-- Install once at the origin before admission. An interrupted setup
may leave the origin pinned without a destination. Resume only at the
same destination with the original configuration. -/
public def installOrigin (source writer : Tx) (c : Config) (t : Target) : IO Unit := do
  let s := PostgresAdmission.Identity.scope source writer c
  s.binding.verify
  unless ReservationScope.valid t.token && !t.worker.trimAscii.isEmpty &&
      t.history.length == 32 && (Sql.decodeBlob t.history).map Sql.encodeBlob == some t.history do
    throw (IO.userError "invalid worker destination")
  let reply ← ledger writer s s!"
    LOCK TABLE {table}.recoverable_requests, {table}.proposal_enrollment IN SHARE MODE;
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM {table}.recoverable_requests)
          OR EXISTS (SELECT FROM {table}.proposal_enrollment) THEN
        RAISE EXCEPTION 'expected unused named origin';
      END IF;
    END $fresh$;
    CREATE TABLE {table}.worker_destination (
      singleton boolean PRIMARY KEY CHECK (singleton), binding bytea NOT NULL);
    CREATE TRIGGER keep_destination BEFORE UPDATE OR DELETE OR TRUNCATE
      ON {table}.worker_destination FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_enrollment();
    INSERT INTO {table}.worker_destination VALUES (true, {value t s}) RETURNING 'installed'" false
  unless reply == "installed" do throw (IO.userError "unconfirmed named origin")

private def guarded (writer : Tx) (s : Scope) (t : Target) : Tx := fun sql ro =>
  ledger writer s s!"DO $destination$ BEGIN
    IF NOT EXISTS (SELECT FROM {table}.worker_destination
        WHERE singleton AND binding = {value t s}) THEN
      RAISE EXCEPTION 'wrong managed destination';
    END IF;
  END $destination$;
  {sql}" ro

/-- Activate only after the origin has committed this exact destination. -/
public def installWorker (source writer : Tx) (c : Config) (t : Target) (pool : ManagedPool) :
    IO Unit := do
  let s := PostgresAdmission.Identity.scope source writer c
  s.binding.verify
  unless (← guarded writer s t "SELECT 'ready'" true) == "ready" do
    throw (IO.userError "unconfirmed worker binding")
  (t.activation s).install pool

/-- Keep the request, generation, operation and canonical launch bytes.
The installed evidenced listener accepts only claimant zero and one
slot. The named comparison continues to own the complete charge vector. -/
public def project (t : Target) (call : Call) : Except String Call := do
  unless firstRealization ≤ call.key.request ∧ call.key.generation = 0 ∧
      call.request.expected = none ∧ call.request.claimant = t.claimant do
    throw "expected first realization for the configured claimant"
  let (inner, work) ← LaunchDescriptor.NamedCapacity.interpret call.request.descriptor
  unless work.storeDir = some "/nix/store" ∧ work.originStore = some "local" ∧
      work.targetStore = some "local" do throw "expected prepared local work"
  return ⟨call.key, call.operation, ⟨0, none, inner⟩⟩

/-- Compare the charged call only under the original worker binding. -/
public def decision (source writer : Tx) (c : Config) (t : Target) (call : Call) : IO Decision.View :=
  Decision.read (guarded writer (PostgresAdmission.Identity.scope source writer c) t) c.pin c.pool c.limits call

/-- Compare a retained placement with the protected registration even after settlement. -/
public def enrollment (source writer : Tx) (c : Config) (t : Target)
    (call : Call) (item : PostgresAdmission.Expected) : IO Unit := do
  let s := PostgresAdmission.Identity.scope source writer c
  unless item.worker = t.worker ∧ (← PostgresAdmission.Identity.recover source writer c call) = some item do
    throw (IO.userError "changed original named enrollment")
  let .realization _ := item.entry | throw (IO.userError "expected a realization")
  unless ← PostgresEnrollment.check (PostgresAdmission.atKey (PostgresAdmission.Identity.read source c) call)
      s.binding c.limits item.entry item.id t.worker call do
    throw (IO.userError "unconfirmed worker or selection")

/-- Require the original retained selection, its current registration,
and the exact charged winner from one ordinary decision snapshot. -/
public def check (source writer : Tx) (c : Config) (t : Target)
    (call : Call) (item : PostgresAdmission.Expected) : IO Unit := do
  enrollment source writer c t call item
  let view ← decision source writer c t call
  unless view.entry = .pending (some 0) ∧ view.receipt = some (.recorded (.granted 0)) ∧
      view.charged = some true do throw (IO.userError "missing named charge")

/-- The original enrollment paired with the destination comparison. -/
public def input (s : Scope) (call : Call) (item : PostgresAdmission.Expected) :=
  (PostgresAdmission.Enrollment.encode s call item).toUTF8

/-- Persist the exact translation before any destination reservation.
Retry only the same comparison. A receipt alone cannot show that the
destination dispatch is still current. -/
public def reserve (source writer : Tx) (c : Config) (t : Target) (pool : ManagedPool)
    (call : Call) (item : PostgresAdmission.Expected) : IO WorkerDispatch.Grant := do
  let dst ← IO.ofExcept (project t call)
  let s := PostgresAdmission.Identity.scope source writer c
  check source writer c t call item
  let bound ← (t.activation s).retain pool dst (input s call item)
  let store := bound.store
  bound.reserve
  check source writer c t call item
  let _ ← bound.grant
  let .granted grant ← WorkerDispatch.recover store dst
    | throw (IO.userError "unconfirmed slot")
  unless grant.handle.dispatch.assignment = 0 ∧
      (← bound.dispatch) = some grant.handle.dispatch do
    throw (IO.userError "no active first slot")
  return grant

/-- A worker can still report pending from cache after cancellation.
Recheck both the origin and the protected destination following the reply. -/
public def recheck (source writer : Tx) (c : Config) (t : Target) (pool : ManagedPool)
    (call : Call) (item : PostgresAdmission.Expected) (grant : WorkerDispatch.Grant) : IO Unit := do
  let dst ← IO.ofExcept (project t call)
  let s := PostgresAdmission.Identity.scope source writer c
  check source writer c t call item
  let bound ← (t.activation s).reopen pool dst (input s call item)
  unless grant.handle.key = dst.key ∧ (← bound.dispatch) = some grant.handle.dispatch do
    throw (IO.userError "changed managed dispatch")

/-- Submit only Bind and Observe under the independently pinned worker
scope. The caller retains the named charge and both grant histories. -/
public def bindWorker (source writer : Tx) (c : Config) (t : Target) (pool : ManagedPool)
    (transport : WorkerDispatch.ScopedTransport) (call : Call) (item : PostgresAdmission.Expected) :
    IO Control.Snapshot := do
  let grant ← reserve source writer c t pool call item
  check source writer c t call item
  let .ok (.binding .bound) ← (transport.send t.token grant.handle .bind).toIO
    | throw (IO.userError "unconfirmed worker binding")
  let .ok (.observation (some snapshot)) ← (transport.send t.token grant.handle .observe).toIO
    | throw (IO.userError "missing worker observation")
  unless snapshot.replyFitsPhase do throw (IO.userError "inconsistent worker reply")
  recheck source writer c t pool call item grant
  return snapshot

end Hydra.Controller.NamedRealizationConsumer.Postgres
