module

public import HydraQueuePostgres.RegistrationAdmission
public import HydraQueuePostgres.HeldRound
public import HydraCompletionPostgres.ResourceReserved
public import HydraCompletionPostgres.Evidence
public import HydraQueue.NamedRealizationConsumer
import all HydraQueuePostgres.RegistrationAdmission
import HydraWorker.WorkerDispatch

/-! Hold the original named charge while reserving one independent
managed slot for its exact selection. No local completion or release. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres

open Hydra.Completion Hydra.Agent DurableQueue ResourceReservedPostgres
open Hydra.Completion.Postgres.Evidence (Activation ManagedPool Input)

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
private def value (t : Target) (s : Scope) := Hydra.Sql.Postgres.sqlBytes (t.activation s).binding

/-- Install once at the origin before admission. An interrupted setup
may leave the origin pinned without a destination. Resume only at the
same destination with the original configuration. -/
public def installOrigin (source writer : Tx) (c : Config) (t : Target) : IO Unit := do
  let s := PostgresAdmission.Identity.scope source writer c
  s.binding.verify
  unless ReservationScope.valid t.token && !t.worker.trimAscii.isEmpty &&
      t.history.length == 32 && (Sql.decodeBlob t.history).map Sql.encodeBlob == some t.history do
    throw (IO.userError "invalid worker destination")
  Hydra.Sql.checkReply (ledger writer s) s!"
    LOCK TABLE {table}.recoverable_requests, {table}.proposal_enrollment IN SHARE MODE;
    DO $fresh$ BEGIN
      IF EXISTS (SELECT FROM {table}.recoverable_requests) OR EXISTS (SELECT FROM {table}.proposal_enrollment) THEN RAISE EXCEPTION 'expected unused named origin'; END IF;
    END $fresh$;
    CREATE TABLE {table}.worker_destination (singleton boolean PRIMARY KEY CHECK (singleton), binding bytea NOT NULL);
    CREATE TRIGGER keep_destination BEFORE UPDATE OR DELETE OR TRUNCATE ON {table}.worker_destination FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_enrollment();
    INSERT INTO {table}.worker_destination VALUES (true, {value t s}) RETURNING 'installed'"
    "installed" "unconfirmed named origin"

private def guarded (writer : Tx) (s : Scope) (t : Target) : Tx := fun sql ro =>
  ledger writer s s!"DO $destination$ BEGIN
    IF NOT EXISTS (SELECT FROM {table}.worker_destination WHERE singleton AND binding = {value t s}) THEN RAISE EXCEPTION 'wrong managed destination'; END IF;
  END $destination$; {sql}" ro

/-- Activate only after the origin has committed this exact destination. -/
public def installWorker (source writer : Tx) (c : Config) (t : Target) (pool : ManagedPool) : IO Unit := do
  let s := PostgresAdmission.Identity.scope source writer c
  s.binding.verify
  unless (← guarded writer s t "SELECT 'ready'" true) == "ready" do throw (IO.userError "unconfirmed worker binding")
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
  let .granted grant ← WorkerDispatch.recover store dst | throw (IO.userError "unconfirmed slot")
  unless grant.handle.dispatch.assignment = 0 ∧ (← bound.dispatch) = some grant.handle.dispatch do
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

namespace Execution

/-- One fixed registration, ordinary issuer and independently activated slot. -/
public structure Job where
  /-- Protected registration reader. -/
  source : Tx
  /-- Named ledger transaction port. -/
  writer : Tx
  /-- Original queue policy and pins. -/
  config : Config
  /-- Designated worker activation. -/
  target : Target
  /-- Destination slot and launch authority. -/
  pool : ManagedPool
  /-- Original named proposal. -/
  call : Call
  /-- Retained registration and placement. -/
  item : PostgresAdmission.Expected

/-- The executor's provisioned environment checks the derivation before
Start and decodes historical success for the exact destination dispatch. -/
public structure Policy where
  /-- Inspect this exact launch before requesting execution. -/
  prepare : Control.DispatchHandle → IO Unit
  /-- Decode historical bytes for the supplied handle. -/
  accepts : Control.DispatchHandle → ByteArray → Bool

private def Job.scope (j : Job) := PostgresAdmission.Identity.scope j.source j.writer j.config
/-- Open only the destination call pinned to the source enrollment. -/
public def Job.openInput (j : Job) (dst : Call) :=
  (j.target.activation j.scope).reopen j.pool dst (input j.scope j.call j.item)

/-- One exact first slot, including after resolution and release. -/
public def recover (j : Job) (dst : Call) (i : Input dst) : IO WorkerDispatch.Grant := do
  unless (project j.target j.call).toOption = some dst do throw (IO.userError "wrong slot input")
  let .granted grant ← WorkerDispatch.recover i.store dst | throw (IO.userError "missing managed receipt")
  unless grant.handle.dispatch.assignment = 0 do throw (IO.userError "replacement assignment")
  return grant

/-- Confirm the original source at a pending or successful cut. Even
historical recovery requires the original selection and managed route. -/
public def original (j : Job) : IO Decision.View := do
  enrollment j.source j.writer j.config j.target j.call j.item
  let v ← decision j.source j.writer j.config j.target j.call
  unless v.receipt = some (.recorded (.granted 0)) ∧
      ((v.entry = .pending (some 0) ∧ v.charged = some true) ∨
        (v.entry = .terminal 0 .succeeded ∧ v.charged.isSome)) do
    throw (IO.userError "unexpected original grant or decision")
  return v

/-- A durable terminal success still needs positive drain evidence for
the same managed occurrence, and confirmation of actual slot release. -/
public def drained (j : Job) (h : Control.DispatchHandle) : IO Recovery.Quiescence := do
  let journal := j.pool.journal
  let .retiredClaimed ← journal.read h.key h.dispatch | throw (IO.userError "missing managed retirement")
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let some claim ← managed.read h.key h.dispatch | throw (IO.userError "missing managed occurrence")
  let some quiet := claim.quiescence | throw (IO.userError "unconfirmed execution drain")
  return ⟨claim.identity, quiet⟩

private def completed (policy : Policy) {dst : Call} (i : Input dst) (h : Control.DispatchHandle) : IO ByteArray := do
  let .terminal 0 .succeeded ← i.authority | throw (IO.userError "missing managed success")
  let .terminal (.succeeded bytes) ← i.read | throw (IO.userError "missing managed receipt bytes")
  unless policy.accepts h bytes do throw (IO.userError "wrong managed result")
  return bytes

/-- A success observed after worker settlement. -/
public structure Closed where
  /-- Original managed slot. -/
  handle : Control.DispatchHandle
  /-- Accepted success reference. -/
  receipt : ByteArray
  /-- Retained occurrence and its positive drain evidence. -/
  quiet : Recovery.Quiescence

/-- Reopen the exact protected input. This path works after the active
dispatch and slot have disappeared. -/
public def closed (j : Job) (policy : Policy) : IO Closed := do
  let dst ← IO.ofExcept (project j.target j.call)
  let i ← j.openInput dst
  let grant ← recover j dst i
  let receipt ← completed policy i grant.handle
  let quiet ← drained j grant.handle
  if ← i.held 0 then throw (IO.userError "worker slot remains charged")
  return ⟨grant.handle, receipt, quiet⟩

private def Job.store (j : Job) : IO ResourceReservation.Store :=
  ResourceReservedPostgres.reopen (guarded j.writer j.scope j.target) j.config.pool j.config.limits j.config.pin.identity

/-- Transfer only the historical outcome to the named ledger. Retain
the result bytes in the managed authority. Retry across either lost
reply by reading back both authorities before changing any hold. -/
public def settle (j : Job) (policy : Policy) : IO Closed := do
  let result ← closed j policy
  let _ ← original j
  let store ← j.store
  let answer ← store.authority.resolve j.call.key j.target.claimant 0 .succeeded
  unless answer = .committed ∨ answer = .alreadyCommitted do throw (IO.userError "source success refused")
  let before ← original j
  unless before.entry = .terminal 0 .succeeded do throw (IO.userError "source success not retained")
  let _ ← store.authority.release j.call.key 0
  let after ← original j
  unless after.entry = .terminal 0 .succeeded ∧ after.charged = some false do throw (IO.userError "source remains unsettled")
  return result

private def active (j : Job) (grant : WorkerDispatch.Grant) :=
  recheck j.source j.writer j.config j.target j.pool j.call j.item grant

private def worker (j : Job) (grant : WorkerDispatch.Grant) (transport : WorkerDispatch.ScopedTransport) :
    WorkerDispatch.Client where
  send h command := do
    match command with
    | .start | .complete _ => if let .error e ← (active j grant).toBaseIO then return .error (.unobserved e)
    | _ => pure ()
    transport.send j.target.token h command

private def commandName : Control.Command → String
  | .bind => "Bind" | .start => "Start" | .observe => "Observe" | .revoke => "Revoke"
  | .confirmQuiescence => "ConfirmQuiescence" | .complete _ => "Complete" | .settle => "Settle"

private def unavailable : WorkerDispatch.Error → String
  | .command c (.unobserved e) => s!"managed {commandName c} unobserved ({e})"
  | .command c .launchRejected => s!"managed {commandName c} refused launch"
  | .command c .scopeRejected => s!"managed {commandName c} refused scope"
  | .command c (.invalidRequest _) => s!"managed {commandName c} invalid request"
  | .unexpectedReply c _ => s!"managed {commandName c} unexpected reply"
  | .evidencePolicy e => s!"managed evidence check failed ({e})"

private def advance (j : Job) (policy : Policy) (client : WorkerDispatch.Client) (grant : WorkerDispatch.Grant) : IO Unit := do
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret j.call.request.descriptor)
  active j grant
  policy.prepare grant.handle
  active j grant
  match ← client.advance grant (fun evidence => do
    unless agrees work evidence do return false
    active j grant
    return true) with
  | .ok (.observed _ (some .unavailable) _) => throw (IO.userError "managed Start refused")
  | .ok (.observed none _ _) => throw (IO.userError "missing managed Observe snapshot")
  | .ok (.observed (some snapshot) _ completion) => match snapshot.localReply, completion with
    | some (.error ()), _ => throw (IO.userError "worker reported local failure without a success decision")
    | some (.ok _), some (.decided .committed)
    | some (.ok _), some (.decided .alreadyCommitted) => IO.eprintln s!"managed request {j.call.key.request} pending settlement"
    | none, none => IO.eprintln s!"managed request {j.call.key.request} awaiting result ({repr snapshot.phase})"
    | _, _ => throw (IO.userError "unconfirmed managed completion")
  | .ok (.unbound binding) => throw (IO.userError s!"managed Bind failed ({repr binding})")
  | .error e => throw (IO.userError (unavailable e))

/-- Interpret the worker reply against the exact hold read *after* Retire.
A missing hold permits the independent checks in `closed` even when worker
recovery released it concurrently. A positive wait is distinct from a lost
reply or refusal. -/
public def retirement (held : Bool) (reply : Except WorkerDispatch.Error WorkerDispatch.Retirement) : Except String Bool :=
  if !held then .ok true else
  match reply with
  | .ok (.unconfirmed (some .held)) | .ok (.unconfirmed (some .pending))
  | .ok (.unconfirmed (some .active)) | .ok (.unconfirmed (some .stopping)) | .ok (.settlement .busy) => .ok false
  | .ok (.unconfirmed (some .quiescent)) | .ok (.unconfirmed (some .settled)) => .error "missing worker settlement reply"
  | .ok (.unconfirmed none) | .ok (.settlement .unknown) => .error "worker retirement unconfirmed"
  | .ok (.settlement (.settled _)) => .error "worker reported settlement with a retained slot"
  | .ok (.unbound _) => .error "worker refused retirement binding"
  | .error e => .error (unavailable e)

/-- Recheck the pinned slot independently of any success, refusal or lost reply. -/
public def afterRetire {dst : Call} (i : Input dst)
    (reply : Except WorkerDispatch.Error WorkerDispatch.Retirement) : IO Bool := do
  IO.ofExcept (retirement (← i.held 0) reply)

/-- Drive only the worker. A positive answer permits checking for
settlement independently of a concurrent worker-side reconciliation. -/
public def drive (j : Job) (policy : Policy) (transport : WorkerDispatch.ScopedTransport) : IO Bool := do
  let dst ← IO.ofExcept (project j.target j.call)
  let i ← j.openInput dst
  let grant ← recover j dst i
  let client := worker j grant transport
  match ← i.authority with
  | .pending (some 0) => advance j policy client grant; return false
  | .terminal 0 .succeeded =>
    if ← i.held 0 then
      discard <| completed policy i grant.handle
      check j.source j.writer j.config j.target j.call j.item
      let released ← afterRetire i (← client.retire grant)
      unless released do IO.eprintln s!"worker retirement pending for request {dst.key.request}"
      return released
    return true
  | .terminal 0 .failed => throw (IO.userError "managed child failed, source recovery required")
  | .terminal 0 .cancelled => throw (IO.userError "managed child cancelled, source recovery required")
  | _ => throw (IO.userError "managed grant unavailable")

/-- One bounded visit. A missing reply or pending visit never justifies
settlement. A historical success must pass the same checks on replay.
The deployment keeps routes fixed through each authenticated operation. -/
public def visit (j : Job) (policy : Policy) (transport : WorkerDispatch.ScopedTransport) : IO (Option Closed) := do
  if ← drive j policy transport then some <$> settle j policy else return none

end Execution

/-- One configured owner. The issuer supplies an authenticated transport
to this activation and an execution policy for its work. -/
public structure Round where
  /-- Protected registration reader. -/
  source : Tx
  /-- Ordinary named writer. -/
  writer : Tx
  /-- Original issuer and ledger pins. -/
  config : Config
  /-- One immutable binding at the issuer. -/
  target : Target
  /-- Independent worker grant and launch history. -/
  pool : ManagedPool
  /-- Preparation and receipt checks for this worker. -/
  policy : Execution.Policy
  /-- Scoped command port. -/
  transport : WorkerDispatch.ScopedTransport

namespace Round

/-- Include this cursor in the original held observer installation.
The roster identifies the cursor. Every wake still needs a claimant check. -/
public def role (t : Target) : HeldRound.Role := .realization firstRealization lastRealization #[t.claimant]

variable (r : Round)

/-- A wake on the ordinary named ledger, before effect authorization. -/
public abbrev Wake := HeldRound.Grant (role r.target) r.config.pin
private def scope := PostgresAdmission.Identity.scope r.source r.writer r.config
/-- Pair this wake with its recovered enrollment and the configured destination. -/
public def job (row : r.Wake) (item : PostgresAdmission.Expected) : Execution.Job :=
  ⟨r.source, r.writer, r.config, r.target, r.pool, row.call, item⟩

private def ensure (j : Execution.Job) (dst : Call) : IO Unit := do
  let s := PostgresAdmission.Identity.scope j.source j.writer j.config
  let i ← (j.target.activation s).retain j.pool dst (input s j.call j.item)
  match ← i.receipt with
  | none => discard <| reserve j.source j.writer j.config j.target j.pool j.call j.item
  | some (.recorded (.granted 0)) => pure ()
  | _ => throw (IO.userError "unexpected original worker comparison")

/-- Only a charged pending origin can initiate a destination comparison.
A historical worker success needs its original receipt even after release.
An already successful origin can only recover settlement. -/
public def visit (row : r.Wake) : IO Unit := do
  unless row.assignment = 0 do throw (IO.userError "replacement named assignment")
  let dst ← IO.ofExcept (project r.target row.call)
  let some item ← PostgresAdmission.Identity.recover r.source r.writer r.config row.call | throw (IO.userError "missing named enrollment")
  unless item.worker = r.target.worker do throw (IO.userError "wrong worker owner")
  let j := r.job row item
  let v ← Execution.original j
  unless v.charged = some true do throw (IO.userError "named grant no longer held")
  if v.entry = .pending (some 0) then ensure j dst; discard <| Execution.visit j r.policy r.transport
  else discard <| Execution.settle j r.policy

/-- Check both protected endpoints before opening and after joining.
The worker input also checks the full activation inside each slot effect. -/
public def verify : IO Unit := do
  r.scope.binding.verify
  let some pin := r.pool.pool.store.lineage | throw (IO.userError "missing slot history")
  unless pin.identity = r.target.history ∧ (← r.pool.readActivation) = r.target.token do
    throw (IO.userError "changed managed destination")

/-- Open the scoped observer through the same worker guard used for
the origin comparison. Every marker write rechecks that binding. -/
public def openSource (batch : Nat) : IO (HeldRound.Source (role r.target) r.config.pin) :=
  HeldRound.Postgres.Cursor.openSource (guarded r.writer r.scope r.target)
    ⟨role r.target, r.config.pin, r.config.pool, r.config.limits, .ordinary⟩ batch

/-- The common round reports any failed visit, even after advancing. -/
public def runOnce (batch : Nat) : IO Unit := do
  r.verify
  let held ← r.openSource batch
  HeldRound.run held r.visit r.verify true

end Round
end Hydra.Controller.NamedRealizationConsumer.Postgres
