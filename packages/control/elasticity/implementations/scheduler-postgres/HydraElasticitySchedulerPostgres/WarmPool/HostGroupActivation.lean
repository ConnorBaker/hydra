module

public import HydraDirectoryPostgres.ExecutorDirectory
public import HydraElasticityPostgres.Managed
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraFoundation.Hex
public import HydraSqlApi.Batch
public import HydraSqlApi.Contention
public import HydraSqlPostgres.Service
public import HydraWorkerRecovery.WorkerInstance
public import Lean.Data.Json
public import Std.Data.HashMap.Basic
public import Vir.Hash
import HydraCompletionPostgres.ResourceReserved
import HydraSqlPostgres.Codec

/-!
# Fenced grouped worker activation barrier

Pure state-machine model, strict `ActivationBinding` JSON codec, structured
`HostGroupError` and `ActivationOutcome`, capability-typed read-only barrier
readers, compatibility guards, and atomic `activateGroupMemberCore` for the
opt-in `warm_worker_activations` barrier.
-/

namespace Hydra.Controller.SchedulerPostgresHost.Group

open Hydra.Agent (WorkerInstance)
open Hydra.Completion
open Hydra.Controller
open Lean (FromJson Json ToJson fromJson? toJson)

/-- Structured classification of errors returned by host-group operations. -/
public inductive HostGroupError where
  /-- Definitive refusal before any uncertain gate mutation (`[known_refusal]`). -/
  | knownRefusal (message : String)
  /-- Scaler election was contested or superseded (`[election_missed]`). -/
  | electionMissed (message : String)
  /-- A gate write may have committed or the reply was lost (`[uncertain_gate_write]`). -/
  | uncertainGateWrite (message : String)
  deriving DecidableEq, Repr

/-- Stable outcome-class tag for JSON reporting and stderr prefixes. -/
@[expose] public def HostGroupError.tag : HostGroupError → String
  | .knownRefusal _ => "known_refusal"
  | .electionMissed _ => "election_missed"
  | .uncertainGateWrite _ => "uncertain_gate_write"

/-- Extract the underlying detail message. -/
@[expose] public def HostGroupError.message : HostGroupError → String
  | .knownRefusal msg | .electionMissed msg | .uncertainGateWrite msg => msg

/-- Format a `HostGroupError` as an `IO.Error` preserving the canonical
`[known_refusal]` / `[election_missed]` / `[uncertain_gate_write]` prefix. -/
public def HostGroupError.toUserError (err : HostGroupError) : IO.Error :=
  let tag := s!"[{err.tag}]"
  let msg := err.message
  if msg.startsWith tag then IO.userError msg
  else IO.userError s!"{tag} {msg}"

/-- Throw a structured `HostGroupError` as an `IO.Error`. -/
public def throwHostGroup {α : Type} (err : HostGroupError) : IO α :=
  throw err.toUserError

/-- Classify a PostgreSQL or runtime error using structured `SqlAppCode`
(`P0401`–`P0409`) and contention codes before falling back to tag prefixes. -/
public def classifyHostGroupError (attemptedGateWrite : Bool) (err : IO.Error) : HostGroupError :=
  let msg := err.toString
  if attemptedGateWrite || msg.contains "uncertain warm gate write" then
    .uncertainGateWrite msg
  else if (Hydra.Sql.extractAppCode msg).isSome then
    .knownRefusal msg
  else if (Hydra.Sql.classifyContentionMessage msg).isSome then
    .knownRefusal msg
  else if msg.startsWith "[election_missed]" || msg.contains "[election_missed]" then
    .electionMissed msg
  else
    .knownRefusal msg

/-- Pure state of one claimant's fenced worker activation barrier. -/
public structure ActivationState where
  openingSeq : Nat := 0
  admitted : Option WorkerInstance := none
  activationToken : Option String := none
  activated : Bool := false
  activatedInstance : Option WorkerInstance := none
  activatedGeneration : Option Nat := none
  activatedRevision : Option Nat := none
  activatedHost : Option String := none
  activatedPort : Option Nat := none
  deriving DecidableEq, Repr

/-- Canonical deterministic token format matching PostgreSQL's
`track_warm_worker_activation_barrier` SHA-256 trigger. -/
@[expose] public def mintActivationToken (claimant : UInt64) (openingSeq : Nat)
    (actor : WorkerInstance) : String :=
  let digest := Vir.sha256 (s!"{actor.text}:{openingSeq}").toUTF8
  s!"act-{claimant}-{openingSeq}-{digest}"

/-- Closing a gate clears the token and activation while retaining `openingSeq`. -/
@[expose] public def ActivationState.close (s : ActivationState) : ActivationState :=
  { s with
    admitted := none
    activationToken := none
    activated := false
    activatedInstance := none
    activatedGeneration := none
    activatedRevision := none
    activatedHost := none
    activatedPort := none }

/-- Reopening a gate with `actor` advances `openingSeq`, mints a fresh token,
and clears any prior activation whenever `s.admitted ≠ some actor`. -/
@[expose] public def ActivationState.reopen (s : ActivationState)
    (claimant : UInt64) (actor : WorkerInstance) : ActivationState :=
  if s.admitted == some actor then s
  else
    let nextSeq := s.openingSeq + 1
    { openingSeq := nextSeq
      admitted := some actor
      activationToken := some (mintActivationToken claimant nextSeq actor)
      activated := false
      activatedInstance := none
      activatedGeneration := none
      activatedRevision := none
      activatedHost := none
      activatedPort := none }

/-- Fresh activation succeeds iff the gate is open with `actor`, not yet activated,
and `(activationToken, currentGeneration, currentRevision)` match exactly. -/
@[expose] public def ActivationState.activateFresh (s : ActivationState)
    (actor : WorkerInstance) (host : String) (port generation revision : Nat)
    (token : String) (currentGeneration currentRevision : Nat) :
    Option ActivationState :=
  if s.admitted == some actor && !s.activated && s.activationToken == some token &&
      currentGeneration == generation && currentRevision == revision then
    some { s with
      activated := true
      activatedInstance := some actor
      activatedGeneration := some generation
      activatedRevision := some revision
      activatedHost := some host
      activatedPort := some port }
  else
    none

/-- Authoritative lost-reply readback succeeds iff the worker is currently activated
under this exact binding even if `currentGeneration` has since advanced. -/
@[expose] public def ActivationState.replayActivated (s : ActivationState)
    (actor : WorkerInstance) (host : String) (port generation revision : Nat)
    (token : String) (currentGeneration currentRevision : Nat) : Bool :=
  s.activated &&
    s.admitted == some actor &&
    s.activationToken == some token &&
    s.activatedInstance == some actor &&
    s.activatedGeneration == some generation &&
    s.activatedRevision == some revision &&
    s.activatedHost == some host &&
    s.activatedPort == some port &&
    currentRevision == revision &&
    generation ≤ currentGeneration

/-- Complete off-host activation binding inspected and retained before calling
`activate-managed-host-group`. -/
public structure ActivationBinding where
  pool : String
  history : String
  wireHistory : String
  scope : String
  claimant : UInt64
  actor : WorkerInstance
  host : String
  port : Nat
  generation : Nat
  directoryRevision : Nat
  activationToken : String
  deriving DecidableEq, Repr

public instance : ToJson ActivationBinding where
  toJson b := Json.mkObj [
    ("pool", Json.str b.pool),
    ("history", Json.str b.history),
    ("wireHistory", Json.str b.wireHistory),
    ("scope", Json.str b.scope),
    ("claimant", toJson b.claimant),
    ("actor", Json.str b.actor.text),
    ("host", Json.str b.host),
    ("port", toJson b.port),
    ("generation", toJson b.generation),
    ("directoryRevision", toJson b.directoryRevision),
    ("activationToken", Json.str b.activationToken)
  ]

public instance : FromJson ActivationBinding where
  fromJson? json :=
    let decodeWorker : Json → Hydra.Config.Validate String WorkerInstance := fun raw =>
      match fromJson? (α := String) raw with
      | .error err => .fail err
      | .ok text => Hydra.Config.Validate.ofExcept (WorkerInstance.parse text)
    let schema : Hydra.Config.SchemaObj ActivationBinding :=
      ActivationBinding.mk <$>
        Hydra.Config.SchemaObj.field "pool" <*>
        Hydra.Config.SchemaObj.field "history" <*>
        Hydra.Config.SchemaObj.field "wireHistory" <*>
        Hydra.Config.SchemaObj.field "scope" <*>
        Hydra.Config.SchemaObj.field "claimant" <*>
        Hydra.Config.SchemaObj.fieldWith "actor" decodeWorker <*>
        Hydra.Config.SchemaObj.field "host" <*>
        Hydra.Config.SchemaObj.field "port" <*>
        Hydra.Config.SchemaObj.field "generation" <*>
        Hydra.Config.SchemaObj.field "directoryRevision" <*>
        Hydra.Config.SchemaObj.field "activationToken"
    do
      let b ← schema.decode json
      unless !b.pool.trimAscii.isEmpty && !b.host.trimAscii.isEmpty &&
          0 < b.port && b.port < UInt16.size &&
          !b.activationToken.trimAscii.isEmpty &&
          b.generation < 2^63 && b.directoryRevision < 2^63 do
        throw "invalid activation binding fields"
      return b

/-- Typed result of activating a barrier-protected group member. -/
public structure ActivationOutcome where
  replayed : Bool
  pool : String
  history : String
  wireHistory : String
  scope : String
  claimant : UInt64
  actor : WorkerInstance
  host : String
  port : Nat
  activatedGeneration : Nat
  currentGeneration : Nat
  directoryRevision : Nat
  activationToken : String
  deriving DecidableEq, Repr

public instance : ToJson ActivationOutcome where
  toJson o := Json.mkObj [
    ("status", Json.str "activated"),
    ("outcomeClass", Json.str "activated"),
    ("replayed", toJson o.replayed),
    ("pool", Json.str o.pool),
    ("history", Json.str o.history),
    ("wireHistory", Json.str o.wireHistory),
    ("scope", Json.str o.scope),
    ("claimant", toJson o.claimant),
    ("actor", Json.str o.actor.text),
    ("host", Json.str o.host),
    ("port", toJson o.port),
    ("activatedGeneration", toJson o.activatedGeneration),
    ("currentGeneration", toJson o.currentGeneration),
    ("directoryRevision", toJson o.directoryRevision),
    ("activationToken", Json.str o.activationToken)
  ]

/-- Observed row from `hydra_resource_reserved.warm_worker_activations`. -/
public structure ActivationRow where
  openingSeq : Nat
  activationToken : Option String
  activated : Bool
  activatedInstance : Option WorkerInstance
  activatedGeneration : Option Nat
  activatedRevision : Option Nat
  activatedHost : Option String
  activatedPort : Option Nat
  deriving DecidableEq, Repr

/-- Check whether the database has `warm_worker_activations` using a read-only
capability handle and verify compatibility against any explicit
`workerActivationBarrier` config setting. -/
public def checkBarrierCompatRo (tx : Hydra.Sql.ReadOnlyTx)
    (configured : Option Bool) : IO Bool := do
  let actual ← WarmPool.Postgres.Managed.hasActivationBarrierRo tx
  if let some expected := configured then
    unless actual == expected do
      throwHostGroup (.knownRefusal
        s!"workerActivationBarrier mismatch: config expects {expected}, database has {actual}")
  return actual

/-- Check whether the database has `warm_worker_activations` and verify
compatibility against any explicit `workerActivationBarrier` config setting. -/
public def checkBarrierCompat (tx : Hydra.Sql.Postgres.Transaction)
    (configured : Option Bool) : IO Bool :=
  checkBarrierCompatRo tx.toReadOnly configured

private def decodeOptNat (obj : Json) (key : String) : IO (Option Nat) :=
  match obj.getObjVal? key with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok val => some <$> IO.ofExcept (fromJson? (α := Nat) val)

private def decodeOptStr (obj : Json) (key : String) : IO (Option String) :=
  match obj.getObjVal? key with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok val => some <$> IO.ofExcept (fromJson? (α := String) val)

/-- Read activation barrier rows for `claimants` in one read-only SQL query. -/
public def readActivationRowsRo (tx : Hydra.Sql.ReadOnlyTx)
    (claimants : Array UInt64) : IO (Std.HashMap UInt64 ActivationRow) := do
  if claimants.isEmpty then return {}
  let ids := String.intercalate "," (claimants.toList.map toString)
  let raw ← tx.query s!"SELECT COALESCE(json_agg(json_build_object(
      'claimant', claimant::text,
      'openingSeq', opening_seq,
      'activationToken', activation_token,
      'activated', activated,
      'activatedInstance', CASE WHEN activated_instance IS NULL THEN NULL ELSE encode(activated_instance, 'hex') END,
      'activatedGeneration', activated_generation,
      'activatedRevision', activated_revision,
      'activatedHost', activated_host,
      'activatedPort', activated_port
    ) ORDER BY claimant), '[]'::json)::text
    FROM hydra_resource_reserved.warm_worker_activations
    WHERE claimant = ANY(ARRAY[{ids}]::numeric[])"
  let items ← IO.ofExcept ((Json.parse raw).bind (fromJson? (α := Array Json)))
  let mut map : Std.HashMap UInt64 ActivationRow := {}
  for item in items do
    let claimant ← IO.ofExcept (item.getObjValAs? UInt64 "claimant")
    let openingSeq ← IO.ofExcept (item.getObjValAs? Nat "openingSeq")
    let activationToken ← decodeOptStr item "activationToken"
    let activated ← IO.ofExcept (item.getObjValAs? Bool "activated")
    let instHex ← decodeOptStr item "activatedInstance"
    let activatedInstance ← match instHex with
      | none => pure none
      | some h =>
        let txt ← Hydra.Sql.decodeTextBlobIO "invalid activated worker instance" h
        pure (some (← IO.ofExcept (WorkerInstance.parse txt)))
    let activatedGeneration ← decodeOptNat item "activatedGeneration"
    let activatedRevision ← decodeOptNat item "activatedRevision"
    let activatedHost ← decodeOptStr item "activatedHost"
    let activatedPort ← decodeOptNat item "activatedPort"
    map := map.insert claimant {
      openingSeq, activationToken, activated, activatedInstance,
      activatedGeneration, activatedRevision, activatedHost, activatedPort
    }
  return map

/-- Read activation barrier rows for `claimants` in one read-only SQL query. -/
public def readActivationRows (tx : Hydra.Sql.Postgres.Transaction)
    (claimants : Array UInt64) : IO (Std.HashMap UInt64 ActivationRow) :=
  readActivationRowsRo tx.toReadOnly claimants

/-- Build JSON fields for one member when `hasBarrier` is enabled, returning
whether `admitted` is validly activated on its current opening. -/
public def activationMemberFields (hasBarrier : Bool) (actRow : Option ActivationRow)
    (fleet : Option WarmPool.Postgres.Config) (claimant : UInt64) (host : String)
    (port generation revision : Nat) (admitted : Option WorkerInstance)
    (directoryMatches : Bool) : Bool × List (String × Json) :=
  if !hasBarrier then (true, [])
  else
    let activated := match actRow, admitted with
      | some r, some a => r.activated && r.activatedInstance == some a
      | _, _ => false
    let token := actRow.bind (·.activationToken)
    let bindingJson : Json :=
      match fleet, admitted, token with
      | some f, some a, some tok =>
        if directoryMatches then
          toJson ({
            pool := f.pool
            history := f.history
            wireHistory := f.wireHistory
            scope := f.scope
            claimant
            actor := a
            host
            port
            generation
            directoryRevision := revision
            activationToken := tok
          } : ActivationBinding)
        else Json.null
      | _, _, _ => Json.null
    (activated, [
      ("activationRequired", toJson true),
      ("activated", toJson activated),
      ("activationToken", match token with | some t => Json.str t | none => Json.null),
      ("activationBinding", bindingJson)
    ])

/-- Atomically activate a barrier-protected worker member matching `binding`,
or perform authoritative lost-reply readback (`replayed = true`) when that exact
opening is already activated even after `generation` has subsequently advanced. -/
public def activateGroupMemberOutcome (tx : Hydra.Sql.Postgres.Transaction)
    (fleet : WarmPool.Postgres.Config) (configuredBarrier : Option Bool)
    (memberHost : String) (memberPort : Nat) (memberDrainRequested : Bool)
    (memberExpectedWorker : Option WorkerInstance) (binding : ActivationBinding) :
    IO ActivationOutcome := do
  let hasBarrier ← checkBarrierCompat tx configuredBarrier
  unless hasBarrier do
    throwHostGroup (.knownRefusal
      "managed warm fleet lacks workerActivationBarrier; provision a fresh fleet with workerActivationBarrier enabled")
  unless binding.pool == fleet.pool && binding.history == fleet.history &&
      binding.wireHistory == fleet.wireHistory && binding.scope == fleet.scope do
    throwHostGroup (.knownRefusal "activation binding does not match managed warm fleet identity")
  unless fleet.claimants.contains binding.claimant do
    throwHostGroup (.knownRefusal "activation binding claimant is outside configured fleet")
  unless binding.host == memberHost && binding.port == memberPort do
    throwHostGroup (.knownRefusal "activation binding host/port does not match configured member")
  if memberDrainRequested then
    throwHostGroup (.knownRefusal "cannot activate worker while drainRequested is enabled for this member")
  if memberExpectedWorker.any (· != binding.actor) then
    throwHostGroup (.knownRefusal "activation binding actor conflicts with configured expectedWorker")
  unless !binding.activationToken.trimAscii.isEmpty &&
      0 < binding.port && binding.port < UInt16.size &&
      binding.generation < 2^63 && binding.directoryRevision < 2^63 do
    throwHostGroup (.knownRefusal "invalid activation binding fields")
  let b ← WarmPool.Postgres.bind fleet .managedWarm
  let pinPred ← IO.ofExcept
    (ExecutorDirectory.Postgres.pinMatchSql ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩)
  let actorSql := Hydra.Sql.Postgres.sqlUtf8Bytes binding.actor.text
  let hostBytesSql := Hydra.Sql.Postgres.sqlUtf8Bytes binding.host
  let hostTextSql := Hydra.Sql.Postgres.sqlUtf8Text binding.host
  let tokTextSql := Hydra.Sql.Postgres.sqlUtf8Text binding.activationToken
  let raise := Hydra.Sql.Postgres.raiseAppCode
  let replyRaw ← tx s!"
    {WarmPool.Postgres.guardFleet b none}
    DO $activate$
    DECLARE
      w_instance bytea;
      a_row hydra_resource_reserved.warm_worker_activations%ROWTYPE;
      d_rev numeric;
      d_worker bytea;
      d_host bytea;
      d_port integer;
      d_draining boolean;
      cur_gen bigint;
      actor_bytes bytea := {actorSql};
      host_bytes bytea := {hostBytesSql};
      host_text text := {hostTextSql};
      tok_text text := {tokTextSql};
    BEGIN
      IF to_regclass('hydra_resource_reserved.warm_intake') IS NOT NULL
          OR to_regclass('hydra_resource_reserved.warm_lease') IS NOT NULL THEN
        {raise .plainFleetRequired "[known_refusal] managed activation requires a plain fleet"}
      END IF;
      IF NOT EXISTS (
        SELECT 1 FROM hydra_executor_directory.pin
        WHERE {pinPred}
      ) THEN
        {raise .directoryPinMismatch "[known_refusal] Wrong executor directory history or activation"}
      END IF;
      IF to_regclass('hydra_resource_reserved.warm_worker_activations') IS NULL THEN
        {raise .activationBarrierRefused "[known_refusal] managed warm fleet lacks workerActivationBarrier; provision a fresh fleet with workerActivationBarrier enabled"}
      END IF;
      SELECT w.instance INTO STRICT w_instance FROM hydra_resource_reserved.warm_workers w
        WHERE w.claimant = {binding.claimant} FOR UPDATE;
      SELECT * INTO STRICT a_row FROM hydra_resource_reserved.warm_worker_activations a
        WHERE a.claimant = {binding.claimant} FOR UPDATE;
      SELECT count(*)::bigint INTO cur_gen
        FROM hydra_resource_reserved.recoverable_grants g
        JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
        WHERE g.assignment IS NOT NULL AND g.claimant = {binding.claimant};
      IF w_instance IS NULL THEN
        {raise .workerGateClosed s!"[known_refusal] worker gate is closed for claimant {binding.claimant}"}
      END IF;
      IF w_instance IS DISTINCT FROM actor_bytes THEN
        {raise .workerActorMismatch s!"[known_refusal] admitted worker instance does not match activation binding for claimant {binding.claimant}"}
      END IF;
      SELECT d.revision, d.worker, d.host, d.port, d.draining
        INTO d_rev, d_worker, d_host, d_port, d_draining
        FROM hydra_executor_directory.roles d
        WHERE d.claimant = {binding.claimant} AND d.journal = ''::bytea;
      IF NOT FOUND THEN
        {raise .directoryRoleInvalid s!"[known_refusal] executor directory role is missing for claimant {binding.claimant}"}
      END IF;
      IF d_draining THEN
        {raise .directoryRoleInvalid s!"[known_refusal] executor directory role is draining for claimant {binding.claimant}"}
      END IF;
      IF d_worker IS DISTINCT FROM actor_bytes
          OR d_host IS DISTINCT FROM host_bytes
          OR d_port IS DISTINCT FROM {binding.port}
          OR d_rev IS DISTINCT FROM {binding.directoryRevision}::numeric THEN
        {raise .directoryRoleInvalid s!"[known_refusal] executor directory role does not match activation binding for claimant {binding.claimant}"}
      END IF;
      IF a_row.activated THEN
        IF a_row.activation_token IS NOT DISTINCT FROM tok_text
            AND a_row.activated_instance IS NOT DISTINCT FROM actor_bytes
            AND a_row.activated_generation IS NOT DISTINCT FROM {binding.generation}::bigint
            AND a_row.activated_revision IS NOT DISTINCT FROM {binding.directoryRevision}::bigint
            AND a_row.activated_host IS NOT DISTINCT FROM host_text
            AND a_row.activated_port IS NOT DISTINCT FROM {binding.port}::integer
            AND cur_gen >= {binding.generation}::bigint THEN
          PERFORM set_config('hydra.act_reply',
            json_build_object(
              'status', 'activated',
              'outcomeClass', 'activated',
              'replayed', true,
              'activatedGeneration', {binding.generation}::bigint,
              'currentGeneration', cur_gen)::text, true);
          RETURN;
        END IF;
        {raise .staleActivationToken s!"[known_refusal] activation binding does not match active opening for claimant {binding.claimant}"}
      END IF;
      IF a_row.activation_token IS NULL OR a_row.activation_token IS DISTINCT FROM tok_text THEN
        {raise .staleActivationToken s!"[known_refusal] stale or invalidated activation token for claimant {binding.claimant}"}
      END IF;
      IF cur_gen <> {binding.generation}::bigint THEN
        {raise .grantGenerationMismatch s!"[known_refusal] grant generation does not match activation binding generation {binding.generation}"}
      END IF;
      UPDATE hydra_resource_reserved.warm_worker_activations
        SET activated = true,
            activated_instance = actor_bytes,
            activated_generation = {binding.generation}::bigint,
            activated_revision = {binding.directoryRevision}::bigint,
            activated_host = host_text,
            activated_port = {binding.port}::integer
        WHERE claimant = {binding.claimant};
      PERFORM set_config('hydra.act_reply',
        json_build_object(
          'status', 'activated',
          'outcomeClass', 'activated',
          'replayed', false,
          'activatedGeneration', {binding.generation}::bigint,
          'currentGeneration', cur_gen)::text, true);
    END $activate$;
    SELECT current_setting('hydra.act_reply')" false
  let obj ← IO.ofExcept (Json.parse replyRaw)
  let replayed ← IO.ofExcept (obj.getObjValAs? Bool "replayed")
  let currentGeneration ← IO.ofExcept (obj.getObjValAs? Nat "currentGeneration")
  return {
    replayed
    pool := fleet.pool
    history := fleet.history
    wireHistory := fleet.wireHistory
    scope := fleet.scope
    claimant := binding.claimant
    actor := binding.actor
    host := binding.host
    port := binding.port
    activatedGeneration := binding.generation
    currentGeneration
    directoryRevision := binding.directoryRevision
    activationToken := binding.activationToken
  }

/-- JSON-rendering wrapper around `activateGroupMemberOutcome`. -/
public def activateGroupMemberCore (tx : Hydra.Sql.Postgres.Transaction)
    (fleet : WarmPool.Postgres.Config) (configuredBarrier : Option Bool)
    (memberHost : String) (memberPort : Nat) (memberDrainRequested : Bool)
    (memberExpectedWorker : Option WorkerInstance) (binding : ActivationBinding) : IO Json :=
  toJson <$> activateGroupMemberOutcome tx fleet configuredBarrier
    memberHost memberPort memberDrainRequested memberExpectedWorker binding

end Hydra.Controller.SchedulerPostgresHost.Group
