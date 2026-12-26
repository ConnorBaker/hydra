module

import HydraDirectoryPostgres.ExecutorDirectory
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraSqlPostgres.Codec
import HydraSqlPostgres.Service
import HydraQueuePostgres.RegistrationAdmission
import HydraQueuePostgres.NamedEvaluationConsumer
import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueue.NamedEvaluationMaterialization.PlacementSet
import HydraElasticityPostgres.Managed
import HydraElasticityPostgres.Managed.Intake
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraQueuePostgres.HeldRound
import HydraCompletionPostgres.ResourceReserved
import HydraQueue.DurableQueue.RequestRange
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraAdmission.EvaluationEnrollment

import HydraTransport.Grpc
import HydraJobsetApi.Service.Types
import HydraQueueNix.NamedPlacement.Offer
import HydraQueueNix.DurableQueue.RealizationEligibility.Registration
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.GroupEvaluationBudget

/-! One installation under exclusive custody of three fresh databases on
the same protected writer. Each database transaction commits separately.
An interruption requires inspection of all three before operator recovery. -/

open Lean (Json toJson)
open Hydra.Controller Hydra.Controller.DurableQueue Hydra.Completion
open PostgresAdmission.Identity RemoteEvaluationWork
open Hydra.Sql.Postgres (ServiceTarget)

private abbrev Tx := Hydra.Sql.Postgres.Transaction

private structure Setup where
  source : ServiceTarget
  ledger : ServiceTarget
  managed : ServiceTarget
  project : String
  jobset : String
  host : String
  port : Nat
  evaluationPlacement : EvaluationEnrollment.Placement
  rule : NamedEvaluationMaterialization.Rule
  reserveWhileCold : Option Bool := none
  workerActivationBarrier : Option Bool := none
  controlledIntake : Option Bool := none
  controllerTerm : Option Json := none
  issue : Option WarmPool.Postgres.Managed.Intake.Lease.Issue := none
  invocationRange : Option NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin := none
  evaluationGroupBudget : Option Hydra.Controller.GroupEvaluationBudget.Policy := none
  deriving Lean.FromJson

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private inductive Mode where
  | elastic (election : Bool) (workerBarrier : Bool := false)
  | controlled (issue : Option WarmPool.Postgres.Managed.Intake.Lease.Issue)

-- Do not reinterpret a singleton registration policy or a previous receipt.
private def groupedSetup (c : Setup) (raw : Json) : Except String Bool := do
  let fields ← raw.getObj?
  let some value := fields.get? "groupedManaged" | return false
  unless ← Lean.fromJson? (α := Bool) value do return false
  for (key, v) in fields.toList do
    match key with
    | "source" | "ledger" | "managed" | "project" | "jobset" | "host" | "port"
    | "evaluationPlacement" | "evaluationResourceLimits" | "realizationResourceLimits"
    | "rule" | "groupedManaged" | "reserveWhileCold" | "scalerElection" | "workerActivationBarrier"
    | "invocationRange" | "evaluationGroupBudget" => pure ()
    | "controlledIntake" =>
      if ← Lean.fromJson? (α := Bool) v then throw s!"incompatible grouped setup field: {key}"
    | _ => throw s!"unsupported grouped setup field: {key}"
  for (key, expected) in [("source", toJson c.source), ("ledger", toJson c.ledger),
      ("managed", toJson c.managed), ("evaluationPlacement", toJson c.evaluationPlacement),
      ("rule", toJson c.rule)] do
    unless fields.get? key == some expected do throw s!"expected canonical {key}"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate c.rule
  unless 0 < c.rule.placements.size do throw "expected at least one grouped placement"
  return true

private def mode (c : Setup) (election grouped : Bool) : IO Mode := do
  if c.controllerTerm.isSome then
    throw (IO.userError "fresh setup cannot accept an existing controllerTerm")
  let elastic := grouped || c.reserveWhileCold.getD false
  let workerBarrier := c.workerActivationBarrier.getD false
  if election && !elastic then
    throw (IO.userError "scalerElection requires reserveWhileCold")
  if workerBarrier && !(grouped && election) then
    throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  if elastic && c.issue.isSome then
    throw (IO.userError "issue conflicts with reserveWhileCold")
  unless c.controlledIntake.all (· == !elastic) do
    throw (IO.userError "controlledIntake must agree with the chosen setup mode")
  unless c.issue.all (·.valid) do throw (IO.userError "invalid initial controller identity")
  return if elastic then .elastic election workerBarrier else .controlled c.issue

private def decodeSortedLimits (poolLabel : String) (value : Json) (errMsg : String) :
    IO (Array ResourceReservation.Limit) := do
  let configured : Array ResourceReservation.Limit ← IO.ofExcept (Lean.fromJson? value)
  unless toJson configured == value do throw (IO.userError errMsg)
  ResourceReservedPostgres.validateLimits poolLabel configured
  return configured.qsort (fun a b => a.name < b.name)

-- Each evaluator grant charges the full placement until settlement. An
-- authorized replacement may overlap its predecessor without releasing it.
private def evaluatorLimits (c : Setup) (input : Option Json) :
    IO (Array ResourceReservation.Limit) := do
  let demand := c.evaluationPlacement.demand
  let some value := input | do
    unless demand == #[⟨"cpu", 1⟩] do throw (IO.userError "expected one CPU for the evaluator")
    return limits
  let configured ← decodeSortedLimits "evaluation" value "expected named evaluation resource limits"
  discard <| IO.ofExcept (ResourceReservation.Binding.encode ⟨"", demand⟩)
  unless demand.all (fun charge =>
      configured.any (fun bound => charge.name == bound.name && charge.units ≤ bound.maximum)) do
    throw (IO.userError "evaluation placement exceeds configured limits")
  return configured

-- A grouped fleet can declare per-worker or shared named limits so
-- independent workers can run concurrently. Single-worker and default setups
-- keep the one-CPU limit.
private def realizationLimits (c : Setup) (input : Option Json) (grouped : Bool) :
    IO (Array ResourceReservation.Limit) := do
  let one : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let some value := input | do
    unless c.rule.placements.all (·.demand == one) do
      throw (IO.userError "expected one CPU per worker")
    return limits
  unless grouped do
    throw (IO.userError "realizationResourceLimits requires groupedManaged")
  decodeSortedLimits "warm" value "expected named realization resource limits"

private def validate (c : Setup) (grouped : Bool) (destLimits : Array ResourceReservation.Limit) :
    IO NamedPlacement := do
  unless grouped || c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let some offer := c.rule.placements[0]? | throw (IO.userError "missing managed placement")
  let component := fun (name : String) =>
    !name.trimAscii.isEmpty && name != "." && name != ".." && !name.contains '/'
  unless component c.project && component c.jobset &&
      Hydra.Jobset.validJob c.rule.name && Hydra.Jobset.validOutput c.rule.output &&
      c.rule.originStore == "local" && c.rule.storeDir == "/nix/store" &&
      Hydra.Evaluator.Profiles.validKey c.rule.profile &&
      Hydra.Transport.Grpc.validClientHost c.host && 0 < c.port && c.port < UInt16.size &&
      c.rule.placements.all (fun p => p.targetStore == "local") do
    throw (IO.userError "expected one named job, evaluator route and local Nix stores")
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate destLimits c.rule.storeDir c.rule.originStore c.rule.output c.rule.placements)
  return offer

-- Inspect the actual targets, including aliases in different service files.
private def inspect (tx : Tx) : IO (String × Bool) := do
  let result ← tx "SELECT json_build_array(current_database(),
    EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_')))
    WHERE NOT pg_is_in_recovery() AND current_setting('default_transaction_read_only') = 'off'" true
  IO.ofExcept ((Json.parse result).bind Lean.fromJson?)

private def report (role : String) (tx : Tx) : IO Unit := do
  try
    let (name, present) ← inspect tx
    let status := if present then "Hydra schemas present" else "no Hydra schemas observed"
    IO.eprintln s!"{role} {toJson name}: {status}"
  catch _ =>
    IO.eprintln s!"{role}: unknown database state"

private def history (c : Config)
    (range : Option NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin := none) : Json :=
  let fields := Json.mkObj [("evaluationOrigin", toJson c.origin.evaluation),
    ("realizationOrigin", toJson c.origin.realization), ("ledgerHistory", toJson c.pin.identity),
    ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]
  let fields := match c.policy with
    | none => fields
    | some policy => fields.setObjVal! "admissionPolicy" (toJson policy)
  match range with
  | none => fields
  | some pin => fields.setObjVal! "invocationRange" (toJson pin)

private def installHistory (source writer : Tx) (c : Config)
    (mode : ResourceReservedPostgres.Mode) (idempotent : Bool := false) : IO Unit := do
  let hasTable (tx : Tx) (rel : String) : IO Bool := do
    if !idempotent then return false
    return (← tx s!"SELECT to_regclass('{rel}') IS NOT NULL" true) == "t"
  unless ← hasTable source "hydra_jobset_run_registry.runs" do
    match c.allocation with
    | none => discard <| PostgresJobsetRunRegistry.openWith source
    | some a => discard <| PostgresJobsetRunRegistry.openAssigned source a
  unless ← hasTable source "hydra_realization_registration.bindings" do
    discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
  unless ← hasTable source "hydra_jobset_run_registry.queue_origin" do
    provisionSource source c
  unless ← hasTable writer s!"{ResourceReservedPostgres.table}.registration_cursor" do
    provisionLedger source writer c mode
  unless ← hasTable writer "hydra_grant_proposals.scopes" do
    provisionCaller source writer c mode
  unless ← hasTable writer s!"{ResourceReservedPostgres.table}.proposal_enrollment" do
    provisionEnrollment source writer c mode

private def setupResult (c : Setup) (grouped : Bool) (fleet : WarmPool.Postgres.Config)
    (e d : Config) (elastic election : Bool)
    (term : Option WarmPool.Postgres.Managed.Intake.Lease.Term := none)
    (workerBarrier : Bool := false) : Json :=
  let receipt config registry writer range :=
    if grouped then ((history config range).setObjVal! "registry" (toJson (registry : ServiceTarget))).setObjVal!
      "ledger" (toJson (writer : ServiceTarget))
    else history config range
  let pins := Json.mkObj [("evaluator", receipt e c.source c.ledger c.invocationRange),
    ("destination", receipt d c.managed c.managed none),
    ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("evaluationPlacement", toJson c.evaluationPlacement), ("rule", toJson c.rule)]
  let pins := match c.evaluationGroupBudget with
    | none => pins
    | some policy => pins.setObjVal! "evaluationGroupBudget" (toJson policy)
  let result := Json.mkObj [("project", toJson c.project), ("jobset", toJson c.jobset),
    ("host", toJson c.host), ("port", toJson c.port), ("managedWarmQueue", pins)]
  if elastic then
    let pins :=
      if grouped then
        let g := result.setObjVal! "groupedManaged" true
        if c.reserveWhileCold.getD false then g.setObjVal! "reserveWhileCold" true else g
      else result.setObjVal! "reserveWhileCold" true
    let base := if election then pins.setObjVal! "scalerElection" true else pins
    if workerBarrier then base.setObjVal! "workerActivationBarrier" true else base
  else term.elim result (fun t => result.setObjVal! "controllerTerm" (toJson t))

private def evaluatorRoutes (c : Setup) :
    IO (Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) := do
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  return #[Endpoint.bound (Protected.grpc id c.evaluationPlacement.claimant ⟨c.host, c.port.toUInt16, 10000⟩)]

private partial def canonicalizeJson : Json → Json
  | .obj fields =>
    let sorted := fields.toArray.qsort (fun a b => a.1 < b.1)
    Json.mkObj (sorted.toList.map fun (k, v) => (k, canonicalizeJson v))
  | .arr items => Json.arr (items.map canonicalizeJson)
  | other => other

private def canonicalIntentBytes (kind : String) (raw : Json) : ByteArray :=
  (Json.mkObj [("kind", toJson kind), ("intent", canonicalizeJson raw)]).compress.toUTF8

private structure OriginPair where
  evaluation : String
  realization : String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

private def OriginPair.ofOrigin (o : RegistrationOrigin) : OriginPair :=
  ⟨o.evaluation, o.realization⟩

private def OriginPair.toOrigin (o : OriginPair) : RegistrationOrigin :=
  ⟨o.evaluation, o.realization⟩

private def installEvaluatorHistory (source ledger : Tx) (c : Setup)
    (capacity : Array ResourceReservation.Limit) (alloc : Option JobsetRunRegistry.Assignment)
    (plannedOrigin : OriginPair) (idempotent : Bool := false) :
    IO Config := do
  let table := ResourceReservedPostgres.table
  let hasPool ← if idempotent then do
      pure ((← ledger s!"SELECT to_regclass('{table}.pool') IS NOT NULL" true) == "t")
    else pure false
  let pin ← if hasPool then do
      let raw ← ledger s!"SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton" true
      let limits := capacity.qsort (fun a b => a.name < b.name)
      let binding := ResourceReservedPostgres.poolBinding "evaluation" limits .ordinary
      let (_, guarded) := ResourceReservedPostgres.pinned ledger (ResourceReservedPostgres.bytes binding) raw false
      pure (⟨table, raw, discard (guarded "SELECT 1" true)⟩ : LedgerLineage)
    else do
      let evaluator ← ResourceReservedPostgres.openWith ledger "evaluation" capacity
      match evaluator.authority.lineage with
      | some p => pure p
      | none => throw (IO.userError "missing evaluator pin")
  let scope := (toJson (c.project, c.jobset)).compress
  let e : Config := ⟨pin, plannedOrigin.toOrigin, "evaluation", capacity, #[scope], none, alloc⟩
  installHistory source ledger e .ordinary idempotent
  return e

private def finishEvaluatorProvision (source ledger : Tx) (e : Config)
    (routes : Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) (idempotent : Bool := false) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let hasHeld ← if idempotent then do
      pure ((← ledger s!"SELECT to_regclass('{table}.held_cursor') IS NOT NULL" true) == "t")
    else pure false
  unless hasHeld do
    NamedEvaluationConsumer.Postgres.provision source ledger e routes
  discard <| HeldRound.Postgres.Cursor.openSource ledger
    ⟨NamedEvaluationConsumer.Postgres.role routes, e.pin, e.pool, e.limits, .ordinary⟩ 1

private structure DbIdentity where
  db : String
  sysId : String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

private structure PlannedPins where
  evalOrigin : OriginPair
  destOrigin : Option OriginPair := none
  wireHistory : Option String := none
  scope : Option String := none
  srcIdentity : Option DbIdentity := none
  ledIdentity : Option DbIdentity := none
  manIdentity : Option DbIdentity := none
  srcOid : Option Nat := none
  ledOid : Option Nat := none
  manOid : Option Nat := none
  workerActivationBarrier : Option Bool := none
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

private def verifyPlannedIdentities (planned : PlannedPins)
    (srcInfo ledInfo manInfo : DbIdentity × Nat) : IO Unit := do
  let checkOne (role : String) (expected : Option DbIdentity) (expOid : Option Nat)
      (actual : DbIdentity × Nat) : IO Unit := do
    if let some exp := expected then
      unless exp == actual.1 do
        throw (IO.userError s!"{role} database identity changed since precommit: expected {toJson exp.db} ({exp.sysId}), got {toJson actual.1.db} ({actual.1.sysId})")
    if let some eOid := expOid then
      unless eOid == actual.2 do
        throw (IO.userError s!"{role} database OID changed since precommit for {toJson actual.1.db} ({actual.1.sysId}): expected OID {eOid}, got OID {actual.2}")
  checkOne "source" planned.srcIdentity planned.srcOid srcInfo
  checkOne "ledger" planned.ledIdentity planned.ledOid ledInfo
  checkOne "managed" planned.manIdentity planned.manOid manInfo

private def requireLegacyPrecommitted (kind : String) (planned : PlannedPins)
    (srcPre ledPre : Option (Bool × Option PlannedPins)) : IO Unit := do
  if planned.srcOid.isNone && srcPre.isNone then
    throw (IO.userError s!"cannot continue {kind}: legacy precommitted intent lacks source database OID for uninitialized target")
  if planned.ledOid.isNone && ledPre.isNone then
    throw (IO.userError s!"cannot continue {kind}: legacy precommitted intent lacks ledger database OID for uninitialized target")

private def precommittedMatches (expected : PlannedPins) : Option (Bool × Option PlannedPins) → Bool
  | none => true
  | some (_, some q) => q == expected
  | some (_, none) => false

private def precommitIntent (tx : Tx) (kind : String) (raw : Json) (planned : PlannedPins) : IO Unit := do
  let intentSql := Hydra.Sql.Postgres.sqlBytes (canonicalIntentBytes kind raw)
  let kindSql := Hydra.Sql.Postgres.sqlUtf8Text kind
  let plannedSql := Hydra.Sql.Postgres.sqlUtf8Text (toJson planned).compress
  let sql := s!"
    CREATE SCHEMA IF NOT EXISTS hydra_installation_intent;
    CREATE TABLE IF NOT EXISTS hydra_installation_intent.precommitted (
      intent_hash text PRIMARY KEY,
      kind text NOT NULL,
      intent_json bytea NOT NULL,
      planned_pins text NOT NULL);
    {Hydra.Sql.Postgres.immutableTableTriggerSql "hydra_installation_intent" "retain_precommitted_intents" "retain_precommitted_intents" "precommitted" "immutable precommitted installation intent" (ifMissing := true)}
    INSERT INTO hydra_installation_intent.precommitted (intent_hash, kind, intent_json, planned_pins)
    VALUES (encode(sha256({intentSql}), 'hex'), {kindSql}, {intentSql}, {plannedSql})
    ON CONFLICT (intent_hash) DO NOTHING;
    SELECT CASE WHEN EXISTS (
      SELECT 1 FROM hydra_installation_intent.precommitted
      WHERE intent_hash = encode(sha256({intentSql}), 'hex')
        AND kind = {kindSql} AND intent_json = {intentSql} AND planned_pins = {plannedSql})
    THEN 'recorded' ELSE 'conflict' END"
  unless (← tx sql false) == "recorded" do
    throw (IO.userError s!"conflicting precommitted installation intent for {kind}")

private def readPrecommitted (tx : Tx) (kind : String) (raw : Json) :
    IO (Option (Bool × Option PlannedPins)) := do
  let hasApp ← tx "SELECT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent')" true
  let hasIntent ← tx "SELECT to_regclass('hydra_installation_intent.precommitted') IS NOT NULL" true
  if hasIntent != "t" then
    if hasApp == "t" then
      return some (true, none)
    return none
  let intentHex := Hydra.Sql.encodeBlob (canonicalIntentBytes kind raw)
  let kindHex := Hydra.Sql.encodeBlob kind.toUTF8
  let reply ← tx s!"
    SELECT COALESCE((
      SELECT json_build_object(
        'kindMatch', kind = convert_from(decode('{kindHex}', 'hex'), 'UTF8'),
        'intentMatch', intent_json = decode('{intentHex}', 'hex'),
        'planned', planned_pins)::text
      FROM hydra_installation_intent.precommitted
      WHERE intent_hash = encode(sha256(decode('{intentHex}', 'hex')), 'hex')), 'missing')" true
  if reply == "missing" || reply.isEmpty then
    let total ← tx "SELECT count(*) FROM hydra_installation_intent.precommitted" true
    if total != "0" || hasApp == "t" then
      throw (IO.userError s!"foreign or conflicting precommitted installation intent for {kind}")
    return none
  let obj ← IO.ofExcept (Json.parse reply)
  let kindMatch ← IO.ofExcept (obj.getObjValAs? Bool "kindMatch")
  let intentMatch ← IO.ofExcept (obj.getObjValAs? Bool "intentMatch")
  unless kindMatch && intentMatch do
    throw (IO.userError s!"precommitted installation intent mismatch for {kind}")
  let plannedStr ← IO.ofExcept (obj.getObjValAs? String "planned")
  let planned : PlannedPins ← IO.ofExcept ((Json.parse plannedStr).bind Lean.fromJson?)
  return some (hasApp == "t", some planned)

private def resumePrecommitted (source ledger managed : Tx) (kind : String) (raw : Json)
    (srcInfo ledInfo manInfo : DbIdentity × Nat) : IO PlannedPins := do
  let some (_, some p) ← readPrecommitted managed kind raw
    | throw (IO.userError s!"cannot continue {kind}: missing matching precommitted installation intent on managed")
  verifyPlannedIdentities p srcInfo ledInfo manInfo
  let srcPre ← readPrecommitted source kind raw
  let ledPre ← readPrecommitted ledger kind raw
  unless precommittedMatches p srcPre && precommittedMatches p ledPre do
    throw (IO.userError s!"cannot continue {kind}: conflicting or unrecorded partial schemas on source or ledger")
  requireLegacyPrecommitted kind p srcPre ledPre
  if srcPre.isNone then precommitIntent source kind raw p
  if ledPre.isNone then precommitIntent ledger kind raw p
  return p

private def ensureInstallationReceiptsTable (tx : Tx) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let sql := s!"
    CREATE TABLE IF NOT EXISTS {table}.installation_receipts (
      intent_hash text PRIMARY KEY,
      kind text NOT NULL,
      intent_json bytea NOT NULL,
      receipt_json text NOT NULL);
    {Hydra.Sql.Postgres.immutableTableTriggerSql table "retain_installation_receipts" "retain_installation_receipts" "installation_receipts" "immutable installation receipt" (ifMissing := true)}
    SELECT 'installed'"
  unless (← tx sql false) == "installed" do
    throw (IO.userError "unconfirmed installation_receipts installation")

private def recordInstallationReceipt (tx : Tx) (kind : String) (raw receipt : Json) : IO Unit := do
  ensureInstallationReceiptsTable tx
  let table := ResourceReservedPostgres.table
  let intentHex := Hydra.Sql.encodeBlob (canonicalIntentBytes kind raw)
  let kindHex := Hydra.Sql.encodeBlob kind.toUTF8
  let receiptHex := Hydra.Sql.encodeBlob receipt.compress.toUTF8
  let sql := s!"
    INSERT INTO {table}.installation_receipts (intent_hash, kind, intent_json, receipt_json)
    VALUES (encode(sha256(decode('{intentHex}', 'hex')), 'hex'),
      convert_from(decode('{kindHex}', 'hex'), 'UTF8'),
      decode('{intentHex}', 'hex'),
      convert_from(decode('{receiptHex}', 'hex'), 'UTF8'))
    ON CONFLICT (intent_hash) DO NOTHING;
    SELECT CASE WHEN EXISTS (
      SELECT 1 FROM {table}.installation_receipts
      WHERE intent_hash = encode(sha256(decode('{intentHex}', 'hex')), 'hex')
        AND kind = convert_from(decode('{kindHex}', 'hex'), 'UTF8')
        AND intent_json = decode('{intentHex}', 'hex')
        AND receipt_json = convert_from(decode('{receiptHex}', 'hex'), 'UTF8'))
    THEN 'recorded' ELSE 'conflict' END"
  unless (← tx sql false) == "recorded" do
    throw (IO.userError s!"conflicting installation receipt for {kind} intent")

private def readOnlyTx (role : String) (tx : Tx) : Tx := fun sql ro => do
  unless ro do throw (IO.userError s!"unexpected write to {role} during receipt recovery")
  tx sql true

private def inspectReadOnly (role : String) (tx : Tx) : IO (String × String × Bool) := do
  let result ← tx "SELECT json_build_object(
    'db', current_database(),
    'sysId', (SELECT system_identifier::text FROM pg_control_system()),
    'present', EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent'))" true
  let obj ← IO.ofExcept (Json.parse result)
  let db ← IO.ofExcept (obj.getObjValAs? String "db")
  let sysId ← IO.ofExcept (obj.getObjValAs? String "sysId")
  let present ← IO.ofExcept (obj.getObjValAs? Bool "present")
  unless present do
    throw (IO.userError s!"{role} database {toJson db} is missing Hydra schemas")
  return (db, sysId, present)

private def inspectIdentity (tx : Tx) : IO (DbIdentity × Nat) := do
  let result ← tx "SELECT json_build_object(
    'db', current_database(),
    'sysId', (SELECT system_identifier::text FROM pg_control_system()),
    'oid', (SELECT oid::bigint FROM pg_database WHERE datname = current_database()))" true
  let obj ← IO.ofExcept (Json.parse result)
  let db ← IO.ofExcept (obj.getObjValAs? String "db")
  let sysId ← IO.ofExcept (obj.getObjValAs? String "sysId")
  let oid ← IO.ofExcept (obj.getObjValAs? Nat "oid")
  return (⟨db, sysId⟩, oid)

private def verifyLiveJournal (c : Setup) (authority : Hydra.Evaluator.JournalAuthority.Id) : IO Unit := do
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨c.host, c.port.toUInt16, 5000⟩
  match ← ((Hydra.Evaluator.Grpc.readerAtAuthority endpoint authority).reader.readPage ⟨0, 0⟩ 0 1).toBaseIO with
  | .ok _ => pure ()
  | .error err =>
    throw (IO.userError s!"evaluator journal verification failed for {c.host}:{c.port}: {err}")

private def verifyRecoveredReceipt (psql : System.FilePath) (c : Setup) (savedReceipt : String)
    (verifyJournal : Bool := false) : IO Unit := do
  let receiptJson ← IO.ofExcept (Json.parse savedReceipt)
  let grouped := (receiptJson.getObjValAs? Bool "groupedManaged").toOption == some true
  let srcTx := readOnlyTx "source" (c.source.connection psql).transaction
  let ledTx := readOnlyTx "ledger" (c.ledger.connection psql).transaction
  let manTx := readOnlyTx "managed" (c.managed.connection psql).transaction
  let (srcDb, srcSys, _) ← inspectReadOnly "source" srcTx
  let (ledDb, ledSys, _) ← inspectReadOnly "ledger" ledTx
  let (manDb, manSys, _) ← inspectReadOnly "managed" manTx
  unless [(srcSys, srcDb), (ledSys, ledDb), (manSys, manDb)].allDistinct do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  let queueJson ← IO.ofExcept (receiptJson.getObjVal? "managedWarmQueue")
  let evalJson ← IO.ofExcept (queueJson.getObjVal? "evaluator")
  let destJson ← IO.ofExcept (queueJson.getObjVal? "destination")
  let evalJson := if grouped then evalJson
    else (evalJson.setObjVal! "registry" (toJson c.source)).setObjVal! "ledger" (toJson c.ledger)
  let destJson := if grouped then destJson
    else (destJson.setObjVal! "registry" (toJson c.managed)).setObjVal! "ledger" (toJson c.managed)
  let normalizedQueue := (queueJson.setObjVal! "evaluator" evalJson).setObjVal! "destination" destJson
  let scheduledCfg : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config ←
    IO.ofExcept (Lean.fromJson? normalizedQueue)
  unless scheduledCfg.evaluator.registry == c.source &&
      scheduledCfg.evaluator.ledger == c.ledger &&
      scheduledCfg.destination.registry == c.managed &&
      scheduledCfg.destination.ledger == c.managed do
    throw (IO.userError "recovered receipt database targets conflict with supplied config")
  let authority ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  let eHist ← scheduledCfg.evaluator.open psql #[(toJson (c.project, c.jobset)).compress] .ordinary
  let dHist ← scheduledCfg.destination.open psql #[] .managedWarm
  let eLed : NamedEvaluationMaterialization.Postgres.ManagedWarm.Ledger :=
    ⟨readOnlyTx "source" (fun sql _ => eHist.source sql), readOnlyTx "ledger" (fun sql _ => eHist.ledger sql), eHist.config⟩
  let dLed : NamedEvaluationMaterialization.Postgres.ManagedWarm.Ledger :=
    ⟨readOnlyTx "managed" (fun sql _ => dHist.source sql), readOnlyTx "managed" (fun sql _ => dHist.ledger sql), dHist.config⟩
  (PostgresAdmission.Identity.scope eLed.source eLed.writer eLed.config .ordinary).binding.verify
  (PostgresAdmission.Identity.scope dLed.source dLed.writer dLed.config .managedWarm).binding.verify
  if grouped then
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨eLed, dLed, ⟨scheduledCfg.wireHistory, scheduledCfg.scope⟩, scheduledCfg.rule⟩
    NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
    GroupEvaluationBudget.Postgres.verifySetupLane manTx scheduledCfg.wireHistory scheduledCfg.scope
      scheduledCfg.evaluationGroupBudget c.project c.jobset eLed.config.pin.identity
      eLed.config.origin.evaluation eLed.config.allocation
  else
    let #[placement] := scheduledCfg.rule.placements
      | throw (IO.userError "expected one placement in non-grouped recovered receipt")
    let route : Hydra.Agent.NamedAuthority.Route :=
      ⟨scheduledCfg.wireHistory, scheduledCfg.scope, placement.claimant⟩
    unless scheduledCfg.rule.authority == authority.val do
      throw (IO.userError "recovered receipt authority conflicts with supplied config")
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.Link :=
      ⟨eLed, dLed, route, scheduledCfg.rule⟩
    NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer link
  if verifyJournal then
    verifyLiveJournal c authority
  let expectBarrier := (receiptJson.getObjValAs? Bool "workerActivationBarrier").toOption == some true
  unless (← WarmPool.Postgres.Managed.hasActivationBarrier manTx) == expectBarrier do
    throw (IO.userError "recovered receipt workerActivationBarrier disagrees with database state")

private def lookupSavedReceipt (tx : Tx) (kind : String) (raw : Json) : IO (Option String) := do
  let table := ResourceReservedPostgres.table
  let intentHex := Hydra.Sql.encodeBlob (canonicalIntentBytes kind raw)
  let kindHex := Hydra.Sql.encodeBlob kind.toUTF8
  let existsReply ← tx s!"SELECT CASE WHEN to_regclass('{table}.installation_receipts') IS NULL THEN 'missing' ELSE 'present' END" true
  unless existsReply == "present" do return none
  let rowReply ← tx s!"
    SELECT COALESCE((
      SELECT json_build_object(
        'kindMatch', kind = convert_from(decode('{kindHex}', 'hex'), 'UTF8'),
        'intentMatch', intent_json = decode('{intentHex}', 'hex'),
        'receipt', receipt_json)::text
      FROM {table}.installation_receipts
      WHERE intent_hash = encode(sha256(decode('{intentHex}', 'hex')), 'hex')), 'missing')" true
  if rowReply == "missing" || rowReply.isEmpty then return none
  let row ← IO.ofExcept (Json.parse rowReply)
  let kindMatch ← IO.ofExcept (row.getObjValAs? Bool "kindMatch")
  let intentMatch ← IO.ofExcept (row.getObjValAs? Bool "intentMatch")
  unless kindMatch && intentMatch do
    throw (IO.userError s!"installation receipt mismatch for {kind} intent")
  return some (← IO.ofExcept (row.getObjValAs? String "receipt"))

private def recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool := false) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
  let tx := (c.managed.connection psql).transaction
  let table := ResourceReservedPostgres.table
  let existsReply ← tx s!"SELECT CASE WHEN to_regclass('{table}.installation_receipts') IS NULL THEN 'missing' ELSE 'present' END" true
  unless existsReply == "present" do
    throw (IO.userError s!"installation receipt table missing for {kind} recovery")
  let some savedReceipt ← lookupSavedReceipt tx kind raw
    | throw (IO.userError s!"no installation receipt recorded for {kind} intent")
  verifyRecoveredReceipt psql c savedReceipt verifyJournal
  IO.println savedReceipt

private def checkDistinctThree (srcTx ledTx manTx : Tx) :
    IO ((DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)) := do
  let srcInfo ← inspectIdentity srcTx
  let ledInfo ← inspectIdentity ledTx
  let manInfo ← inspectIdentity manTx
  unless [(srcInfo.1.sysId, srcInfo.1.db), (ledInfo.1.sysId, ledInfo.1.db), (manInfo.1.sysId, manInfo.1.db)].allDistinct do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  return (srcInfo, ledInfo, manInfo)

private def inspectInstallation (psql path : System.FilePath) (kind : String) (verifyJournal : Bool := false) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
  let srcTx := readOnlyTx "source" (c.source.connection psql).transaction
  let ledTx := readOnlyTx "ledger" (c.ledger.connection psql).transaction
  let manTx := readOnlyTx "managed" (c.managed.connection psql).transaction
  let (srcInfo, ledInfo, manInfo) ← checkDistinctThree srcTx ledTx manTx
  if let some savedReceipt ← lookupSavedReceipt manTx kind raw then
    verifyRecoveredReceipt psql c savedReceipt verifyJournal
    IO.println (Json.mkObj [
      ("status", Json.str "committed"),
      ("kind", Json.str kind),
      ("resumable", toJson false),
      ("receipt", ← IO.ofExcept (Json.parse savedReceipt))
    ]).compress
    return
  if kind == "setup" && c.issue.isSome && !(c.reserveWhileCold.getD false) &&
      (raw.getObjValAs? Bool "groupedManaged").toOption != some true then
    throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let srcPre ← readPrecommitted srcTx kind raw
  let ledPre ← readPrecommitted ledTx kind raw
  let manPre ← readPrecommitted manTx kind raw
  match manPre with
  | some (_, some planned) =>
    verifyPlannedIdentities planned srcInfo ledInfo manInfo
    unless precommittedMatches planned srcPre && precommittedMatches planned ledPre do
      throw (IO.userError s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind}")
    requireLegacyPrecommitted kind planned srcPre ledPre
    if verifyJournal then
      verifyLiveJournal c (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
    IO.println (Json.mkObj [
      ("status", Json.str "interrupted_precommit"),
      ("kind", Json.str kind),
      ("resumable", toJson true)
    ]).compress
  | some (_, none) =>
    throw (IO.userError s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind}")
  | none =>
    if srcPre.isSome || ledPre.isSome then
      throw (IO.userError s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind}")
    IO.println (Json.mkObj [
      ("status", Json.str "uninitialized"),
      ("kind", Json.str kind),
      ("resumable", toJson false)
    ]).compress

private def prepare (c : Setup) (raw : Json) (continuing : Bool := false) :
    IO (Tx → Tx → Tx → IO Json) := do
  let grouped ← IO.ofExcept (groupedSetup c raw)
  if let some budget := c.evaluationGroupBudget then
    unless grouped && c.invocationRange.isSome do
      throw (IO.userError "evaluationGroupBudget requires groupedManaged and a disjoint invocationRange")
    discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let (election, realLimits, evalLimits) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
      Hydra.Config.fieldD fields "scalerElection" false
  let policy ← mode c election grouped
  if continuing then
    if let .controlled (some _) := policy then
      throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let destLimits ← realizationLimits c realLimits grouped
  let offer ← validate c grouped destLimits
  let capacity ← evaluatorLimits c evalLimits
  let admission ← IO.ofExcept (RealizationEligibility.provisionManaged
    raw offer.worker offer.claimant offer.profile)
  let routes ← evaluatorRoutes c
  return fun source ledger managed => do
    let (srcInfo, ledInfo, manInfo) ← checkDistinctThree source ledger managed
    let planned ← if continuing then
        resumePrecommitted source ledger managed "setup" raw srcInfo ledInfo manInfo
      else do
        let databases ← [source, ledger, managed].mapM inspect
        unless (databases.map Prod.fst).allDistinct && databases.all (!·.2) do
          throw (IO.userError "expected three distinct fresh databases without Hydra schemas")
        let p : PlannedPins := {
          evalOrigin := OriginPair.ofOrigin (← freshOrigin)
          destOrigin := some (OriginPair.ofOrigin (← freshOrigin))
          wireHistory := some (Hydra.Sql.encodeBlob (← IO.getRandomBytes 32))
          scope := some (Hydra.Sql.encodeBlob (← IO.getRandomBytes 32))
          srcIdentity := some srcInfo.1
          ledIdentity := some ledInfo.1
          manIdentity := some manInfo.1
          srcOid := some srcInfo.2
          ledOid := some ledInfo.2
          manOid := some manInfo.2
          workerActivationBarrier := if grouped && c.workerActivationBarrier.getD false then some true else none }
        -- Write precommitted intent to managed FIRST, then source, then ledger.
        precommitIntent managed "setup" raw p
        precommitIntent source "setup" raw p
        precommitIntent ledger "setup" raw p
        pure p
    let some destOrigin := planned.destOrigin
      | throw (IO.userError "missing planned destination origin")
    let some wireHistory := planned.wireHistory
      | throw (IO.userError "missing planned wire history")
    let some scope := planned.scope
      | throw (IO.userError "missing planned scope")
    let alloc ← IO.ofExcept (c.invocationRange.mapM (·.assignment))
    let e ← installEvaluatorHistory source ledger c capacity alloc planned.evalOrigin continuing
    let claimants := c.rule.placements.map (·.claimant)
    let who := offer.claimant
    let table := ResourceReservedPostgres.table
    let fresh : WarmPool.Postgres.Config := ⟨"", wireHistory, "warm", destLimits, scope, claimants⟩
    let hasManagedPool ← if continuing then do
        pure ((← managed s!"SELECT to_regclass('{table}.pool') IS NOT NULL" true) == "t")
      else pure false
    let (fleet, term) ← if hasManagedPool then do
        let rawLin ← managed s!"SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton" true
        let f : WarmPool.Postgres.Config := { fresh with history := rawLin }
        pure (f, none)
      else match policy with
      | .elastic true wb => pure (← WarmPool.Postgres.Managed.Election.provisionWith managed fresh wb, none)
      | .elastic false _ => pure (← WarmPool.Postgres.Managed.provision managed fresh, none)
      | .controlled none => pure (← WarmPool.Postgres.Managed.Intake.provision managed fresh, none)
      | .controlled (some i) => do
        let (f, t) ← WarmPool.Postgres.Managed.Intake.Lease.provision managed fresh i.installation i.holder
        pure (f, some t)
    let pool ← WarmPool.Postgres.Managed.reopen managed fleet who
    let some destination := pool.store.lineage | throw (IO.userError "missing destination pin")
    let d : Config := ⟨destination, destOrigin.toOrigin, "warm", destLimits, #[], admission, none⟩
    installHistory managed managed d .managedWarm continuing
    let verify ← if grouped then do
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
      NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link (idempotent := continuing)
      if let some budget := c.evaluationGroupBudget then
        GroupEvaluationBudget.Postgres.setupProvision managed fleet.wireHistory fleet.scope budget
          c.project c.jobset e.pin.identity e.origin.evaluation alloc
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link)
    else do
      let hasReportPolicy ← if continuing then do
          pure ((← ledger s!"SELECT to_regclass('{table}.report_policy') IS NOT NULL" true) == "t")
        else pure false
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.Link :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, fleet.route who, c.rule⟩
      unless hasReportPolicy do
        NamedEvaluationMaterialization.Postgres.ManagedWarm.install link
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer link)
    let role := if grouped then HeldRound.Role.realization firstRealization lastRealization claimants
      else NamedRealizationConsumer.Postgres.ManagedWarm.role who
    let hasDestHeld ← if continuing then do
        pure ((← managed s!"SELECT to_regclass('{table}.held_cursor') IS NOT NULL" true) == "t")
      else pure false
    unless hasDestHeld do
      HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool destLimits #[role] .managedWarm
    let directoryId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    let hasDir ← if continuing then do
        pure ((← managed "SELECT to_regclass('hydra_executor_directory.roles') IS NOT NULL" true) == "t")
      else pure false
    unless hasDir do
      ExecutorDirectory.Postgres.provision managed directoryId
    verify
    finishEvaluatorProvision source ledger e routes continuing
    discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, destLimits, .managedWarm⟩ 1
    let directory ← ExecutorDirectory.Postgres.openWith managed directoryId
    let view ← directory.read
    for claimant in claimants do
      unless view.revision (.realization claimant) == 0 && (view.lookup (.realization claimant)).isNone do
        throw (IO.userError "expected an unregistered worker")
    match policy with
    | .elastic _ _ =>
      -- Leave the first scaler epoch to the controller.
      unless (← pool.store.held).isEmpty do throw (IO.userError "expected no holds")
      for claimant in claimants do
        unless (← WarmPool.Postgres.Managed.admitted managed fleet claimant).isNone do
          throw (IO.userError "expected a closed worker")
    | .controlled _ =>
      let owner ← match term with
        | none => WarmPool.Postgres.Managed.Intake.acquire managed fleet
        | some t => WarmPool.Postgres.Managed.Intake.Lease.acquire managed fleet t
      let demand ← owner.ledger.observe who
      unless !demand.charged && !demand.openForLaunch && (← owner.read who) == ⟨0, none⟩ do
        throw (IO.userError "expected a closed, suspended and uncharged worker")
    let (elastic, election, wb) := match policy with
      | .elastic el wb => (true, el, wb)
      | .controlled _ => (false, false, false)
    let receipt := setupResult c grouped fleet e d elastic election term wb
    recordInstallationReceipt managed "setup" raw receipt
    return receipt

private structure ExistingManaged where
  evaluationOrigin : String
  realizationOrigin : String
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  wireHistory : String
  scope : String
  deriving Lean.FromJson

private def attachGroup (psql path : System.FilePath) (continuing : Bool := false)
    (verifyJournal : Bool := false) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let (c, grouped, existing, evalLimits, election) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun c grouped existing election =>
        (c, grouped, existing, fields.get? "evaluationResourceLimits", election)) <$>
      Hydra.Config.Validate.ofExcept (Lean.fromJson? (α := Setup) raw) <*>
      Hydra.Config.fieldD fields "groupedManaged" false <*>
      Hydra.Config.field (α := ExistingManaged) fields "existingManaged" <*>
      Hydra.Config.fieldD fields "scalerElection" false
  unless grouped do throw (IO.userError "attach-group requires groupedManaged")
  if c.controlledIntake.getD false || c.controllerTerm.isSome || c.issue.isSome then
    throw (IO.userError "attach-group conflicts with controlled intake")
  let some pin := c.invocationRange
    | throw (IO.userError "attach-group requires a disjoint invocationRange")
  let alloc ← IO.ofExcept pin.assignment
  let destLimits := existing.resourceLimits.qsort (fun a b => a.name < b.name)
  ResourceReservedPostgres.validateLimits existing.pool destLimits
  let _ ← validate c true destLimits
  discard <| IO.ofExcept (NamedEvaluationMaterialization.PlacementSet.validate c.rule)
  unless 0 < c.rule.placements.size do throw (IO.userError "expected at least one grouped placement")
  let capacity ← evaluatorLimits c evalLimits
  let routes ← evaluatorRoutes c
  let tx (target : ServiceTarget) := (target.connection psql).transaction
  let (source, ledger, managed) := (tx c.source, tx c.ledger, tx c.managed)
  if let some budget := c.evaluationGroupBudget then
    discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let (srcInfo, ledInfo, manInfo) ← checkDistinctThree source ledger managed
  if !continuing then
    let hasPool ← GroupEvaluationBudget.Postgres.hasGroupPool managed
    match hasPool, c.evaluationGroupBudget with
    | false, none => pure ()
    | true, none => throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
    | false, some _ => throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
    | true, some _ => pure ()
  if continuing then
    if let some savedReceipt ← lookupSavedReceipt managed "attach-group" raw then
      verifyRecoveredReceipt psql c savedReceipt verifyJournal
      IO.println savedReceipt
      return
    if verifyJournal then
      verifyLiveJournal c (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
  let planned ← if continuing then
      resumePrecommitted source ledger managed "attach-group" raw srcInfo ledInfo manInfo
    else do
      let databases ← [source, ledger, managed].mapM inspect
      let validDatabases := (databases.map Prod.fst).allDistinct &&
        databases[0]?.any (!·.2) && databases[1]?.any (!·.2) && databases[2]?.any (·.2)
      unless validDatabases do
        throw (IO.userError "expected two fresh evaluator databases and one existing managed fleet database")
      let p : PlannedPins := {
        evalOrigin := OriginPair.ofOrigin (← freshOrigin)
        srcIdentity := some srcInfo.1
        ledIdentity := some ledInfo.1
        manIdentity := some manInfo.1
        srcOid := some srcInfo.2
        ledOid := some ledInfo.2
        manOid := some manInfo.2 }
      precommitIntent managed "attach-group" raw p
      precommitIntent source "attach-group" raw p
      precommitIntent ledger "attach-group" raw p
      pure p
  let claimants := c.rule.placements.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨existing.ledgerHistory, existing.wireHistory, existing.pool, destLimits, existing.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing grouped claimant")
  let pool ← WarmPool.Postgres.Managed.reopen managed fleet firstClaimant
  let some destPin := pool.store.lineage | throw (IO.userError "missing destination pin")
  let d : Config := ⟨destPin, ⟨existing.evaluationOrigin, existing.realizationOrigin⟩,
    existing.pool, destLimits, #[], none, none⟩
  (PostgresAdmission.Identity.scope managed managed d .managedWarm).binding.verify
  let role := HeldRound.Role.realization firstRealization lastRealization claimants
  discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, destLimits, .managedWarm⟩ 1
  let directoryId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
  discard <| (← ExecutorDirectory.Postgres.openWith managed directoryId).read
  let e ← installEvaluatorHistory source ledger c capacity (some alloc) planned.evalOrigin continuing
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
  NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link (idempotent := continuing)
  GroupEvaluationBudget.Postgres.attachEnroll managed fleet.wireHistory fleet.scope
    c.evaluationGroupBudget c.project c.jobset e.pin.identity e.origin.evaluation (some alloc)
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  finishEvaluatorProvision source ledger e routes continuing
  let hasBarrier ← WarmPool.Postgres.Managed.hasActivationBarrier managed
  if c.workerActivationBarrier.any (· != hasBarrier) then
    throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
  let receipt := setupResult c true fleet e d true election none hasBarrier
  recordInstallationReceipt managed "attach-group" raw receipt
  if verifyJournal then
    verifyRecoveredReceipt psql c receipt.compress true
  IO.println receipt.compress

private def runExpandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let cfg : NamedEvaluationMaterialization.Postgres.GroupExpansion.Config ←
    IO.ofExcept (Lean.fromJson? raw)
  let cfg := if allowNewResourceNames then { cfg with allowNewResourceNames := true } else cfg
  let updated ← NamedEvaluationMaterialization.Postgres.GroupExpansion.expandGroup psql cfg
    (fun lim r => NamedPlacement.validate lim r.storeDir r.originStore r.output r.placements)
  IO.println updated.compress

private def usage :=
  "usage: hydra-managed-warm-setup-postgres [--attach-group | (--recover-receipt | --recover-attach-receipt | --inspect-installation | --inspect-attach-installation | --continue-setup | --continue-attach-group) [--verify-journal]] CONFIG | --expand-group [--allow-new-resource-names] CONFIG"

private inductive SetupCommand where
  | setup (psql path : System.FilePath)
  | attachGroup (psql path : System.FilePath)
  | expandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool)
  | recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)
  | inspectInstallation (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)
  | continueSetup (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)

private def parseArgs : List String → Except String SetupCommand
  | [psql, "--attach-group", path] => .ok (.attachGroup psql path)
  | [psql, "--recover-receipt", path] => .ok (.recoverReceipt psql path "setup" false)
  | [psql, "--recover-receipt", path, "--verify-journal"] => .ok (.recoverReceipt psql path "setup" true)
  | [psql, "--recover-receipt", "--verify-journal", path] => .ok (.recoverReceipt psql path "setup" true)
  | [psql, "--recover-attach-receipt", path] => .ok (.recoverReceipt psql path "attach-group" false)
  | [psql, "--recover-attach-receipt", path, "--verify-journal"] => .ok (.recoverReceipt psql path "attach-group" true)
  | [psql, "--recover-attach-receipt", "--verify-journal", path] => .ok (.recoverReceipt psql path "attach-group" true)
  | [psql, "--inspect-installation", path] => .ok (.inspectInstallation psql path "setup" false)
  | [psql, "--inspect-installation", path, "--verify-journal"] => .ok (.inspectInstallation psql path "setup" true)
  | [psql, "--inspect-installation", "--verify-journal", path] => .ok (.inspectInstallation psql path "setup" true)
  | [psql, "--inspect-attach-installation", path] => .ok (.inspectInstallation psql path "attach-group" false)
  | [psql, "--inspect-attach-installation", path, "--verify-journal"] => .ok (.inspectInstallation psql path "attach-group" true)
  | [psql, "--inspect-attach-installation", "--verify-journal", path] => .ok (.inspectInstallation psql path "attach-group" true)
  | [psql, "--continue-setup", path] => .ok (.continueSetup psql path "setup" false)
  | [psql, "--continue-setup", path, "--verify-journal"] => .ok (.continueSetup psql path "setup" true)
  | [psql, "--continue-setup", "--verify-journal", path] => .ok (.continueSetup psql path "setup" true)
  | [psql, "--continue-attach-group", path] => .ok (.continueSetup psql path "attach-group" false)
  | [psql, "--continue-attach-group", path, "--verify-journal"] => .ok (.continueSetup psql path "attach-group" true)
  | [psql, "--continue-attach-group", "--verify-journal", path] => .ok (.continueSetup psql path "attach-group" true)
  | [psql, "--expand-group", "--allow-new-resource-names", path] => .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path, "--allow-new-resource-names"] => .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path] =>
    if path == "--allow-new-resource-names" then
      Hydra.Cli.failUsage usage
    else .ok (.expandGroup psql path false)
  | [psql, path] =>
    if path == "--attach-group" || path == "--expand-group" ||
        path == "--recover-receipt" || path == "--recover-attach-receipt" ||
        path == "--inspect-installation" || path == "--inspect-attach-installation" ||
        path == "--continue-setup" || path == "--continue-attach-group" ||
        path == "--verify-journal" || path == "--allow-new-resource-names" then
      Hydra.Cli.failUsage usage
    else .ok (.setup psql path)
  | _ => Hydra.Cli.failUsage usage

private def execute : SetupCommand → IO Unit
  | .attachGroup psql path => attachGroup psql path false false
  | .recoverReceipt psql path kind verifyJournal => recoverReceipt psql path kind verifyJournal
  | .inspectInstallation psql path kind verifyJournal => inspectInstallation psql path kind verifyJournal
  | .continueSetup psql path "attach-group" verifyJournal => attachGroup psql path true verifyJournal
  | .continueSetup psql path "setup" verifyJournal => do
    let raw ← Hydra.Cli.parseJsonFile path
    let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
    let tx := fun (target : ServiceTarget) => (target.connection psql).transaction
    discard <| checkDistinctThree (tx c.source) (tx c.ledger) (tx c.managed)
    if let some savedReceipt ← lookupSavedReceipt (tx c.managed) "setup" raw then
      verifyRecoveredReceipt psql c savedReceipt verifyJournal
      IO.println savedReceipt
      return
    let install ← prepare c raw true
    if verifyJournal then
      verifyLiveJournal c (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
    let pins ← install (tx c.source) (tx c.ledger) (tx c.managed)
    if verifyJournal then
      verifyRecoveredReceipt psql c pins.compress true
    IO.println pins.compress
  | .continueSetup .. => throw (IO.userError "unsupported continuation kind")
  | .expandGroup psql path allowNew => runExpandGroup psql path allowNew
  | .setup psql path => do
    let raw ← Hydra.Cli.parseJsonFile path
    let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
    let install ← prepare c raw false
    let tx := fun (target : ServiceTarget) => (target.connection psql).transaction
    let pins ← try
      install (tx c.source) (tx c.ledger) (tx c.managed)
    catch error =>
      report "source" (tx c.source)
      report "ledger" (tx c.ledger)
      report "managed" (tx c.managed)
      throw (IO.userError s!"Installation unconfirmed. Inspect all three databases before recovery. {error}")
    IO.println pins.compress

public def main : List String → IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs fun cmd =>
    try execute cmd finally Hydra.Sql.Postgres.closePool
