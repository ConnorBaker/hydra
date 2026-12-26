module

import HydraDirectoryPostgres.ExecutorDirectory
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraFoundationIo.ServiceCli
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
import HydraSqlApi.Batch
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
the same protected writer (or two fresh evaluator databases attached to one
existing managed fleet). Each database transaction commits separately.
An interruption requires inspection of all three before operator recovery. -/

open Lean (Json toJson)
open Hydra.Controller Hydra.Controller.DurableQueue Hydra.Completion
open PostgresAdmission.Identity RemoteEvaluationWork
open Hydra.Sql (ReadOnlyTx WriteTx)
open Hydra.Sql.Postgres (PgHex ServiceTarget)

private abbrev Tx := Hydra.Sql.Postgres.Transaction

private inductive InstallKind | setup | attachGroup deriving DecidableEq, Repr
private def InstallKind.label : InstallKind → String | .setup => "setup" | .attachGroup => "attach-group"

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

private structure ExistingManaged where
  evaluationOrigin : String
  realizationOrigin : String
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  wireHistory : String
  scope : String
  deriving Lean.FromJson

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private inductive ProvisionMode where
  | elastic (election : Bool) (workerBarrier : Bool := false)
  | controlled (issue : Option WarmPool.Postgres.Managed.Intake.Lease.Issue)

private inductive DestinationMode : InstallKind → Type where
  | fresh (policy : ProvisionMode) (admission : Option RegistrationAdmission.ManagedPolicy) : DestinationMode .setup
  | existing (existing : ExistingManaged) (election : Bool) : DestinationMode .attachGroup

private structure TripleReadOnly where
  source : ReadOnlyTx
  ledger : ReadOnlyTx
  managed : ReadOnlyTx

private def TripleReadOnly.ofTargets (psql : System.FilePath) (c : Setup) : TripleReadOnly :=
  ⟨(c.source.connection psql).readTx, (c.ledger.connection psql).readTx, (c.managed.connection psql).readTx⟩

private structure TripleWrite where
  sourceTx : Tx
  ledgerTx : Tx
  managedTx : Tx

private def TripleWrite.ofTargets (psql : System.FilePath) (c : Setup) : TripleWrite :=
  ⟨(c.source.connection psql).transaction, (c.ledger.connection psql).transaction, (c.managed.connection psql).transaction⟩
private def TripleWrite.toReadOnly (w : TripleWrite) : TripleReadOnly :=
  ⟨w.sourceTx.toReadOnly, w.ledgerTx.toReadOnly, w.managedTx.toReadOnly⟩
private def TripleWrite.source (w : TripleWrite) : WriteTx := w.sourceTx.toWrite
private def TripleWrite.ledger (w : TripleWrite) : WriteTx := w.ledgerTx.toWrite
private def TripleWrite.managed (w : TripleWrite) : WriteTx := w.managedTx.toWrite

private def setupRefusalStyle : NamedEvaluationMaterialization.Postgres.ScheduledConfig.RefusalStyle := {
  unsupportedKey := (s!"unsupported grouped setup field: {·}")
  incompatibleKey := (s!"incompatible grouped setup field: {·}")
}

-- Do not reinterpret a singleton registration policy or a previous receipt.
private def groupedSetup (c : Setup) (raw : Json) : Except String Bool := do
  let fields ← raw.getObj?
  let some value := fields.get? "groupedManaged" | return false
  unless ← Lean.fromJson? (α := Bool) value do return false
  let schema : Hydra.Config.SchemaObj NamedEvaluationMaterialization.Postgres.ScheduledConfig.GroupedModeFlags :=
    Hydra.Config.SchemaObj.allow #["source", "ledger", "managed", "project", "jobset", "host", "port",
      "evaluationPlacement", "evaluationResourceLimits", "realizationResourceLimits",
      "rule", "groupedManaged", "invocationRange", "evaluationGroupBudget"] *>
    NamedEvaluationMaterialization.Postgres.ScheduledConfig.groupedModeFlagsSchema setupRefusalStyle
  match schema.checkObj fields setupRefusalStyle.unsupportedKey (allowNull := true) with
  | .ok _ => pure ()
  | .error errs => throw (String.intercalate "; " errs.toList)
  for (key, expected) in [("source", toJson c.source), ("ledger", toJson c.ledger),
      ("managed", toJson c.managed), ("evaluationPlacement", toJson c.evaluationPlacement), ("rule", toJson c.rule)] do
    unless fields.get? key == some expected do throw s!"expected canonical {key}"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate c.rule
  unless 0 < c.rule.placements.size do throw "expected at least one grouped placement"
  return true

private def provisionMode (c : Setup) (election grouped : Bool) : IO ProvisionMode := do
  if c.controllerTerm.isSome then throw (IO.userError "fresh setup cannot accept an existing controllerTerm")
  let elastic := grouped || c.reserveWhileCold.getD false
  let workerBarrier := c.workerActivationBarrier.getD false
  if election && !elastic then throw (IO.userError "scalerElection requires reserveWhileCold")
  if workerBarrier && !(grouped && election) then
    throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  if elastic && c.issue.isSome then throw (IO.userError "issue conflicts with reserveWhileCold")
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
private def evaluatorLimits (c : Setup) (input : Option Json) : IO (Array ResourceReservation.Limit) := do
  let demand := c.evaluationPlacement.demand
  let some value := input | do
    unless demand == #[⟨"cpu", 1⟩] do throw (IO.userError "expected one CPU for the evaluator")
    return limits
  let configured ← decodeSortedLimits "evaluation" value "expected named evaluation resource limits"
  discard <| IO.ofExcept (ResourceReservation.Binding.encode ⟨"", demand⟩)
  unless demand.all (fun ch => configured.any (fun b => ch.name == b.name && ch.units ≤ b.maximum)) do
    throw (IO.userError "evaluation placement exceeds configured limits")
  return configured

-- A grouped fleet can declare per-worker or shared named limits so
-- independent workers can run concurrently. Single-worker and default setups
-- keep the one-CPU limit.
private def realizationLimits (c : Setup) (input : Option Json) (grouped : Bool) :
    IO (Array ResourceReservation.Limit) := do
  let one : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let some value := input | do
    unless c.rule.placements.all (·.demand == one) do throw (IO.userError "expected one CPU per worker")
    return limits
  unless grouped do throw (IO.userError "realizationResourceLimits requires groupedManaged")
  decodeSortedLimits "warm" value "expected named realization resource limits"

private def validate (c : Setup) (grouped : Bool) (destLimits : Array ResourceReservation.Limit) :
    IO NamedPlacement := do
  unless grouped || c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let some offer := c.rule.placements[0]? | throw (IO.userError "missing managed placement")
  let comp := fun (s : String) => !s.trimAscii.isEmpty && s != "." && s != ".." && !s.contains '/'
  unless comp c.project && comp c.jobset &&
      Hydra.Jobset.validJob c.rule.name && Hydra.Jobset.validOutput c.rule.output &&
      c.rule.originStore == "local" && c.rule.storeDir == "/nix/store" &&
      Hydra.Evaluator.Profiles.validKey c.rule.profile &&
      Hydra.Transport.Grpc.validClientHost c.host && 0 < c.port && c.port < UInt16.size &&
      c.rule.placements.all (fun p => p.targetStore == "local") do
    throw (IO.userError "expected one named job, evaluator route and local Nix stores")
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (NamedPlacement.validate destLimits c.rule.storeDir c.rule.originStore c.rule.output c.rule.placements)
  return offer

private def sqlText (s : String) : String := s!"pg_catalog.convert_from({(PgHex.ofUtf8 s).sqlBytea}, 'UTF8')"

-- Inspect the actual targets, including aliases in different service files.
private def inspectRo (tx : ReadOnlyTx) : IO (String × Bool) := do
  let result ← tx.query "SELECT json_build_array(current_database(),
    EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_')))
    WHERE NOT pg_is_in_recovery() AND current_setting('transaction_read_only') = 'on' AND current_setting('default_transaction_read_only') = 'off'"
  IO.ofExcept ((Json.parse result).bind Lean.fromJson?)

private def hasTableRo (tx : ReadOnlyTx) (rel : String) : IO Bool := do
  return (← tx.query s!"SELECT to_regclass('{rel}') IS NOT NULL") == "t"

private def hasGroupPoolRo (tx : ReadOnlyTx) : IO Bool := do
  match ← tx.query s!"SELECT to_regclass('{ResourceReservedPostgres.table}.group_evaluation_pool') IS NOT NULL" with
  | "t" => return true | "f" => return false
  | _ => throw (IO.userError "unconfirmed group evaluation pool check")

private def reportRo (role : String) (tx : ReadOnlyTx) : IO Unit := do
  try
    let (name, present) ← inspectRo tx
    IO.eprintln s!"{role} {toJson name}: {if present then "Hydra schemas present" else "no Hydra schemas observed"}"
  catch _ => IO.eprintln s!"{role}: unknown database state"

private def history (c : Config)
    (range : Option NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin := none) : Json :=
  let fields := Json.mkObj [("evaluationOrigin", toJson c.origin.evaluation),
    ("realizationOrigin", toJson c.origin.realization), ("ledgerHistory", toJson c.pin.identity),
    ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]
  let fields := match c.policy with | none => fields | some p => fields.setObjVal! "admissionPolicy" (toJson p)
  match range with | none => fields | some pin => fields.setObjVal! "invocationRange" (toJson pin)

private def installHistory (source writer : Tx) (c : Config)
    (mode : ResourceReservedPostgres.Mode) (idempotent : Bool := false) : IO Unit := do
  let hasTable (tx : Tx) (rel : String) : IO Bool :=
    if !idempotent then pure false else (· == "t") <$> tx s!"SELECT to_regclass('{rel}') IS NOT NULL" true
  unless ← hasTable source "hydra_jobset_run_registry.runs" do
    match c.allocation with
    | none => discard <| PostgresJobsetRunRegistry.openWith source
    | some a => discard <| PostgresJobsetRunRegistry.openAssigned source a
  unless ← hasTable source "hydra_realization_registration.bindings" do
    discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
  unless ← hasTable source "hydra_jobset_run_registry.queue_origin" do provisionSource source c
  unless ← hasTable writer s!"{ResourceReservedPostgres.table}.registration_cursor" do provisionLedger source writer c mode
  unless ← hasTable writer "hydra_grant_proposals.scopes" do provisionCaller source writer c mode
  unless ← hasTable writer s!"{ResourceReservedPostgres.table}.proposal_enrollment" do provisionEnrollment source writer c mode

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
    | none => pins | some policy => pins.setObjVal! "evaluationGroupBudget" (toJson policy)
  let result := Json.mkObj [("project", toJson c.project), ("jobset", toJson c.jobset),
    ("host", toJson c.host), ("port", toJson c.port), ("managedWarmQueue", pins)]
  if elastic then
    let g := if grouped then
        let g := result.setObjVal! "groupedManaged" true
        if c.reserveWhileCold.getD false then g.setObjVal! "reserveWhileCold" true else g
      else result.setObjVal! "reserveWhileCold" true
    let base := if election then g.setObjVal! "scalerElection" true else g
    if workerBarrier then base.setObjVal! "workerActivationBarrier" true else base
  else term.elim result (fun t => result.setObjVal! "controllerTerm" (toJson t))

private def evaluatorRoutes (c : Setup) : IO (Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) := do
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  return #[Endpoint.bound (Protected.grpc id c.evaluationPlacement.claimant ⟨c.host, c.port.toUInt16, 10000⟩)]

private partial def canonicalizeJson : Json → Json
  | .obj fields => Json.mkObj ((fields.toArray.qsort (·.1 < ·.1)).toList.map fun (k, v) => (k, canonicalizeJson v))
  | .arr items => Json.arr (items.map canonicalizeJson)
  | other => other

private def canonicalIntentBytes (kind : String) (raw : Json) : ByteArray :=
  (Json.mkObj [("kind", toJson kind), ("intent", canonicalizeJson raw)]).compress.toUTF8

private structure OriginPair where
  evaluation : String
  realization : String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

private def installEvaluatorHistory (source ledger : Tx) (c : Setup)
    (capacity : Array ResourceReservation.Limit) (alloc : Option JobsetRunRegistry.Assignment)
    (plannedOrigin : OriginPair) (idempotent : Bool := false) : IO Config := do
  let table := ResourceReservedPostgres.table
  let hasPool ← if idempotent then (· == "t") <$> ledger s!"SELECT to_regclass('{table}.pool') IS NOT NULL" true else pure false
  let pin ← if hasPool then do
      let raw ← ledger s!"SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton" true
      let binding := ResourceReservedPostgres.poolBinding "evaluation" (capacity.qsort (·.name < ·.name)) .ordinary
      let (_, guarded) := ResourceReservedPostgres.pinned ledger (ResourceReservedPostgres.bytes binding) raw false
      pure (⟨table, raw, discard (guarded "SELECT 1" true)⟩ : LedgerLineage)
    else do
      let evaluator ← ResourceReservedPostgres.openWith ledger "evaluation" capacity
      let some p := evaluator.authority.lineage | throw (IO.userError "missing evaluator pin")
      pure p
  let e : Config := ⟨pin, ⟨plannedOrigin.evaluation, plannedOrigin.realization⟩, "evaluation", capacity,
    #[(toJson (c.project, c.jobset)).compress], none, alloc⟩
  installHistory source ledger e .ordinary idempotent
  return e

private def finishEvaluatorProvision (source ledger : Tx) (e : Config)
    (routes : Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) (idempotent : Bool := false) : IO Unit := do
  let hasHeld ← if idempotent then
      (· == "t") <$> ledger s!"SELECT to_regclass('{ResourceReservedPostgres.table}.held_cursor') IS NOT NULL" true
    else pure false
  unless hasHeld do NamedEvaluationConsumer.Postgres.provision source ledger e routes
  discard <| HeldRound.Postgres.Cursor.openSource ledger
    ⟨NamedEvaluationConsumer.Postgres.role routes, e.pin, e.pool, e.limits, .ordinary⟩ 1

private structure DbIdentity where
  db : String
  sysId : String
  deriving DecidableEq, Lean.FromJson, Lean.ToJson

private structure DbPresenceRow extends DbIdentity where
  present : Bool
  deriving Lean.FromJson

private structure DbOidRow extends DbIdentity where
  oid : Nat
  deriving Lean.FromJson

private structure HashedLookupRow where
  kindMatch : Bool
  intentMatch : Bool
  payload : String
  deriving Lean.FromJson

private def recordHashedRecord (tx : WriteTx) (schema tableName payloadCol triggerName triggerMsg
    kind : String) (raw : Json) (payload conflictMsg : String) (createSchema : Bool := false) : IO Unit := do
  let (intentSql, kindSql, payloadSql, full) :=
    ((PgHex.ofBytes (canonicalIntentBytes kind raw)).sqlBytea, sqlText kind, sqlText payload, s!"{schema}.{tableName}")
  let schemaDdl := if createSchema then s!"CREATE SCHEMA IF NOT EXISTS {schema};\n" else ""
  let sql := s!"{schemaDdl}CREATE TABLE IF NOT EXISTS {full} (
      intent_hash text PRIMARY KEY, kind text NOT NULL, intent_json bytea NOT NULL, {payloadCol} text NOT NULL);
    {Hydra.Sql.Postgres.immutableTableTriggerSql schema triggerName triggerName tableName triggerMsg (ifMissing := true)}
    INSERT INTO {full} (intent_hash, kind, intent_json, {payloadCol})
    VALUES (encode(sha256({intentSql}), 'hex'), {kindSql}, {intentSql}, {payloadSql}) ON CONFLICT (intent_hash) DO NOTHING;
    SELECT CASE WHEN EXISTS (SELECT 1 FROM {full} WHERE intent_hash = encode(sha256({intentSql}), 'hex')
      AND kind = {kindSql} AND intent_json = {intentSql} AND {payloadCol} = {payloadSql})
    THEN 'recorded' ELSE 'conflict' END"
  unless (← tx.exec sql) == "recorded" do throw (IO.userError conflictMsg)

private def lookupHashedRecordRo (tx : ReadOnlyTx) (fullName payloadCol kind : String)
    (raw : Json) (mismatchMsg : String) : IO (Option String) := do
  let intentSql := (PgHex.ofBytes (canonicalIntentBytes kind raw)).sqlBytea
  let reply ← tx.query s!"SELECT COALESCE((SELECT json_build_object(
    'kindMatch', kind = {sqlText kind}, 'intentMatch', intent_json = {intentSql}, 'payload', {payloadCol})::text
    FROM {fullName} WHERE intent_hash = encode(sha256({intentSql}), 'hex')), 'missing')"
  if reply == "missing" || reply.isEmpty then return none
  let row : HashedLookupRow ← IO.ofExcept ((Json.parse reply).bind Lean.fromJson?)
  unless row.kindMatch && row.intentMatch do throw (IO.userError mismatchMsg)
  return some row.payload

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

private def verifyPlannedIdentities (planned : PlannedPins) (srcInfo ledInfo manInfo : DbIdentity × Nat) : IO Unit := do
  let checkOne (role : String) (expected : Option DbIdentity) (expOid : Option Nat) (actual : DbIdentity × Nat) : IO Unit := do
    if let some exp := expected then unless exp == actual.1 do
      throw (IO.userError s!"{role} database identity changed since precommit: expected {toJson exp.db} ({exp.sysId}), got {toJson actual.1.db} ({actual.1.sysId})")
    if let some eOid := expOid then unless eOid == actual.2 do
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

private def precommitIntent (tx : WriteTx) (kind : String) (raw : Json) (planned : PlannedPins) : IO Unit :=
  recordHashedRecord tx "hydra_installation_intent" "precommitted" "planned_pins"
    "retain_precommitted_intents" "immutable precommitted installation intent"
    kind raw (toJson planned).compress s!"conflicting precommitted installation intent for {kind}" (createSchema := true)

private def readPrecommittedRo (tx : ReadOnlyTx) (kind : InstallKind) (raw : Json)
    (allowExistingApp : Bool := false) : IO (Option (Bool × Option PlannedPins)) := do
  let hasApp := (← tx.query "SELECT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent')") == "t"
  unless ← hasTableRo tx "hydra_installation_intent.precommitted" do
    return if hasApp && !allowExistingApp then some (true, none) else none
  let some plannedRaw ← lookupHashedRecordRo tx "hydra_installation_intent.precommitted" "planned_pins" kind.label raw
      s!"precommitted installation intent mismatch for {kind.label}" | do
    if allowExistingApp then return none
    if (← tx.query "SELECT count(*) FROM hydra_installation_intent.precommitted") != "0" || hasApp then
      throw (IO.userError s!"foreign or conflicting precommitted installation intent for {kind.label}")
    return none
  return some (hasApp, some (← IO.ofExcept ((Json.parse plannedRaw).bind Lean.fromJson?)))

private def verifyPrecommittedRo (ro : TripleReadOnly) (kind : InstallKind) (raw : Json)
    (srcInfo ledInfo manInfo : DbIdentity × Nat) :
    IO (PlannedPins × Option (Bool × Option PlannedPins) × Option (Bool × Option PlannedPins)) := do
  let some (_, some p) ← readPrecommittedRo ro.managed kind raw (allowExistingApp := kind == .attachGroup)
    | throw (IO.userError s!"cannot continue {kind.label}: missing matching precommitted installation intent on managed")
  verifyPlannedIdentities p srcInfo ledInfo manInfo
  let (srcPre, ledPre) := (← readPrecommittedRo ro.source kind raw, ← readPrecommittedRo ro.ledger kind raw)
  unless precommittedMatches p srcPre && precommittedMatches p ledPre do
    throw (IO.userError s!"cannot continue {kind.label}: conflicting or unrecorded partial schemas on source or ledger")
  requireLegacyPrecommitted kind.label p srcPre ledPre
  return (p, srcPre, ledPre)

private def resumePrecommitted (w : TripleWrite) (kind : InstallKind) (raw : Json)
    (srcInfo ledInfo manInfo : DbIdentity × Nat) : IO PlannedPins := do
  let (p, srcPre, ledPre) ← verifyPrecommittedRo w.toReadOnly kind raw srcInfo ledInfo manInfo
  if srcPre.isNone then precommitIntent w.source kind.label raw p
  if ledPre.isNone then precommitIntent w.ledger kind.label raw p
  return p

private def recordInstallationReceipt (tx : WriteTx) (kind : String) (raw receipt : Json) : IO Unit :=
  recordHashedRecord tx ResourceReservedPostgres.table "installation_receipts" "receipt_json"
    "retain_installation_receipts" "immutable installation receipt"
    kind raw receipt.compress s!"conflicting installation receipt for {kind} intent"

private def queryDbRowRo {α : Type} [Lean.FromJson α] (tx : ReadOnlyTx) (extraCol : String) : IO α := do
  let raw ← tx.query s!"SELECT json_build_object(
    'db', current_database(),
    'sysId', (SELECT system_identifier::text FROM pg_control_system()),
    {extraCol})"
  IO.ofExcept ((Json.parse raw).bind Lean.fromJson?)

private def inspectPresentRo (role : String) (tx : ReadOnlyTx) : IO DbIdentity := do
  let row : DbPresenceRow ← queryDbRowRo tx
    "'present', EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent')"
  unless row.present do throw (IO.userError s!"{role} database {toJson row.db} is missing Hydra schemas")
  return row.toDbIdentity

private def inspectIdentityRo (tx : ReadOnlyTx) : IO (DbIdentity × Nat) := do
  let row : DbOidRow ← queryDbRowRo tx
    "'oid', (SELECT oid::bigint FROM pg_database WHERE datname = current_database())"
  return (row.toDbIdentity, row.oid)

private def distinctIdentities (s l m : DbIdentity × Nat) : Bool :=
  [(s.1.sysId, s.1.db), (l.1.sysId, l.1.db), (m.1.sysId, m.1.db)].allDistinct

private def checkDistinctThreeRo (ro : TripleReadOnly) : IO ((DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)) := do
  let (s, l, m) := (← inspectIdentityRo ro.source, ← inspectIdentityRo ro.ledger, ← inspectIdentityRo ro.managed)
  unless distinctIdentities s l m do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  return (s, l, m)

private def strictBoolFlag (json : Json) (key : String) : IO Bool :=
  IO.ofExcept <| Hydra.Config.decodeObj json fun f => Hydra.Config.fieldD f key false

private def verifyLiveJournal (c : Setup) (authority : Hydra.Evaluator.JournalAuthority.Id) : IO Unit := do
  let endpoint : Hydra.Evaluator.Grpc.Endpoint := ⟨c.host, c.port.toUInt16, 5000⟩
  match ← ((Hydra.Evaluator.Grpc.readerAtAuthority endpoint authority).reader.readPage ⟨0, 0⟩ 0 1).toBaseIO with
  | .ok _ => pure ()
  | .error err => throw (IO.userError s!"evaluator journal verification failed for {c.host}:{c.port}: {err}")

private def verifyRecoveredReceiptRo (psql : System.FilePath) (ro : TripleReadOnly) (c : Setup)
    (savedReceipt : String) (verifyJournal : Bool := false) : IO Unit := do
  let receiptJson ← IO.ofExcept (Json.parse savedReceipt)
  let (grouped, expectBarrier) ← IO.ofExcept <| Hydra.Config.decodeObj receiptJson fun f =>
    Prod.mk <$> Hydra.Config.fieldD f "groupedManaged" false <*>
      Hydra.Config.fieldD f "workerActivationBarrier" false
  let (srcId, ledId, manId) := (← inspectPresentRo "source" ro.source, ← inspectPresentRo "ledger" ro.ledger, ← inspectPresentRo "managed" ro.managed)
  unless [(srcId.sysId, srcId.db), (ledId.sysId, ledId.db), (manId.sysId, manId.db)].allDistinct do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  let queueJson ← IO.ofExcept (receiptJson.getObjVal? "managedWarmQueue")
  let evalJson ← IO.ofExcept (queueJson.getObjVal? "evaluator")
  let destJson ← IO.ofExcept (queueJson.getObjVal? "destination")
  let evalJson := if grouped then evalJson else (evalJson.setObjVal! "registry" (toJson c.source)).setObjVal! "ledger" (toJson c.ledger)
  let destJson := if grouped then destJson else (destJson.setObjVal! "registry" (toJson c.managed)).setObjVal! "ledger" (toJson c.managed)
  let normalizedQueue := (queueJson.setObjVal! "evaluator" evalJson).setObjVal! "destination" destJson
  let scheduledCfg : NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config ← IO.ofExcept (Lean.fromJson? normalizedQueue)
  if grouped then
    let qSchema := NamedEvaluationMaterialization.Postgres.ScheduledConfig.Config.groupedSchema
      setupRefusalStyle (expected? := some scheduledCfg) (allowNull := false)
    discard <| IO.ofExcept (qSchema.decode normalizedQueue setupRefusalStyle.unsupportedKey (allowNull := false))
  unless scheduledCfg.evaluator.registry == c.source && scheduledCfg.evaluator.ledger == c.ledger &&
      scheduledCfg.destination.registry == c.managed && scheduledCfg.destination.ledger == c.managed do
    throw (IO.userError "recovered receipt database targets conflict with supplied config")
  let authority ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  let eHist ← scheduledCfg.evaluator.open psql #[(toJson (c.project, c.jobset)).compress] .ordinary
  let dHist ← scheduledCfg.destination.open psql #[] .managedWarm
  let eLed : NamedEvaluationMaterialization.Postgres.ManagedWarm.Ledger :=
    ⟨(ReadOnlyTx.ofReader eHist.source).asTransaction "source", (ReadOnlyTx.ofReader eHist.ledger).asTransaction "ledger", eHist.config⟩
  let dLed : NamedEvaluationMaterialization.Postgres.ManagedWarm.Ledger :=
    ⟨(ReadOnlyTx.ofReader dHist.source).asTransaction "managed", (ReadOnlyTx.ofReader dHist.ledger).asTransaction "managed", dHist.config⟩
  (PostgresAdmission.Identity.scope eLed.source eLed.writer eLed.config .ordinary).binding.verify
  (PostgresAdmission.Identity.scope dLed.source dLed.writer dLed.config .managedWarm).binding.verify
  if grouped then
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨eLed, dLed, ⟨scheduledCfg.wireHistory, scheduledCfg.scope⟩, scheduledCfg.rule⟩
    NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
    GroupEvaluationBudget.Postgres.verifySetupLane (ro.managed.asTransaction "managed") scheduledCfg.wireHistory
      scheduledCfg.scope scheduledCfg.evaluationGroupBudget c.project c.jobset eLed.config.pin.identity
      eLed.config.origin.evaluation eLed.config.allocation
  else
    let #[placement] := scheduledCfg.rule.placements | throw (IO.userError "expected one placement in non-grouped recovered receipt")
    unless scheduledCfg.rule.authority == authority.val do throw (IO.userError "recovered receipt authority conflicts with supplied config")
    NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer
      ⟨eLed, dLed, ⟨scheduledCfg.wireHistory, scheduledCfg.scope, placement.claimant⟩, scheduledCfg.rule⟩
  if verifyJournal then verifyLiveJournal c authority
  unless (← WarmPool.Postgres.Managed.hasActivationBarrierRo ro.managed) == expectBarrier do
    throw (IO.userError "recovered receipt workerActivationBarrier disagrees with database state")

private def lookupSavedReceiptRo (tx : ReadOnlyTx) (kind : String) (raw : Json) : IO (Option String) := do
  let full := s!"{ResourceReservedPostgres.table}.installation_receipts"
  unless ← hasTableRo tx full do return none
  lookupHashedRecordRo tx full "receipt_json" kind raw s!"installation receipt mismatch for {kind} intent"

private def checkAttachBarrierRo (ro : TripleReadOnly) (c : Setup) (election : Bool) : IO Bool := do
  let hasBarrier ← WarmPool.Postgres.Managed.hasActivationBarrierRo ro.managed
  if c.workerActivationBarrier.any (· != hasBarrier) then
    throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
  let effectiveBarrier := c.workerActivationBarrier.getD hasBarrier
  if effectiveBarrier && !election then
    throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  return effectiveBarrier

private def loadSetup (path : System.FilePath) : IO (Json × Setup) := do
  let raw ← Hydra.Cli.parseJsonFile path
  return (raw, ← IO.ofExcept (Lean.fromJson? raw))

private def recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool := false) : IO Unit := do
  let (raw, c) ← loadSetup path
  let ro := TripleReadOnly.ofTargets psql c
  unless ← hasTableRo ro.managed s!"{ResourceReservedPostgres.table}.installation_receipts" do
    throw (IO.userError s!"installation receipt table missing for {kind} recovery")
  let some savedReceipt ← lookupSavedReceiptRo ro.managed kind raw
    | throw (IO.userError s!"no installation receipt recorded for {kind} intent")
  verifyRecoveredReceiptRo psql ro c savedReceipt verifyJournal
  IO.println savedReceipt

private def inspectInstallation (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool := false) : IO Unit := do
  let (raw, c) ← loadSetup path
  let ro := TripleReadOnly.ofTargets psql c
  let (srcInfo, ledInfo, manInfo) ← checkDistinctThreeRo ro
  if let some savedReceipt ← lookupSavedReceiptRo ro.managed kind.label raw then
    verifyRecoveredReceiptRo psql ro c savedReceipt verifyJournal
    IO.println (Json.mkObj [("status", Json.str "committed"), ("kind", Json.str kind.label),
      ("resumable", toJson false), ("receipt", ← IO.ofExcept (Json.parse savedReceipt))]).compress
    return
  if kind == .attachGroup then
    discard <| checkAttachBarrierRo ro c (← strictBoolFlag raw "scalerElection")
  if kind == .setup && c.issue.isSome && !(c.reserveWhileCold.getD false) && !(← strictBoolFlag raw "groupedManaged") then
    throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let (srcPre, ledPre) := (← readPrecommittedRo ro.source kind raw, ← readPrecommittedRo ro.ledger kind raw)
  let foreignMsg := s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind.label}"
  match ← readPrecommittedRo ro.managed kind raw (allowExistingApp := kind == .attachGroup) with
  | some (_, some planned) =>
    verifyPlannedIdentities planned srcInfo ledInfo manInfo
    unless precommittedMatches planned srcPre && precommittedMatches planned ledPre do throw (IO.userError foreignMsg)
    requireLegacyPrecommitted kind.label planned srcPre ledPre
    if verifyJournal then verifyLiveJournal c (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
    IO.println (Json.mkObj [("status", Json.str "interrupted_precommit"), ("kind", Json.str kind.label), ("resumable", toJson true)]).compress
  | some (_, none) => throw (IO.userError foreignMsg)
  | none =>
    if srcPre.isSome || ledPre.isSome then throw (IO.userError foreignMsg)
    IO.println (Json.mkObj [("status", Json.str "uninitialized"), ("kind", Json.str kind.label), ("resumable", toJson false)]).compress

private structure PreflightedInstall (kind : InstallKind) where
  config : Setup
  raw : Json
  continuing : Bool
  verifyJournal : Bool
  grouped : Bool
  destLimits : Array ResourceReservation.Limit
  offer : NamedPlacement
  capacity : Array ResourceReservation.Limit
  routes : Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)
  alloc : Option JobsetRunRegistry.Assignment
  destination : DestinationMode kind
  identities : (DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)
  savedReceipt? : Option String
  workerBarrier : Bool

private def reopenExistingManaged (manTx : Tx) (c : Setup) (existing : ExistingManaged)
    (destLimits : Array ResourceReservation.Limit) :
    IO (WarmPool.Postgres.Config × Config × HeldRound.Role) := do
  let claimants := c.rule.placements.map (·.claimant)
  let fleet : WarmPool.Postgres.Config :=
    ⟨existing.ledgerHistory, existing.wireHistory, existing.pool, destLimits, existing.scope, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing grouped claimant")
  let pool ← WarmPool.Postgres.Managed.reopen manTx fleet firstClaimant
  let some destPin := pool.store.lineage | throw (IO.userError "missing destination pin")
  let d : Config := ⟨destPin, ⟨existing.evaluationOrigin, existing.realizationOrigin⟩, existing.pool, destLimits, #[], none, none⟩
  (PostgresAdmission.Identity.scope manTx manTx d .managedWarm).binding.verify
  let role := HeldRound.Role.realization firstRealization lastRealization claimants
  discard <| HeldRound.Postgres.Cursor.openSource manTx ⟨role, d.pin, d.pool, destLimits, .managedWarm⟩ 1
  return (fleet, d, role)

private def verifyAttachExistingRo (ro : TripleReadOnly) (c : Setup)
    (existing : ExistingManaged) (destLimits : Array ResourceReservation.Limit) : IO Unit := do
  let (fleet, _, _) ← reopenExistingManaged (ro.managed.asTransaction "managed") c existing destLimits
  let pred ← IO.ofExcept (ExecutorDirectory.Postgres.pinMatchSql ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩)
  unless (← ro.managed.query s!"SELECT EXISTS (SELECT 1 FROM hydra_executor_directory.pin WHERE {pred})") == "t" do
    throw (IO.userError "Wrong executor directory history or activation")

/-- Read-only preflight phase: receives ONLY `TripleReadOnly`, so no write handle
exists in scope. Validates database identities, saved receipts, precommitted
intents, group budget pool compatibility, activation barrier compatibility, and
optional live evaluator journal reachability before any write executes. -/
private def preflightDb {kind : InstallKind} (psql : System.FilePath) (ro : TripleReadOnly)
    (c : Setup) (raw : Json) (continuing verifyJournal grouped : Bool)
    (destLimits : Array ResourceReservation.Limit) (offer : NamedPlacement)
    (capacity : Array ResourceReservation.Limit) (routes : Array (Endpoint Hydra.Evaluator.Grpc.Start.Error))
    (alloc : Option JobsetRunRegistry.Assignment) (destination : DestinationMode kind) : IO (PreflightedInstall kind) := do
  let (srcInfo, ledInfo, manInfo) := (← inspectIdentityRo ro.source, ← inspectIdentityRo ro.ledger, ← inspectIdentityRo ro.managed)
  let distinct := distinctIdentities srcInfo ledInfo manInfo
  if continuing || kind == .attachGroup then
    unless distinct do throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  if continuing then
    if let some savedReceipt ← lookupSavedReceiptRo ro.managed kind.label raw then
      verifyRecoveredReceiptRo psql ro c savedReceipt verifyJournal
      return ⟨c, raw, continuing, verifyJournal, grouped, destLimits, offer, capacity, routes, alloc,
        destination, (srcInfo, ledInfo, manInfo), some savedReceipt, false⟩
  if verifyJournal then verifyLiveJournal c (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
  let workerBarrier ← match kind, destination with
  | .setup, .fresh policy _ =>
    let wb := match policy with | .elastic _ b => b | .controlled _ => false
    if continuing then
      let (planned, _, _) ← verifyPrecommittedRo ro kind raw srcInfo ledInfo manInfo
      unless planned.workerActivationBarrier.getD false == wb do
        throw (IO.userError "workerActivationBarrier mismatch with precommitted setup intent")
      if ← hasTableRo ro.managed s!"{ResourceReservedPostgres.table}.pool" then
        unless (← WarmPool.Postgres.Managed.hasActivationBarrierRo ro.managed) == wb do
          throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
    else
      let databases ← [ro.source, ro.ledger, ro.managed].mapM inspectRo
      unless distinct && (databases.map Prod.fst).allDistinct && databases.all (!·.2) do
        throw (IO.userError "expected three distinct fresh databases without Hydra schemas")
    pure wb
  | .attachGroup, .existing existing election =>
    match ← hasGroupPoolRo ro.managed, c.evaluationGroupBudget with
    | false, none | true, some _ => pure ()
    | true, none => throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
    | false, some _ => throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
    let effectiveBarrier ← checkAttachBarrierRo ro c election
    if continuing then discard <| verifyPrecommittedRo ro kind raw srcInfo ledInfo manInfo
    else
      let databases ← [ro.source, ro.ledger, ro.managed].mapM inspectRo
      unless (databases.map Prod.fst).allDistinct &&
          databases[0]?.any (!·.2) && databases[1]?.any (!·.2) && databases[2]?.any (·.2) do
        throw (IO.userError "expected two fresh evaluator databases and one existing managed fleet database")
    verifyAttachExistingRo ro c existing destLimits
    pure effectiveBarrier
  return ⟨c, raw, continuing, verifyJournal, grouped, destLimits, offer, capacity, routes, alloc,
    destination, (srcInfo, ledInfo, manInfo), none, workerBarrier⟩

private def applyInstall {kind : InstallKind} (psql : System.FilePath) (w : TripleWrite)
    (pf : PreflightedInstall kind) : IO Json := do
  if let some savedReceipt := pf.savedReceipt? then return ← IO.ofExcept (Json.parse savedReceipt)
  let c := pf.config
  let (srcInfo, ledInfo, manInfo) := pf.identities
  let planned ← if pf.continuing then resumePrecommitted w kind pf.raw srcInfo ledInfo manInfo else do
    let evalOrigin ← freshOrigin
    let base : PlannedPins := {
      evalOrigin := ⟨evalOrigin.evaluation, evalOrigin.realization⟩
      srcIdentity := some srcInfo.1, ledIdentity := some ledInfo.1, manIdentity := some manInfo.1
      srcOid := some srcInfo.2, ledOid := some ledInfo.2, manOid := some manInfo.2 }
    let p : PlannedPins ← match kind with
      | .setup =>
        let destOrigin ← freshOrigin
        pure { base with
          destOrigin := some ⟨destOrigin.evaluation, destOrigin.realization⟩
          wireHistory := some (Hydra.Sql.encodeBlob (← IO.getRandomBytes 32))
          scope := some (Hydra.Sql.encodeBlob (← IO.getRandomBytes 32))
          workerActivationBarrier := if pf.grouped && pf.workerBarrier then some true else none }
      | .attachGroup => pure base
    precommitIntent w.managed kind.label pf.raw p
    precommitIntent w.source kind.label pf.raw p
    precommitIntent w.ledger kind.label pf.raw p
    pure p
  let (source, ledger, managed) := (w.sourceTx, w.ledgerTx, w.managedTx)
  let claimants := c.rule.placements.map (·.claimant)
  let table := ResourceReservedPostgres.table
  let receipt ← match kind, pf.destination with
  | .setup, .fresh policy admission =>
    let some destOrigin := planned.destOrigin | throw (IO.userError "missing planned destination origin")
    let some wireHistory := planned.wireHistory | throw (IO.userError "missing planned wire history")
    let some scope := planned.scope | throw (IO.userError "missing planned scope")
    let e ← installEvaluatorHistory source ledger c pf.capacity pf.alloc planned.evalOrigin pf.continuing
    let who := pf.offer.claimant
    let fresh : WarmPool.Postgres.Config := ⟨"", wireHistory, "warm", pf.destLimits, scope, claimants⟩
    let hasPool ← if pf.continuing then hasTableRo w.toReadOnly.managed s!"{table}.pool" else pure false
    let (fleet, term) ← if hasPool then do
        let rawLin ← managed s!"SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton" true
        pure ({ fresh with history := rawLin }, none)
      else match policy with
      | .elastic true wb => pure (← WarmPool.Postgres.Managed.Election.provisionWith managed fresh wb, none)
      | .elastic false _ => pure (← WarmPool.Postgres.Managed.provision managed fresh, none)
      | .controlled none => pure (← WarmPool.Postgres.Managed.Intake.provision managed fresh, none)
      | .controlled (some i) => do
        let (f, t) ← WarmPool.Postgres.Managed.Intake.Lease.provision managed fresh i.installation i.holder
        pure (f, some t)
    let pool ← WarmPool.Postgres.Managed.reopen managed fleet who
    let some destination := pool.store.lineage | throw (IO.userError "missing destination pin")
    let d : Config := ⟨destination, ⟨destOrigin.evaluation, destOrigin.realization⟩, "warm", pf.destLimits, #[], admission, none⟩
    installHistory managed managed d .managedWarm pf.continuing
    let verify ← if pf.grouped then do
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
      NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link (idempotent := pf.continuing)
      if let some budget := c.evaluationGroupBudget then
        GroupEvaluationBudget.Postgres.setupProvision managed fleet.wireHistory fleet.scope budget
          c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link)
    else do
      let hasReport ← if pf.continuing then hasTableRo w.toReadOnly.ledger s!"{table}.report_policy" else pure false
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.Link :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, fleet.route who, c.rule⟩
      unless hasReport do NamedEvaluationMaterialization.Postgres.ManagedWarm.install link
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer link)
    let role := if pf.grouped then HeldRound.Role.realization firstRealization lastRealization claimants
      else NamedRealizationConsumer.Postgres.ManagedWarm.role who
    unless pf.continuing && (← hasTableRo w.toReadOnly.managed s!"{table}.held_cursor") do
      HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool pf.destLimits #[role] .managedWarm
    let dirId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    unless pf.continuing && (← hasTableRo w.toReadOnly.managed "hydra_executor_directory.roles") do
      ExecutorDirectory.Postgres.provision managed dirId
    verify
    finishEvaluatorProvision source ledger e pf.routes pf.continuing
    discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, pf.destLimits, .managedWarm⟩ 1
    let view ← (← ExecutorDirectory.Postgres.openWith managed dirId).read
    for cl in claimants do
      unless view.revision (.realization cl) == 0 && (view.lookup (.realization cl)).isNone do
        throw (IO.userError "expected an unregistered worker")
    match policy with
    | .elastic _ _ =>
      unless (← pool.store.held).isEmpty do throw (IO.userError "expected no holds")
      for cl in claimants do
        unless (← WarmPool.Postgres.Managed.admitted managed fleet cl).isNone do
          throw (IO.userError "expected a closed worker")
    | .controlled _ =>
      let owner ← match term with
        | none => WarmPool.Postgres.Managed.Intake.acquire managed fleet
        | some t => WarmPool.Postgres.Managed.Intake.Lease.acquire managed fleet t
      let demand ← owner.ledger.observe who
      unless !demand.charged && !demand.openForLaunch && (← owner.read who) == ⟨0, none⟩ do
        throw (IO.userError "expected a closed, suspended and uncharged worker")
    let (elastic, election, wb) := match policy with
      | .elastic el wb => (true, el, wb) | .controlled _ => (false, false, false)
    pure (setupResult c pf.grouped fleet e d elastic election term wb)
  | .attachGroup, .existing existing election =>
    let (fleet, d, _) ← reopenExistingManaged managed c existing pf.destLimits
    discard <| (← ExecutorDirectory.Postgres.openWith managed ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩).read
    let e ← installEvaluatorHistory source ledger c pf.capacity pf.alloc planned.evalOrigin pf.continuing
    let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
      ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
    NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link (idempotent := pf.continuing)
    GroupEvaluationBudget.Postgres.attachEnroll managed fleet.wireHistory fleet.scope
      c.evaluationGroupBudget c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
    NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
    finishEvaluatorProvision source ledger e pf.routes pf.continuing
    let hasBarrier ← WarmPool.Postgres.Managed.hasActivationBarrierRo w.toReadOnly.managed
    unless hasBarrier == pf.workerBarrier do
      throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
    pure (setupResult c true fleet e d true election none hasBarrier)
  recordInstallationReceipt w.managed kind.label pf.raw receipt
  if pf.verifyJournal then verifyRecoveredReceiptRo psql w.toReadOnly c receipt.compress true
  return receipt

private def runFreshSetup (psql : System.FilePath) (c : Setup) (raw : Json) (continuing verifyJournal : Bool) : IO Json := do
  let grouped ← IO.ofExcept (groupedSetup c raw)
  if let some budget := c.evaluationGroupBudget then
    unless grouped && c.invocationRange.isSome do
      throw (IO.userError "evaluationGroupBudget requires groupedManaged and a disjoint invocationRange")
    discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let (election, realLimits, evalLimits) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
      Hydra.Config.fieldD fields "scalerElection" false
  let policy ← provisionMode c election grouped
  if continuing then
    if let .controlled (some _) := policy then
      throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let destLimits ← realizationLimits c realLimits grouped
  let offer ← validate c grouped destLimits
  let capacity ← evaluatorLimits c evalLimits
  let admission ← IO.ofExcept (RealizationEligibility.provisionManaged raw offer.worker offer.claimant offer.profile)
  let routes ← evaluatorRoutes c
  let alloc ← IO.ofExcept (c.invocationRange.mapM (·.assignment))
  let ro := TripleReadOnly.ofTargets psql c
  let run := do
    let pf ← preflightDb (kind := .setup) psql ro c raw continuing verifyJournal grouped
      destLimits offer capacity routes alloc (.fresh policy admission)
    applyInstall psql (TripleWrite.ofTargets psql c) pf
  if continuing then run else
    try run catch error =>
      reportRo "source" ro.source; reportRo "ledger" ro.ledger; reportRo "managed" ro.managed
      throw (IO.userError s!"Installation unconfirmed. Inspect all three databases before recovery. {error}")

private def runAttachGroup (psql path : System.FilePath) (continuing verifyJournal : Bool) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let (c, grouped, existing, evalLimits, election) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun _ c g ex el => (c, g, ex, fields.get? "evaluationResourceLimits", el)) <$>
      (match fields.get? "workerActivationBarrier" with
       | some .null => .fail (setupRefusalStyle.unsupportedKey "workerActivationBarrier")
       | _ => .ok ()) <*>
      Hydra.Config.Validate.ofExcept (Lean.fromJson? (α := Setup) raw) <*>
      Hydra.Config.fieldD fields "groupedManaged" false <*>
      Hydra.Config.field (α := ExistingManaged) fields "existingManaged" <*>
      Hydra.Config.fieldD fields "scalerElection" false
  unless grouped do throw (IO.userError "attach-group requires groupedManaged")
  if c.controlledIntake.getD false || c.controllerTerm.isSome || c.issue.isSome then
    throw (IO.userError "attach-group conflicts with controlled intake")
  let some pin := c.invocationRange | throw (IO.userError "attach-group requires a disjoint invocationRange")
  let alloc ← IO.ofExcept pin.assignment
  let destLimits := existing.resourceLimits.qsort (·.name < ·.name)
  ResourceReservedPostgres.validateLimits existing.pool destLimits
  let offer ← validate c true destLimits
  discard <| IO.ofExcept (NamedEvaluationMaterialization.PlacementSet.validate c.rule)
  unless 0 < c.rule.placements.size do throw (IO.userError "expected at least one grouped placement")
  let capacity ← evaluatorLimits c evalLimits
  let routes ← evaluatorRoutes c
  if let some budget := c.evaluationGroupBudget then discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let pf ← preflightDb (kind := .attachGroup) psql (TripleReadOnly.ofTargets psql c) c raw continuing verifyJournal true
    destLimits offer capacity routes (some alloc) (.existing existing election)
  IO.println (← applyInstall psql (TripleWrite.ofTargets psql c) pf).compress

private def runExpandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool) : IO Unit := do
  let cfg : NamedEvaluationMaterialization.Postgres.GroupExpansion.Config ← IO.ofExcept (Lean.fromJson? (← Hydra.Cli.parseJsonFile path))
  let cfg := if allowNewResourceNames then { cfg with allowNewResourceNames := true } else cfg
  IO.println (← NamedEvaluationMaterialization.Postgres.GroupExpansion.expandGroup psql cfg
    (fun lim r => NamedPlacement.validate lim r.storeDir r.originStore r.output r.placements)).compress

private def usage :=
  "usage: hydra-managed-warm-setup-postgres [--attach-group | (--recover-receipt | --recover-attach-receipt | --inspect-installation | --inspect-attach-installation | --continue-setup | --continue-attach-group)] [--verify-journal] CONFIG | --expand-group [--allow-new-resource-names] CONFIG"

private inductive SetupCommand where
  | setup (psql path : System.FilePath) (verifyJournal : Bool)
  | attachGroup (psql path : System.FilePath) (verifyJournal : Bool)
  | expandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool)
  | recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)
  | inspectInstallation (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)
  | continueSetup (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)

private def isFlag (s : String) : Bool :=
  ["--attach-group", "--expand-group", "--recover-receipt", "--recover-attach-receipt",
   "--inspect-installation", "--inspect-attach-installation", "--continue-setup",
   "--continue-attach-group", "--verify-journal", "--allow-new-resource-names"].contains s

private def parseWithJournal (mk : System.FilePath → Bool → SetupCommand) :
    List String → Except String SetupCommand
  | [path] => if isFlag path then Hydra.Cli.failUsage usage else .ok (mk path false)
  | [path, "--verify-journal"] | ["--verify-journal", path] =>
    if isFlag path then Hydra.Cli.failUsage usage else .ok (mk path true)
  | _ => Hydra.Cli.failUsage usage

private def parseArgs : List String → Except String SetupCommand
  | psql :: "--attach-group" :: rest => parseWithJournal (.attachGroup psql) rest
  | psql :: "--recover-receipt" :: rest => parseWithJournal (fun p v => .recoverReceipt psql p "setup" v) rest
  | psql :: "--recover-attach-receipt" :: rest => parseWithJournal (fun p v => .recoverReceipt psql p "attach-group" v) rest
  | psql :: "--inspect-installation" :: rest => parseWithJournal (fun p v => .inspectInstallation psql p .setup v) rest
  | psql :: "--inspect-attach-installation" :: rest => parseWithJournal (fun p v => .inspectInstallation psql p .attachGroup v) rest
  | psql :: "--continue-setup" :: rest => parseWithJournal (fun p v => .continueSetup psql p .setup v) rest
  | psql :: "--continue-attach-group" :: rest => parseWithJournal (fun p v => .continueSetup psql p .attachGroup v) rest
  | [psql, "--expand-group", "--allow-new-resource-names", path]
  | [psql, "--expand-group", path, "--allow-new-resource-names"] =>
    if isFlag path then Hydra.Cli.failUsage usage else .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path] =>
    if path == "--allow-new-resource-names" then Hydra.Cli.failUsage usage else .ok (.expandGroup psql path false)
  | psql :: rest => parseWithJournal (.setup psql) rest
  | _ => Hydra.Cli.failUsage usage

private def execute : SetupCommand → IO Unit
  | .attachGroup psql path verifyJournal => runAttachGroup psql path false verifyJournal
  | .recoverReceipt psql path kind verifyJournal => recoverReceipt psql path kind verifyJournal
  | .inspectInstallation psql path kind verifyJournal => inspectInstallation psql path kind verifyJournal
  | .continueSetup psql path .attachGroup verifyJournal => runAttachGroup psql path true verifyJournal
  | .continueSetup psql path .setup verifyJournal => do
    let (raw, c) ← loadSetup path
    let ro := TripleReadOnly.ofTargets psql c
    discard <| checkDistinctThreeRo ro
    if let some savedReceipt ← lookupSavedReceiptRo ro.managed "setup" raw then
      verifyRecoveredReceiptRo psql ro c savedReceipt verifyJournal
      IO.println savedReceipt
      return
    IO.println (← runFreshSetup psql c raw true verifyJournal).compress
  | .expandGroup psql path allowNew => runExpandGroup psql path allowNew
  | .setup psql path verifyJournal => do
    let (raw, c) ← loadSetup path
    IO.println (← runFreshSetup psql c raw false verifyJournal).compress

public def main (args : List String) : IO Unit := do
  let (pfx, rest) := if args.length > 1 then Hydra.ServiceCli.normalizeLegacyToolPrefix 1 false args else (#[], args)
  let dispatched := if pfx.isEmpty then args else pfx.toList ++ rest
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs (fun cmd =>
    try execute cmd finally Hydra.Sql.Postgres.closePool) dispatched
