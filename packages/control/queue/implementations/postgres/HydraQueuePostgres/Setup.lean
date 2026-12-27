module

public import HydraFoundation.Cli
public import HydraFoundation.Config
public import HydraFoundation.Distinct
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.GroupEvaluationBudget
public import HydraQueuePostgres.HeldRound
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationMaterialization.GroupExpansion
public import HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
public import HydraQueuePostgres.RegistrationAdmission
public import HydraRegistryPostgres.JobsetRunRegistry
public import HydraRegistryPostgres.RealizationRegistration
public import HydraSqlApi.Batch
public import HydraSqlPostgres.Codec
public import HydraSqlPostgres.Service
public import HydraCompletionPostgres.ResourceReserved

/-! Provisioning, precommit/receipt verification, inspection, and recovery runner
for `hydra-managed-warm-setup-postgres`. Warm-pool, executor-directory, jobset
name, and gRPC journal checks are injected via `SetupHooks`. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup

open Lean (Json toJson)
open Hydra.Controller Hydra.Controller.DurableQueue Hydra.Completion
open PostgresAdmission.Identity RemoteEvaluationWork
open Hydra.Sql (ReadOnlyTx WriteTx)
open Hydra.Sql.Postgres (PgHex ServiceTarget)

abbrev Tx := Hydra.Sql.Postgres.Transaction

inductive InstallKind | setup | attachGroup deriving DecidableEq, Repr

def InstallKind.label : InstallKind → String
  | .setup => "setup"
  | .attachGroup => "attach-group"

structure FleetHandle where
  history : String
  wireHistory : String
  scope : String
  pool : String
  limits : Array ResourceReservation.Limit
  claimants : Array UInt64

structure SetupHooks (ε Issue Term : Type) where
  issueValid : Issue → Bool
  validJobName : List String → Bool
  validOutputName : String → Bool
  validHost : String → Bool
  validatePlacements : Array ResourceReservation.Limit → String → String → String →
    Array NamedEvaluationMaterialization.Placement → Except String Unit
  provisionManagedAdmission : Json → String → UInt64 → String →
    Except String (Option RegistrationAdmission.ManagedPolicy)
  evaluatorRoutes : String → UInt64 → String → UInt16 → IO (Array (Endpoint ε))
  verifyLiveJournal : String → UInt16 → Hydra.Evaluator.JournalAuthority.Id → IO Unit
  hasActivationBarrierRo : ReadOnlyTx → IO Bool
  reopenFleet : Tx → FleetHandle → UInt64 → IO (Option LedgerLineage × IO Bool)
  provisionElastic : Tx → FleetHandle → Bool → Bool → IO FleetHandle
  provisionControlled : Tx → FleetHandle → Option Issue → IO (FleetHandle × Option Term)
  verifyControlledClosed : Tx → FleetHandle → UInt64 → Option Term → IO Unit
  fleetAdmittedNone : Tx → FleetHandle → UInt64 → IO Bool
  encodeTerm : Term → Json
  pinMatchSql : String → String → String → Except String String
  provisionDirectory : Tx → String → String → String → IO Unit
  verifyDirectoryEmpty : Tx → String → String → String → Array UInt64 → IO Unit
  verifyDirectoryReadable : Tx → String → String → String → IO Unit

structure Config (Issue : Type) where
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
  issue : Option Issue := none
  invocationRange : Option ScheduledConfig.RangePin := none
  evaluationGroupBudget : Option Hydra.Controller.GroupEvaluationBudget.Policy := none
  deriving Lean.FromJson

structure ExistingManaged where
  evaluationOrigin : String
  realizationOrigin : String
  ledgerHistory : String
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  wireHistory : String
  scope : String
  deriving Lean.FromJson

private def defaultLimits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private inductive ProvisionMode (Issue : Type) where
  | elastic (election : Bool) (workerBarrier : Bool := false)
  | controlled (issue : Option Issue)

private inductive DestinationMode (Issue : Type) : InstallKind → Type where
  | fresh (policy : ProvisionMode Issue) (admission : Option RegistrationAdmission.ManagedPolicy) :
      DestinationMode Issue .setup
  | existing (existing : ExistingManaged) (election : Bool) :
      DestinationMode Issue .attachGroup

private structure TripleReadOnly where
  source : ReadOnlyTx
  ledger : ReadOnlyTx
  managed : ReadOnlyTx

private def TripleReadOnly.ofTargets {Issue : Type} (psql : System.FilePath) (c : Config Issue) :
    TripleReadOnly :=
  ⟨(c.source.connection psql).readTx, (c.ledger.connection psql).readTx,
    (c.managed.connection psql).readTx⟩

private structure TripleWrite where
  sourceTx : Tx
  ledgerTx : Tx
  managedTx : Tx
  managedService : Hydra.Sql.Postgres.Service

private def TripleWrite.ofTargets {Issue : Type} (psql : System.FilePath) (c : Config Issue) :
    TripleWrite :=
  let managedSvc := c.managed.connection psql
  ⟨(c.source.connection psql).transaction, (c.ledger.connection psql).transaction,
    managedSvc.transaction, managedSvc⟩

private def TripleWrite.toReadOnly (w : TripleWrite) : TripleReadOnly :=
  ⟨w.sourceTx.toReadOnly, w.ledgerTx.toReadOnly, w.managedTx.toReadOnly⟩

private def setupRefusalStyle : ScheduledConfig.RefusalStyle := {
  unsupportedKey := (s!"unsupported grouped setup field: {·}")
  incompatibleKey := (s!"incompatible grouped setup field: {·}")
}

private def groupedSetup {Issue : Type} (c : Config Issue) (raw : Json) : Except String Bool := do
  let fields ← raw.getObj?
  let some value := fields.get? "groupedManaged" | return false
  unless ← Lean.fromJson? (α := Bool) value do return false
  let schema : Hydra.Config.SchemaObj ScheduledConfig.GroupedModeFlags :=
    Hydra.Config.SchemaObj.allow #["source", "ledger", "managed", "project", "jobset", "host", "port",
      "evaluationPlacement", "evaluationResourceLimits", "realizationResourceLimits",
      "rule", "groupedManaged", "invocationRange", "evaluationGroupBudget"] *>
    ScheduledConfig.groupedModeFlagsSchema setupRefusalStyle
  match schema.checkObj fields setupRefusalStyle.unsupportedKey (allowNull := true) with
  | .ok _ => pure ()
  | .error errs => throw (String.intercalate "; " errs.toList)
  for (key, expected) in [("source", toJson c.source), ("ledger", toJson c.ledger),
      ("managed", toJson c.managed), ("evaluationPlacement", toJson c.evaluationPlacement),
      ("rule", toJson c.rule)] do
    unless fields.get? key == some expected do throw s!"expected canonical {key}"
  discard <| NamedEvaluationMaterialization.PlacementSet.validate c.rule
  unless 0 < c.rule.placements.size do throw "expected at least one grouped placement"
  return true

private def provisionMode {Issue Term ε : Type} (hooks : SetupHooks ε Issue Term)
    (c : Config Issue) (election grouped : Bool) : IO (ProvisionMode Issue) := do
  if c.controllerTerm.isSome then throw (IO.userError "fresh setup cannot accept an existing controllerTerm")
  let elastic := grouped || c.reserveWhileCold.getD false
  let workerBarrier := c.workerActivationBarrier.getD false
  if election && !elastic then throw (IO.userError "scalerElection requires reserveWhileCold")
  if workerBarrier && !(grouped && election) then
    throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  if elastic && c.issue.isSome then throw (IO.userError "issue conflicts with reserveWhileCold")
  unless c.controlledIntake.all (· == !elastic) do
    throw (IO.userError "controlledIntake must agree with the chosen setup mode")
  unless c.issue.all hooks.issueValid do throw (IO.userError "invalid initial controller identity")
  return if elastic then .elastic election workerBarrier else .controlled c.issue

private def decodeSortedLimits (poolLabel : String) (value : Json) (errMsg : String) :
    IO (Array ResourceReservation.Limit) := do
  let configured : Array ResourceReservation.Limit ← IO.ofExcept (Lean.fromJson? value)
  unless toJson configured == value do throw (IO.userError errMsg)
  ResourceReservedPostgres.validateLimits poolLabel configured
  return configured.qsort (fun a b => a.name < b.name)

private def evaluatorLimits {Issue : Type} (c : Config Issue) (input : Option Json) :
    IO (Array ResourceReservation.Limit) := do
  let demand := c.evaluationPlacement.demand
  let some value := input | do
    unless demand == #[⟨"cpu", 1⟩] do throw (IO.userError "expected one CPU for the evaluator")
    return defaultLimits
  let configured ← decodeSortedLimits "evaluation" value "expected named evaluation resource limits"
  discard <| IO.ofExcept (ResourceReservation.Binding.encode ⟨"", demand⟩)
  unless demand.all (fun ch => configured.any (fun b => ch.name == b.name && ch.units ≤ b.maximum)) do
    throw (IO.userError "evaluation placement exceeds configured limits")
  return configured

private def realizationLimits {Issue : Type} (c : Config Issue) (input : Option Json) (grouped : Bool) :
    IO (Array ResourceReservation.Limit) := do
  let one : Array ResourceReservation.Charge := #[⟨"cpu", 1⟩]
  let some value := input | do
    unless c.rule.placements.all (·.demand == one) do throw (IO.userError "expected one CPU per worker")
    return defaultLimits
  unless grouped do throw (IO.userError "realizationResourceLimits requires groupedManaged")
  decodeSortedLimits "warm" value "expected named realization resource limits"

private def validateSetup {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (c : Config Issue) (grouped : Bool) (destLimits : Array ResourceReservation.Limit) :
    IO NamedEvaluationMaterialization.Placement := do
  unless grouped || c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let some offer := c.rule.placements[0]? | throw (IO.userError "missing managed placement")
  let comp := fun (s : String) => !s.trimAscii.isEmpty && s != "." && s != ".." && !s.contains '/'
  unless comp c.project && comp c.jobset &&
      hooks.validJobName c.rule.name && hooks.validOutputName c.rule.output &&
      c.rule.originStore == "local" && c.rule.storeDir == "/nix/store" &&
      Hydra.Evaluator.Profiles.validKey c.rule.profile &&
      hooks.validHost c.host && 0 < c.port && c.port < UInt16.size &&
      c.rule.placements.all (fun p => p.targetStore == "local") do
    throw (IO.userError "expected one named job, evaluator route and local Nix stores")
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept (hooks.validatePlacements destLimits c.rule.storeDir c.rule.originStore c.rule.output c.rule.placements)
  return offer

private def sqlText (s : String) : String := s!"pg_catalog.convert_from({(PgHex.ofUtf8 s).sqlBytea}, 'UTF8')"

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

private def historyJson (c : PostgresAdmission.Identity.Config)
    (range : Option ScheduledConfig.RangePin := none) : Json :=
  let fields := Json.mkObj [("evaluationOrigin", toJson c.origin.evaluation),
    ("realizationOrigin", toJson c.origin.realization), ("ledgerHistory", toJson c.pin.identity),
    ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]
  let fields := match c.policy with | none => fields | some p => fields.setObjVal! "admissionPolicy" (toJson p)
  match range with | none => fields | some pin => fields.setObjVal! "invocationRange" (toJson pin)

private def installHistory (source writer : Tx) (c : PostgresAdmission.Identity.Config)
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

private def setupResult {Issue Term : Type} (encodeTerm : Term → Json)
    (c : Config Issue) (grouped : Bool) (fleet : FleetHandle)
    (e d : PostgresAdmission.Identity.Config) (elastic election : Bool)
    (term : Option Term := none) (workerBarrier : Bool := false) : Json :=
  let receipt config registry writer range :=
    if grouped then ((historyJson config range).setObjVal! "registry" (toJson (registry : ServiceTarget))).setObjVal!
      "ledger" (toJson (writer : ServiceTarget))
    else historyJson config range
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
  else term.elim result (fun t => result.setObjVal! "controllerTerm" (encodeTerm t))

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

private def installEvaluatorHistory {Issue : Type} (source ledger : Tx) (c : Config Issue)
    (capacity : Array ResourceReservation.Limit) (alloc : Option JobsetRunRegistry.Assignment)
    (plannedOrigin : OriginPair) (idempotent : Bool := false) : IO PostgresAdmission.Identity.Config := do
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
  let e : PostgresAdmission.Identity.Config := ⟨pin, ⟨plannedOrigin.evaluation, plannedOrigin.realization⟩,
    "evaluation", capacity, #[(toJson (c.project, c.jobset)).compress], none, alloc⟩
  installHistory source ledger e .ordinary idempotent
  return e

private def finishEvaluatorProvision {ε : Type} (source ledger : Tx) (e : PostgresAdmission.Identity.Config)
    (routes : Array (Endpoint ε)) (idempotent : Bool := false) : IO Unit := do
  let hasHeld ← if idempotent then
      (· == "t") <$> ledger s!"SELECT to_regclass('{ResourceReservedPostgres.table}.held_cursor') IS NOT NULL" true
    else pure false
  unless hasHeld do NamedEvaluationConsumer.Postgres.provision source ledger e routes
  discard <| HeldRound.Postgres.Cursor.openSource ledger
    ⟨NamedEvaluationConsumer.Postgres.role routes, e.pin, e.pool, e.limits, .ordinary⟩ 1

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
  | none => true | some (_, some q) => q == expected | some (_, none) => false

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
  if srcPre.isNone then precommitIntent w.sourceTx.toWrite kind.label raw p
  if ledPre.isNone then precommitIntent w.ledgerTx.toWrite kind.label raw p
  return p

private def recordInstallationReceipt (tx : WriteTx) (kind : String) (raw receipt : Json) : IO Unit :=
  recordHashedRecord tx ResourceReservedPostgres.table "installation_receipts" "receipt_json"
    "retain_installation_receipts" "immutable installation receipt"
    kind raw receipt.compress s!"conflicting installation receipt for {kind} intent"

private def queryDbRowRo {α : Type} [Lean.FromJson α] (tx : ReadOnlyTx) (extraCol : String) : IO α := do
  let raw ← tx.query s!"SELECT json_build_object('db', current_database(), 'sysId', (SELECT system_identifier::text FROM pg_control_system()), {extraCol})"
  IO.ofExcept ((Json.parse raw).bind Lean.fromJson?)

private def inspectPresentRo (role : String) (tx : ReadOnlyTx) : IO DbIdentity := do
  let row : DbPresenceRow ← queryDbRowRo tx
    "'present', EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent')"
  unless row.present do throw (IO.userError s!"{role} database {toJson row.db} is missing Hydra schemas")
  return row.toDbIdentity

private def inspectIdentityRo (tx : ReadOnlyTx) : IO (DbIdentity × Nat) := do
  let row : DbOidRow ← queryDbRowRo tx "'oid', (SELECT oid::bigint FROM pg_database WHERE datname = current_database())"
  return (row.toDbIdentity, row.oid)

private def distinctIdentities (s l m : DbIdentity × Nat) : Bool :=
  [(s.1.sysId, s.1.db), (l.1.sysId, l.1.db), (m.1.sysId, m.1.db)].allDistinct

private def checkDistinctThreeRo (ro : TripleReadOnly) :
    IO ((DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)) := do
  let (s, l, m) := (← inspectIdentityRo ro.source, ← inspectIdentityRo ro.ledger, ← inspectIdentityRo ro.managed)
  unless distinctIdentities s l m do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  return (s, l, m)

private def strictBoolFlag (json : Json) (key : String) : IO Bool :=
  IO.ofExcept <| Hydra.Config.decodeObj json fun f => Hydra.Config.fieldD f key false

private def verifyRecoveredReceiptRo {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (ro : TripleReadOnly) (c : Config Issue)
    (savedReceipt : String) (verifyJournal : Bool := false) : IO Unit := do
  let receiptJson ← IO.ofExcept (Json.parse savedReceipt)
  let (grouped, expectBarrier) ← IO.ofExcept <| Hydra.Config.decodeObj receiptJson fun f =>
    Prod.mk <$> Hydra.Config.fieldD f "groupedManaged" false <*> Hydra.Config.fieldD f "workerActivationBarrier" false
  let (srcId, ledId, manId) := (← inspectPresentRo "source" ro.source, ← inspectPresentRo "ledger" ro.ledger, ← inspectPresentRo "managed" ro.managed)
  unless [(srcId.sysId, srcId.db), (ledId.sysId, ledId.db), (manId.sysId, manId.db)].allDistinct do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  let queueJson ← IO.ofExcept (receiptJson.getObjVal? "managedWarmQueue")
  let evalRaw ← IO.ofExcept (queueJson.getObjVal? "evaluator")
  let destRaw ← IO.ofExcept (queueJson.getObjVal? "destination")
  let evalJson := if grouped then evalRaw
    else (evalRaw.setObjVal! "registry" (toJson c.source)).setObjVal! "ledger" (toJson c.ledger)
  let destJson := if grouped then destRaw
    else (destRaw.setObjVal! "registry" (toJson c.managed)).setObjVal! "ledger" (toJson c.managed)
  let normalizedQueue := (queueJson.setObjVal! "evaluator" evalJson).setObjVal! "destination" destJson
  let scheduledCfg : ScheduledConfig.Config ← IO.ofExcept (Lean.fromJson? normalizedQueue)
  if grouped then
    let qSchema := ScheduledConfig.Config.groupedSchema setupRefusalStyle (expected? := some scheduledCfg) (allowNull := false)
    discard <| IO.ofExcept (qSchema.decode normalizedQueue setupRefusalStyle.unsupportedKey (allowNull := false))
  unless scheduledCfg.evaluator.registry == c.source && scheduledCfg.evaluator.ledger == c.ledger &&
      scheduledCfg.destination.registry == c.managed && scheduledCfg.destination.ledger == c.managed do
    throw (IO.userError "recovered receipt database targets conflict with supplied config")
  let authority ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  let eHist ← scheduledCfg.evaluator.open psql #[(toJson (c.project, c.jobset)).compress] .ordinary
  let dHist ← scheduledCfg.destination.open psql #[] .managedWarm
  let eLed : ManagedWarm.Ledger := ⟨(ReadOnlyTx.ofReader eHist.source).asTransaction "source", (ReadOnlyTx.ofReader eHist.ledger).asTransaction "ledger", eHist.config⟩
  let dLed : ManagedWarm.Ledger := ⟨(ReadOnlyTx.ofReader dHist.source).asTransaction "managed", (ReadOnlyTx.ofReader dHist.ledger).asTransaction "managed", dHist.config⟩
  (PostgresAdmission.Identity.scope eLed.source eLed.writer eLed.config .ordinary).binding.verify
  (PostgresAdmission.Identity.scope dLed.source dLed.writer dLed.config .managedWarm).binding.verify
  if grouped then
    let link : ManagedWarm.GroupLink := ⟨eLed, dLed, ⟨scheduledCfg.wireHistory, scheduledCfg.scope⟩, scheduledCfg.rule⟩
    ScheduledObservation.verifyGroup link
    GroupEvaluationBudget.Postgres.verifySetupLane (ro.managed.asTransaction "managed") scheduledCfg.wireHistory
      scheduledCfg.scope scheduledCfg.evaluationGroupBudget c.project c.jobset eLed.config.pin.identity
      eLed.config.origin.evaluation eLed.config.allocation
  else
    let #[placement] := scheduledCfg.rule.placements | throw (IO.userError "expected one placement in non-grouped recovered receipt")
    unless scheduledCfg.rule.authority == authority.val do throw (IO.userError "recovered receipt authority conflicts with supplied config")
    ScheduledObservation.verifyTransfer ⟨eLed, dLed, ⟨scheduledCfg.wireHistory, scheduledCfg.scope, placement.claimant⟩, scheduledCfg.rule⟩
  if verifyJournal then hooks.verifyLiveJournal c.host c.port.toUInt16 authority
  unless (← hooks.hasActivationBarrierRo ro.managed) == expectBarrier do
    throw (IO.userError "recovered receipt workerActivationBarrier disagrees with database state")

private def lookupSavedReceiptRo (tx : ReadOnlyTx) (kind : String) (raw : Json) : IO (Option String) := do
  let full := s!"{ResourceReservedPostgres.table}.installation_receipts"
  unless ← hasTableRo tx full do return none
  lookupHashedRecordRo tx full "receipt_json" kind raw s!"installation receipt mismatch for {kind} intent"

private def checkAttachBarrierRo {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (ro : TripleReadOnly) (c : Config Issue) (election : Bool) : IO Bool := do
  let hasBarrier ← hooks.hasActivationBarrierRo ro.managed
  if c.workerActivationBarrier.any (· != hasBarrier) then
    throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
  let effectiveBarrier := c.workerActivationBarrier.getD hasBarrier
  if effectiveBarrier && !election then
    throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  return effectiveBarrier

private def loadSetup {Issue : Type} [Lean.FromJson Issue] (path : System.FilePath) : IO (Json × Config Issue) := do
  let raw ← Hydra.Cli.parseJsonFile path
  return (raw, ← IO.ofExcept (Lean.fromJson? raw))

private structure PreflightedInstall (ε Issue : Type) (kind : InstallKind) where
  config : Config Issue
  raw : Json
  continuing : Bool
  verifyJournal : Bool
  grouped : Bool
  destLimits : Array ResourceReservation.Limit
  offer : NamedEvaluationMaterialization.Placement
  capacity : Array ResourceReservation.Limit
  routes : Array (Endpoint ε)
  alloc : Option JobsetRunRegistry.Assignment
  destination : DestinationMode Issue kind
  identities : (DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)
  savedReceipt? : Option String
  workerBarrier : Bool

private def reopenExistingManaged {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (manTx : Tx) (c : Config Issue) (existing : ExistingManaged)
    (destLimits : Array ResourceReservation.Limit) :
    IO (FleetHandle × PostgresAdmission.Identity.Config × HeldRound.Role) := do
  let claimants := c.rule.placements.map (·.claimant)
  let fleet : FleetHandle :=
    ⟨existing.ledgerHistory, existing.wireHistory, existing.scope, existing.pool, destLimits, claimants⟩
  let some firstClaimant := claimants[0]? | throw (IO.userError "missing grouped claimant")
  let (some destPin, _) ← hooks.reopenFleet manTx fleet firstClaimant
    | throw (IO.userError "missing destination pin")
  let d : PostgresAdmission.Identity.Config := ⟨destPin, ⟨existing.evaluationOrigin, existing.realizationOrigin⟩, existing.pool, destLimits, #[], none, none⟩
  (PostgresAdmission.Identity.scope manTx manTx d .managedWarm).binding.verify
  let role := HeldRound.Role.realization firstRealization lastRealization claimants
  discard <| HeldRound.Postgres.Cursor.openSource manTx ⟨role, d.pin, d.pool, destLimits, .managedWarm⟩ 1
  return (fleet, d, role)

private def preflightDb {ε Issue Term : Type} {kind : InstallKind} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (ro : TripleReadOnly) (c : Config Issue) (raw : Json)
    (continuing verifyJournal grouped : Bool) (destLimits : Array ResourceReservation.Limit)
    (offer : NamedEvaluationMaterialization.Placement) (capacity : Array ResourceReservation.Limit)
    (routes : Array (Endpoint ε)) (alloc : Option JobsetRunRegistry.Assignment)
    (destination : DestinationMode Issue kind) : IO (PreflightedInstall ε Issue kind) := do
  let (srcInfo, ledInfo, manInfo) := (← inspectIdentityRo ro.source, ← inspectIdentityRo ro.ledger, ← inspectIdentityRo ro.managed)
  let distinct := distinctIdentities srcInfo ledInfo manInfo
  if continuing || kind == .attachGroup then
    unless distinct do throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  if continuing then
    if let some savedReceipt ← lookupSavedReceiptRo ro.managed kind.label raw then
      verifyRecoveredReceiptRo hooks psql ro c savedReceipt verifyJournal
      return ⟨c, raw, continuing, verifyJournal, grouped, destLimits, offer, capacity, routes, alloc,
        destination, (srcInfo, ledInfo, manInfo), some savedReceipt, false⟩
  if verifyJournal then
    hooks.verifyLiveJournal c.host c.port.toUInt16 (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
  let workerBarrier ← match kind, destination with
  | .setup, .fresh policy _ =>
    let wb := match policy with | .elastic _ b => b | .controlled _ => false
    if continuing then
      let (planned, _, _) ← verifyPrecommittedRo ro kind raw srcInfo ledInfo manInfo
      unless planned.workerActivationBarrier.getD false == wb do
        throw (IO.userError "workerActivationBarrier mismatch with precommitted setup intent")
      if ← hasTableRo ro.managed s!"{ResourceReservedPostgres.table}.pool" then
        unless (← hooks.hasActivationBarrierRo ro.managed) == wb do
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
    let effectiveBarrier ← checkAttachBarrierRo hooks ro c election
    if continuing then discard <| verifyPrecommittedRo ro kind raw srcInfo ledInfo manInfo
    else
      let databases ← [ro.source, ro.ledger, ro.managed].mapM inspectRo
      unless (databases.map Prod.fst).allDistinct &&
          databases[0]?.any (!·.2) && databases[1]?.any (!·.2) && databases[2]?.any (·.2) do
        throw (IO.userError "expected two fresh evaluator databases and one existing managed fleet database")
    let (fleet, _, _) ← reopenExistingManaged hooks (ro.managed.asTransaction "managed") c existing destLimits
    let pred ← IO.ofExcept (hooks.pinMatchSql "hydra_resource_reserved" fleet.wireHistory fleet.scope)
    unless (← ro.managed.query s!"SELECT EXISTS (SELECT 1 FROM hydra_executor_directory.pin WHERE {pred})") == "t" do
      throw (IO.userError "Wrong executor directory history or activation")
    pure effectiveBarrier
  return ⟨c, raw, continuing, verifyJournal, grouped, destLimits, offer, capacity, routes, alloc,
    destination, (srcInfo, ledInfo, manInfo), none, workerBarrier⟩

private def applyInstall {ε Issue Term : Type} {kind : InstallKind} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (w : TripleWrite) (pf : PreflightedInstall ε Issue kind) : IO Json := do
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
    precommitIntent w.managedTx.toWrite kind.label pf.raw p
    precommitIntent w.sourceTx.toWrite kind.label pf.raw p
    precommitIntent w.ledgerTx.toWrite kind.label pf.raw p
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
    let fresh : FleetHandle := ⟨"", wireHistory, scope, "warm", pf.destLimits, claimants⟩
    let hasPool ← if pf.continuing then hasTableRo w.toReadOnly.managed s!"{table}.pool" else pure false
    let (fleet, term) ← if hasPool then do
        let rawLin ← managed s!"SELECT encode(uuid_send(lineage), 'hex') FROM {table}.pool WHERE singleton" true
        pure ({ fresh with history := rawLin }, none)
      else match policy with
      | .elastic el wb => pure (← hooks.provisionElastic managed fresh el wb, none)
      | .controlled i => hooks.provisionControlled managed fresh i
    let (some destination, heldEmpty) ← hooks.reopenFleet managed fleet who
      | throw (IO.userError "missing destination pin")
    let d : PostgresAdmission.Identity.Config := ⟨destination, ⟨destOrigin.evaluation, destOrigin.realization⟩, "warm", pf.destLimits, #[], admission, none⟩
    installHistory managed managed d .managedWarm pf.continuing
    let verify ← if pf.grouped then do
      let link : ManagedWarm.GroupLink := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
      ManagedWarm.installGroup link (idempotent := pf.continuing)
      if let some budget := c.evaluationGroupBudget then
        GroupEvaluationBudget.Postgres.setupProvision w.managedService.session fleet.wireHistory fleet.scope budget
          c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
      pure (ScheduledObservation.verifyGroup link)
    else do
      let hasReport ← if pf.continuing then hasTableRo w.toReadOnly.ledger s!"{table}.report_policy" else pure false
      let link : ManagedWarm.Link := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope, who⟩, c.rule⟩
      unless hasReport do ManagedWarm.install link
      pure (ScheduledObservation.verifyTransfer link)
    let role := if pf.grouped then HeldRound.Role.realization firstRealization lastRealization claimants
      else NamedRealizationConsumer.Postgres.ManagedWarm.role who
    unless pf.continuing && (← hasTableRo w.toReadOnly.managed s!"{table}.held_cursor") do
      HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool pf.destLimits #[role] .managedWarm
    unless pf.continuing && (← hasTableRo w.toReadOnly.managed "hydra_executor_directory.roles") do
      hooks.provisionDirectory managed "hydra_resource_reserved" fleet.wireHistory fleet.scope
    verify
    finishEvaluatorProvision source ledger e pf.routes pf.continuing
    discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, pf.destLimits, .managedWarm⟩ 1
    hooks.verifyDirectoryEmpty managed "hydra_resource_reserved" fleet.wireHistory fleet.scope claimants
    match policy with
    | .elastic _ _ =>
      unless ← heldEmpty do throw (IO.userError "expected no holds")
      for cl in claimants do
        unless ← hooks.fleetAdmittedNone managed fleet cl do
          throw (IO.userError "expected a closed worker")
    | .controlled _ => hooks.verifyControlledClosed managed fleet who term
    let (elastic, election, wb) := match policy with
      | .elastic el wb => (true, el, wb) | .controlled _ => (false, false, false)
    pure (setupResult hooks.encodeTerm c pf.grouped fleet e d elastic election term wb)
  | .attachGroup, .existing existing election =>
    let (fleet, d, _) ← reopenExistingManaged hooks managed c existing pf.destLimits
    hooks.verifyDirectoryReadable managed "hydra_resource_reserved" fleet.wireHistory fleet.scope
    let e ← installEvaluatorHistory source ledger c pf.capacity pf.alloc planned.evalOrigin pf.continuing
    let link : ManagedWarm.GroupLink := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
    ManagedWarm.installGroup link (idempotent := pf.continuing)
    GroupEvaluationBudget.Postgres.attachEnroll managed w.managedService.session fleet.wireHistory fleet.scope
      c.evaluationGroupBudget c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
    ScheduledObservation.verifyGroup link
    finishEvaluatorProvision source ledger e pf.routes pf.continuing
    let hasBarrier ← hooks.hasActivationBarrierRo w.toReadOnly.managed
    unless hasBarrier == pf.workerBarrier do
      throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
    pure (setupResult hooks.encodeTerm c true fleet e d true election none hasBarrier)
  recordInstallationReceipt w.managedTx.toWrite kind.label pf.raw receipt
  if pf.verifyJournal then verifyRecoveredReceiptRo hooks psql w.toReadOnly c receipt.compress true
  return receipt

private def runFreshSetup {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (c : Config Issue) (raw : Json) (continuing verifyJournal : Bool) : IO Json := do
  let grouped ← IO.ofExcept (groupedSetup c raw)
  if let some budget := c.evaluationGroupBudget then
    unless grouped && c.invocationRange.isSome do
      throw (IO.userError "evaluationGroupBudget requires groupedManaged and a disjoint invocationRange")
    discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let (election, realLimits, evalLimits) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
      Hydra.Config.fieldD fields "scalerElection" false
  let policy ← provisionMode hooks c election grouped
  if continuing then
    if let .controlled (some _) := policy then
      throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let destLimits ← realizationLimits c realLimits grouped
  let offer ← validateSetup hooks c grouped destLimits
  let capacity ← evaluatorLimits c evalLimits
  let admission ← IO.ofExcept (hooks.provisionManagedAdmission raw offer.worker offer.claimant offer.profile)
  let routes ← hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16
  let alloc ← IO.ofExcept (c.invocationRange.mapM (·.assignment))
  let ro := TripleReadOnly.ofTargets psql c
  let run := do
    let pf ← preflightDb (kind := .setup) hooks psql ro c raw continuing verifyJournal grouped
      destLimits offer capacity routes alloc (.fresh policy admission)
    applyInstall hooks psql (TripleWrite.ofTargets psql c) pf
  if continuing then run else
    try run catch error =>
      reportRo "source" ro.source; reportRo "ledger" ro.ledger; reportRo "managed" ro.managed
      throw (IO.userError s!"Installation unconfirmed. Inspect all three databases before recovery. {error}")

private def runAttachGroup {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term)
    (psql path : System.FilePath) (continuing verifyJournal : Bool) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let (c, grouped, existing, evalLimits, election) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun _ c g ex el => (c, g, ex, fields.get? "evaluationResourceLimits", el)) <$>
      (match fields.get? "workerActivationBarrier" with
       | some .null => .fail (setupRefusalStyle.unsupportedKey "workerActivationBarrier")
       | _ => .ok ()) <*>
      Hydra.Config.Validate.ofExcept (Lean.fromJson? (α := Config Issue) raw) <*>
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
  let offer ← validateSetup hooks c true destLimits
  discard <| IO.ofExcept (NamedEvaluationMaterialization.PlacementSet.validate c.rule)
  unless 0 < c.rule.placements.size do throw (IO.userError "expected at least one grouped placement")
  let capacity ← evaluatorLimits c evalLimits
  let routes ← hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16
  if let some budget := c.evaluationGroupBudget then discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let pf ← preflightDb (kind := .attachGroup) hooks psql (TripleReadOnly.ofTargets psql c) c raw continuing verifyJournal true
    destLimits offer capacity routes (some alloc) (.existing existing election)
  IO.println (← applyInstall hooks psql (TripleWrite.ofTargets psql c) pf).compress

inductive SetupCommand where
  | setup (psql path : System.FilePath) (verifyJournal : Bool)
  | attachGroup (psql path : System.FilePath) (verifyJournal : Bool)
  | expandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool)
  | recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)
  | inspectInstallation (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)
  | continueSetup (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)

def executeCommand {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term) :
    SetupCommand → IO Unit
  | .attachGroup psql path verifyJournal => runAttachGroup hooks psql path false verifyJournal
  | .recoverReceipt psql path kind verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := TripleReadOnly.ofTargets psql c
    unless ← hasTableRo ro.managed s!"{ResourceReservedPostgres.table}.installation_receipts" do
      throw (IO.userError s!"installation receipt table missing for {kind} recovery")
    let some savedReceipt ← lookupSavedReceiptRo ro.managed kind raw
      | throw (IO.userError s!"no installation receipt recorded for {kind} intent")
    verifyRecoveredReceiptRo hooks psql ro c savedReceipt verifyJournal
    IO.println savedReceipt
  | .inspectInstallation psql path kind verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := TripleReadOnly.ofTargets psql c
    let (srcInfo, ledInfo, manInfo) ← checkDistinctThreeRo ro
    if let some savedReceipt ← lookupSavedReceiptRo ro.managed kind.label raw then
      verifyRecoveredReceiptRo hooks psql ro c savedReceipt verifyJournal
      IO.println (Json.mkObj [("status", Json.str "committed"), ("kind", Json.str kind.label),
        ("resumable", toJson false), ("receipt", ← IO.ofExcept (Json.parse savedReceipt))]).compress
      return
    if kind == .attachGroup then
      discard <| checkAttachBarrierRo hooks ro c (← strictBoolFlag raw "scalerElection")
    if kind == .setup && c.issue.isSome && !(c.reserveWhileCold.getD false) && !(← strictBoolFlag raw "groupedManaged") then
      throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
    let (srcPre, ledPre) := (← readPrecommittedRo ro.source kind raw, ← readPrecommittedRo ro.ledger kind raw)
    let foreignMsg := s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind.label}"
    match ← readPrecommittedRo ro.managed kind raw (allowExistingApp := kind == .attachGroup) with
    | some (_, some planned) =>
      verifyPlannedIdentities planned srcInfo ledInfo manInfo
      unless precommittedMatches planned srcPre && precommittedMatches planned ledPre do throw (IO.userError foreignMsg)
      requireLegacyPrecommitted kind.label planned srcPre ledPre
      if verifyJournal then
        hooks.verifyLiveJournal c.host c.port.toUInt16 (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
      IO.println (Json.mkObj [("status", Json.str "interrupted_precommit"), ("kind", Json.str kind.label), ("resumable", toJson true)]).compress
    | some (_, none) => throw (IO.userError foreignMsg)
    | none =>
      if srcPre.isSome || ledPre.isSome then throw (IO.userError foreignMsg)
      IO.println (Json.mkObj [("status", Json.str "uninitialized"), ("kind", Json.str kind.label), ("resumable", toJson false)]).compress
  | .continueSetup psql path .attachGroup verifyJournal => runAttachGroup hooks psql path true verifyJournal
  | .continueSetup psql path .setup verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := TripleReadOnly.ofTargets psql c
    discard <| checkDistinctThreeRo ro
    if let some savedReceipt ← lookupSavedReceiptRo ro.managed "setup" raw then
      verifyRecoveredReceiptRo hooks psql ro c savedReceipt verifyJournal
      IO.println savedReceipt
      return
    IO.println (← runFreshSetup hooks psql c raw true verifyJournal).compress
  | .expandGroup psql path allowNew => do
    let cfg : GroupExpansion.Config ← IO.ofExcept (Lean.fromJson? (← Hydra.Cli.parseJsonFile path))
    let cfg := if allowNew then { cfg with allowNewResourceNames := true } else cfg
    IO.println (← GroupExpansion.expandGroup psql cfg
      (fun lim r => hooks.validatePlacements lim r.storeDir r.originStore r.output r.placements)).compress
  | .setup psql path verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    IO.println (← runFreshSetup hooks psql c raw false verifyJournal).compress

def runMainWith {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term)
    (usage : String) (parseArgs : List String → Except String SetupCommand)
    (args : List String) : IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs (fun cmd =>
    try executeCommand hooks cmd finally Hydra.Sql.Postgres.closePool) args

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup
