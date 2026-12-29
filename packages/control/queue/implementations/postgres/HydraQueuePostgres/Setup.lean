module

public import HydraFoundation.Cli
public import HydraFoundation.Distinct
public import HydraQueue.DurableQueue.RequestRange
public import HydraQueue.NamedEvaluationMaterialization.PlacementSet
public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm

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
  encodeOffer : Array ResourceReservation.Limit → NamedEvaluationMaterialization.Render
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

private structure TripleWrite where
  sourceTx : Tx
  ledgerTx : Tx
  managedTx : Tx
  managedService : Hydra.Sql.Postgres.Service

private def TripleWrite.ofTargets {Issue : Type} (psql : System.FilePath) (c : Config Issue) : TripleWrite :=
  let m := c.managed.connection psql
  ⟨(c.source.connection psql).transaction, (c.ledger.connection psql).transaction, m.transaction, m⟩

private def TripleWrite.toReadOnly (w : TripleWrite) : TripleReadOnly :=
  ⟨w.sourceTx.toReadOnly, w.ledgerTx.toReadOnly, w.managedTx.toReadOnly⟩

private def setupRefusalStyle : ScheduledConfig.RefusalStyle := {
  unsupportedKey := (s!"unsupported grouped setup field: {·}")
  incompatibleKey := (s!"incompatible grouped setup field: {·}")
}

private def checkGroupedRule (rule : NamedEvaluationMaterialization.Rule) : Except String Unit := do
  discard <| NamedEvaluationMaterialization.PlacementSet.validate rule
  unless 0 < rule.placements.size do throw "expected at least one grouped placement"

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
  | .ok _ => pure () | .error errs => throw (String.intercalate "; " errs.toList)
  for (key, expected) in [("source", toJson c.source), ("ledger", toJson c.ledger),
      ("managed", toJson c.managed), ("evaluationPlacement", toJson c.evaluationPlacement),
      ("rule", toJson c.rule)] do
    unless fields.get? key == some expected do throw s!"expected canonical {key}"
  checkGroupedRule c.rule
  return true

private def provisionMode {Issue Term ε : Type} (hooks : SetupHooks ε Issue Term)
    (c : Config Issue) (election grouped : Bool) : IO (ProvisionMode Issue) := do
  if c.controllerTerm.isSome then throw (IO.userError "fresh setup cannot accept an existing controllerTerm")
  let (elastic, workerBarrier) := (grouped || c.reserveWhileCold.getD false, c.workerActivationBarrier.getD false)
  if election && !elastic then throw (IO.userError "scalerElection requires reserveWhileCold")
  if workerBarrier && !(grouped && election) then throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
  if elastic && c.issue.isSome then throw (IO.userError "issue conflicts with reserveWhileCold")
  unless c.controlledIntake.all (· == !elastic) do throw (IO.userError "controlledIntake must agree with the chosen setup mode")
  unless c.issue.all hooks.issueValid do throw (IO.userError "invalid initial controller identity")
  return if elastic then .elastic election workerBarrier else .controlled c.issue

private def decodeLimits (poolLabel : String) (value : Json) (errMsg : String) :
    IO (ResourceReservation.Canonical ResourceReservation.Limit) := do
  let configured : Array ResourceReservation.Limit ← IO.ofExcept (Lean.fromJson? value)
  unless toJson configured == value do throw (IO.userError errMsg)
  ResourceReservedPostgres.configured poolLabel configured

private def evaluatorLimits {Issue : Type} (c : Config Issue) (input : Option Json) : IO (Array ResourceReservation.Limit) := do
  let demand := c.evaluationPlacement.demand
  let some value := input | do
    unless demand == #[⟨"cpu", 1⟩] do throw (IO.userError "expected one CPU for the evaluator")
    return defaultLimits
  let configured ← decodeLimits "evaluation" value "expected named evaluation resource limits"
  let charges ← IO.ofExcept (ResourceReservation.Canonical.ofArray demand)
  unless configured.covers charges do throw (IO.userError "evaluation placement exceeds configured limits")
  return configured.entries

private def realizationLimits {Issue : Type} (c : Config Issue) (input : Option Json) (grouped : Bool) : IO (Array ResourceReservation.Limit) := do
  let some value := input | do
    unless c.rule.placements.all (·.demand == #[⟨"cpu", 1⟩]) do throw (IO.userError "expected one CPU per worker")
    return defaultLimits
  unless grouped do throw (IO.userError "realizationResourceLimits requires groupedManaged")
  return (← decodeLimits "warm" value "expected named realization resource limits").entries

private def validateSetup {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (c : Config Issue) (grouped : Bool) (destLimits : Array ResourceReservation.Limit) : IO NamedEvaluationMaterialization.Placement := do
  unless grouped || c.rule.placements.size == 1 do throw (IO.userError "expected one managed placement")
  let some offer := c.rule.placements[0]? | throw (IO.userError "missing managed placement")
  let comp (s : String) := !s.trimAscii.isEmpty && s != "." && s != ".." && !s.contains '/'
  unless comp c.project && comp c.jobset && hooks.validJobName c.rule.name && hooks.validOutputName c.rule.output &&
      c.rule.originStore == "local" && c.rule.storeDir == "/nix/store" && Hydra.Evaluator.Profiles.validKey c.rule.profile &&
      hooks.validHost c.host && 0 < c.port && c.port < UInt16.size && c.rule.placements.all (·.targetStore == "local") do
    throw (IO.userError "expected one named job, evaluator route and local Nix stores")
  IO.ofExcept (EvaluationEnrollment.Schedule.validate (.single c.evaluationPlacement))
  IO.ofExcept ((hooks.encodeOffer destLimits).validateRule c.rule)
  return offer

private def sqlText (s : String) : String := s!"pg_catalog.convert_from({(PgHex.ofUtf8 s).sqlBytea}, 'UTF8')"

private def inspectRo (tx : ReadOnlyTx) : IO (String × Bool) := do
  let result ← tx.query "SELECT json_build_array(current_database(),
    EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_')))
    WHERE NOT pg_is_in_recovery() AND current_setting('transaction_read_only') = 'on' AND current_setting('default_transaction_read_only') = 'off'"
  IO.ofExcept ((Json.parse result).bind Lean.fromJson?)

private def hasTableRo (tx : ReadOnlyTx) (rel : String) : IO Bool :=
  (· == "t") <$> tx.query s!"SELECT to_regclass('{rel}') IS NOT NULL"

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

private def readPoolLineage (tx : Tx) : IO String :=
  tx s!"SELECT encode(uuid_send(lineage), 'hex') FROM {ResourceReservedPostgres.table}.pool WHERE singleton" true

private def installHistory (source writer : Tx) (c : PostgresAdmission.Identity.Config)
    (mode : ResourceReservedPostgres.Mode) (idempotent : Bool := false) : IO Unit := do
  let run (tx : Tx) (rel : String) (act : IO Unit) : IO Unit := do
    if !idempotent || !(← hasTableRo tx.toReadOnly rel) then act
  run source "hydra_jobset_run_registry.runs" <| match c.allocation with
    | none => discard <| PostgresJobsetRunRegistry.openWith source
    | some a => discard <| PostgresJobsetRunRegistry.openAssigned source a
  run source "hydra_realization_registration.bindings" <| discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
  run source "hydra_jobset_run_registry.queue_origin" (provisionSource source c)
  run writer s!"{ResourceReservedPostgres.table}.registration_cursor" (provisionLedger source writer c mode)
  run writer "hydra_grant_proposals.scopes" (provisionCaller source writer c mode)
  run writer s!"{ResourceReservedPostgres.table}.proposal_enrollment" (provisionEnrollment source writer c mode)

private def setupResult {Issue Term : Type} (encodeTerm : Term → Json)
    (c : Config Issue) (grouped : Bool) (fleet : FleetHandle) (e d : PostgresAdmission.Identity.Config)
    (elastic election : Bool) (term : Option Term := none) (workerBarrier : Bool := false) : Json :=
  let receipt config reg wr range :=
    if grouped then ((historyJson config range).setObjVal! "registry" (toJson (reg : ServiceTarget))).setObjVal! "ledger" (toJson (wr : ServiceTarget))
    else historyJson config range
  let pins := Json.mkObj [("evaluator", receipt e c.source c.ledger c.invocationRange),
    ("destination", receipt d c.managed c.managed none), ("wireHistory", toJson fleet.wireHistory),
    ("scope", toJson fleet.scope), ("evaluationPlacement", toJson c.evaluationPlacement), ("rule", toJson c.rule)]
  let pins := c.evaluationGroupBudget.elim pins (pins.setObjVal! "evaluationGroupBudget" <| toJson ·)
  let result := Json.mkObj [("project", toJson c.project), ("jobset", toJson c.jobset),
    ("host", toJson c.host), ("port", toJson c.port), ("managedWarmQueue", pins)]
  if !elastic then term.elim result (fun t => result.setObjVal! "controllerTerm" (encodeTerm t)) else
    let g := if grouped then
      let g := result.setObjVal! "groupedManaged" true
      if c.reserveWhileCold.getD false then g.setObjVal! "reserveWhileCold" true else g
    else result.setObjVal! "reserveWhileCold" true
    let base := if election then g.setObjVal! "scalerElection" true else g
    if workerBarrier then base.setObjVal! "workerActivationBarrier" true else base

-- Json.obj is already a sorted map; compress traverses those keys in order.
private def canonicalIntentBytes (kind : String) (raw : Json) : ByteArray :=
  (Json.mkObj [("kind", toJson kind), ("intent", raw)]).compress.toUTF8

private local instance : Lean.ToJson RegistrationOrigin where
  toJson o := Json.mkObj [("evaluation", toJson o.evaluation), ("realization", toJson o.realization)]
private local instance : Lean.FromJson RegistrationOrigin where
  fromJson? j := do return ⟨← j.getObjValAs? String "evaluation", ← j.getObjValAs? String "realization"⟩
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
  evalOrigin : RegistrationOrigin
  destOrigin : Option RegistrationOrigin := none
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
    (plannedOrigin : RegistrationOrigin) (idempotent : Bool := false) : IO PostgresAdmission.Identity.Config := do
  let table := ResourceReservedPostgres.table
  let pin ← if idempotent && (← hasTableRo ledger.toReadOnly s!"{table}.pool") then do
      let raw ← readPoolLineage ledger
      let binding := ResourceReservedPostgres.poolBinding "evaluation" (capacity.qsort (·.name < ·.name)) .ordinary
      let (_, guarded) := ResourceReservedPostgres.pinned ledger (ResourceReservedPostgres.bytes binding) raw false
      pure (⟨table, raw, discard (guarded "SELECT 1" true)⟩ : LedgerLineage)
    else do
      let some p := (← ResourceReservedPostgres.openWith ledger "evaluation" capacity).authority.lineage
        | throw (IO.userError "missing evaluator pin")
      pure p
  let e : PostgresAdmission.Identity.Config := ⟨pin, plannedOrigin,
    "evaluation", capacity, #[(toJson (c.project, c.jobset)).compress], none, alloc⟩
  installHistory source ledger e .ordinary idempotent
  return e

private def finishEvaluatorProvision {ε : Type} (source ledger : Tx) (e : PostgresAdmission.Identity.Config)
    (routes : Array (Endpoint ε)) (idempotent : Bool := false) : IO Unit := do
  unless idempotent && (← hasTableRo ledger.toReadOnly s!"{ResourceReservedPostgres.table}.held_cursor") do
    NamedEvaluationConsumer.Postgres.provision source ledger e routes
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
  checkOne "source" planned.srcIdentity planned.srcOid srcInfo; checkOne "ledger" planned.ledIdentity planned.ledOid ledInfo; checkOne "managed" planned.manIdentity planned.manOid manInfo

private def requireLegacyPrecommitted (kind : String) (planned : PlannedPins)
    (srcPre ledPre : Option (Bool × Option PlannedPins)) : IO Unit := do
  if planned.srcOid.isNone && srcPre.isNone then throw (IO.userError s!"cannot continue {kind}: legacy precommitted intent lacks source database OID for uninitialized target")
  if planned.ledOid.isNone && ledPre.isNone then throw (IO.userError s!"cannot continue {kind}: legacy precommitted intent lacks ledger database OID for uninitialized target")

private def precommittedMatches (expected : PlannedPins) : Option (Bool × Option PlannedPins) → Bool
  | none => true | some (_, some q) => q == expected | some (_, none) => false

private def precommitIntent (tx : WriteTx) (kind : String) (raw : Json) (planned : PlannedPins) : IO Unit :=
  recordHashedRecord tx "hydra_installation_intent" "precommitted" "planned_pins"
    "retain_precommitted_intents" "immutable precommitted installation intent"
    kind raw (toJson planned).compress s!"conflicting precommitted installation intent for {kind}" (createSchema := true)

private def readPrecommittedRo (tx : ReadOnlyTx) (kind : InstallKind) (raw : Json)
    (allowExistingApp : Bool := false) : IO (Option (Bool × Option PlannedPins)) := do
  let hasApp := (← tx.query "SELECT EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_') AND nspname <> 'hydra_installation_intent')") == "t"
  unless ← hasTableRo tx "hydra_installation_intent.precommitted" do return if hasApp && !allowExistingApp then some (true, none) else none
  let some plannedRaw ← lookupHashedRecordRo tx "hydra_installation_intent.precommitted" "planned_pins" kind.label raw
      s!"precommitted installation intent mismatch for {kind.label}" | do
    if !allowExistingApp && ((← tx.query "SELECT count(*) FROM hydra_installation_intent.precommitted") != "0" || hasApp) then
      throw (IO.userError s!"foreign or conflicting precommitted installation intent for {kind.label}")
    return none
  return some (hasApp, some (← IO.ofExcept ((Json.parse plannedRaw).bind Lean.fromJson?)))

-- The first effect of an attachment is on managed, *before* either lane
-- database has a schema. Hash lookup alone cannot certify an unused pair:
-- a changed request has a different hash. Other lanes may share managed.
private def excludeConflictingAttachment (tx : ReadOnlyTx) (source ledger : ServiceTarget)
    (src led : DbIdentity × Nat) (original : Option Json) : IO Unit := do
  unless ← hasTableRo tx "hydra_installation_intent.precommitted" do return
  -- Only inspection or explicit continuation may consult an original
  -- request. Freshness depends on the targets, never the proposed policy.
  let exclude := match original with
    | none => ""
    | some raw => s!"AND intent_json <> {(PgHex.ofBytes (canonicalIntentBytes "attach-group" raw)).sqlBytea}"
  let targets := s!"({sqlText (toJson source).compress}::jsonb, {sqlText (toJson ledger).compress}::jsonb)"
  let matchesDb (id : DbIdentity × Nat) (key : String) : String :=
    s!"(p->'{key}Identity'->>'sysId' = {sqlText id.1.sysId} AND
         (p->'{key}Identity'->>'db' = {sqlText id.1.db} OR p->>'{key}Oid' = '{id.2}'))"
  let conflicts ← tx.query s!"SELECT EXISTS (
    SELECT FROM (SELECT planned_pins::jsonb p, convert_from(intent_json,'UTF8')::jsonb->'intent' prior
        FROM hydra_installation_intent.precommitted WHERE kind='attach-group' {exclude}) candidates
    WHERE {matchesDb src "src"} OR {matchesDb src "led"} OR {matchesDb led "src"} OR {matchesDb led "led"}
       OR prior->'source' IN {targets}
       OR prior->'ledger' IN {targets})"
  unless conflicts == "f" do throw (IO.userError "conflicting precommitted attachment for these targets")

private def checkPlannedMatch (kind : String) (p : PlannedPins) (srcInfo ledInfo manInfo : DbIdentity × Nat)
    (srcPre ledPre : Option (Bool × Option PlannedPins)) (mismatchMsg : String) : IO Unit := do
  verifyPlannedIdentities p srcInfo ledInfo manInfo
  unless precommittedMatches p srcPre && precommittedMatches p ledPre do throw (IO.userError mismatchMsg)
  requireLegacyPrecommitted kind p srcPre ledPre

private def verifyPrecommittedRo (ro : TripleReadOnly) (kind : InstallKind) (raw : Json) (srcInfo ledInfo manInfo : DbIdentity × Nat) :
    IO (PlannedPins × Option (Bool × Option PlannedPins) × Option (Bool × Option PlannedPins)) := do
  let some (_, some p) ← readPrecommittedRo ro.managed kind raw (allowExistingApp := kind == .attachGroup)
    | throw (IO.userError s!"cannot continue {kind.label}: missing matching precommitted installation intent on managed")
  let (srcPre, ledPre) := (← readPrecommittedRo ro.source kind raw, ← readPrecommittedRo ro.ledger kind raw)
  checkPlannedMatch kind.label p srcInfo ledInfo manInfo srcPre ledPre
    s!"cannot continue {kind.label}: conflicting or unrecorded partial schemas on source or ledger"
  return (p, srcPre, ledPre)

private def resumePrecommitted (w : TripleWrite) (kind : InstallKind) (raw : Json) (srcInfo ledInfo manInfo : DbIdentity × Nat) : IO PlannedPins := do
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

private def distinctDbIds (s l m : DbIdentity) : Bool :=
  [(s.sysId, s.db), (l.sysId, l.db), (m.sysId, m.db)].allDistinct

private def checkDistinctThreeRo (ro : TripleReadOnly) : IO ((DbIdentity × Nat) × (DbIdentity × Nat) × (DbIdentity × Nat)) := do
  let (s, l, m) := (← inspectIdentityRo ro.source, ← inspectIdentityRo ro.ledger, ← inspectIdentityRo ro.managed)
  unless distinctDbIds s.1 l.1 m.1 do throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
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
  unless distinctDbIds srcId ledId manId do
    throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  let queueJson ← IO.ofExcept (receiptJson.getObjVal? "managedWarmQueue")
  let normalizeTargets (key : String) (reg led : ServiceTarget) : IO Json := do
    let item ← IO.ofExcept (queueJson.getObjVal? key)
    return if grouped then item
      else (item.setObjVal! "registry" (toJson reg)).setObjVal! "ledger" (toJson led)
  let evalJson ← normalizeTargets "evaluator" c.source c.ledger
  let destJson ← normalizeTargets "destination" c.managed c.managed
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

private def tryVerifySavedReceiptRo {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (ro : TripleReadOnly) (c : Config Issue) (kind : String)
    (raw : Json) (verifyJournal : Bool) : IO (Option String) := do
  let some saved ← lookupSavedReceiptRo ro.managed kind raw | return none
  verifyRecoveredReceiptRo hooks psql ro c saved verifyJournal
  return some saved

private def checkAttachBarrierRo {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (ro : TripleReadOnly) (c : Config Issue) (election : Bool) : IO Bool := do
  let hasBarrier ← hooks.hasActivationBarrierRo ro.managed
  if c.workerActivationBarrier.any (· != hasBarrier) then throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
  let effectiveBarrier := c.workerActivationBarrier.getD hasBarrier
  if effectiveBarrier && !election then throw (IO.userError "workerActivationBarrier requires groupedManaged and scalerElection")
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
  let some destPin := (← hooks.reopenFleet manTx fleet firstClaimant).1 | throw (IO.userError "missing destination pin")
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
  let distinct := distinctDbIds srcInfo.1 ledInfo.1 manInfo.1
  if (continuing || kind == .attachGroup) && !distinct then throw (IO.userError "source, ledger, and managed must refer to three distinct databases")
  if continuing then if let some savedReceipt ← tryVerifySavedReceiptRo hooks psql ro c kind.label raw verifyJournal then
    return ⟨c, raw, continuing, verifyJournal, grouped, destLimits, offer, capacity, routes, alloc, destination, (srcInfo, ledInfo, manInfo), some savedReceipt, false⟩
  if verifyJournal then hooks.verifyLiveJournal c.host c.port.toUInt16 (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
  let checkFresh (exp : List Bool) (msg : String) : IO Unit := do
    let dbs ← [ro.source, ro.ledger, ro.managed].mapM inspectRo
    unless (dbs.map Prod.fst).allDistinct && dbs.map Prod.snd == exp do throw (IO.userError msg)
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
      unless distinct do throw (IO.userError "expected three distinct fresh databases without Hydra schemas")
      checkFresh [false, false, false] "expected three distinct fresh databases without Hydra schemas"
    pure wb
  | .attachGroup, .existing existing election =>
    let manTx := ro.managed.asTransaction "managed"
    match ← GroupEvaluationBudget.Postgres.hasGroupPool manTx, c.evaluationGroupBudget with
    | false, none | true, some _ => pure ()
    | true, none => throw (IO.userError "managed fleet has a shared evaluation group budget; evaluationGroupBudget is required")
    | false, some _ => throw (IO.userError "managed fleet does not have a shared evaluation group budget pool")
    excludeConflictingAttachment ro.managed c.source c.ledger srcInfo ledInfo (if continuing then some raw else none)
    let effectiveBarrier ← checkAttachBarrierRo hooks ro c election
    if continuing then discard <| verifyPrecommittedRo ro kind raw srcInfo ledInfo manInfo
    else checkFresh [false, false, true] "expected two fresh evaluator databases and one existing managed fleet database"
    let (fleet, _, _) ← reopenExistingManaged hooks manTx c existing destLimits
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
      evalOrigin
      srcIdentity := some srcInfo.1, ledIdentity := some ledInfo.1, manIdentity := some manInfo.1
      srcOid := some srcInfo.2, ledOid := some ledInfo.2, manOid := some manInfo.2 }
    let p : PlannedPins ← match kind with
      | .setup =>
        let destOrigin ← freshOrigin
        pure { base with
          destOrigin := some destOrigin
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
  let hasMan (rel : String) : IO Bool := if pf.continuing then hasTableRo w.toReadOnly.managed rel else pure false
  let receipt ← match kind, pf.destination with
  | .setup, .fresh policy admission =>
    let some destOrigin := planned.destOrigin | throw (IO.userError "missing planned destination origin")
    let some wireHistory := planned.wireHistory | throw (IO.userError "missing planned wire history")
    let some scope := planned.scope | throw (IO.userError "missing planned scope")
    let e ← installEvaluatorHistory source ledger c pf.capacity pf.alloc planned.evalOrigin pf.continuing
    let who := pf.offer.claimant
    let fresh : FleetHandle := ⟨"", wireHistory, scope, "warm", pf.destLimits, claimants⟩
    let (fleet, term) ← if ← hasMan s!"{table}.pool" then pure ({ fresh with history := ← readPoolLineage managed }, none)
      else match policy with
      | .elastic el wb => pure (← hooks.provisionElastic managed fresh el wb, none)
      | .controlled i => hooks.provisionControlled managed fresh i
    let (some destination, heldEmpty) ← hooks.reopenFleet managed fleet who | throw (IO.userError "missing destination pin")
    let d : PostgresAdmission.Identity.Config := ⟨destination, destOrigin, "warm", pf.destLimits, #[], admission, none⟩
    installHistory managed managed d .managedWarm pf.continuing
    let verify ← if pf.grouped then do
      let link : ManagedWarm.GroupLink := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
      ManagedWarm.installGroup link (idempotent := pf.continuing)
      if let some budget := c.evaluationGroupBudget then
        GroupEvaluationBudget.Postgres.setupProvision w.managedService.session fleet.wireHistory fleet.scope budget
          c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
      pure (ScheduledObservation.verifyGroup link)
    else do
      let link : ManagedWarm.Link := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope, who⟩, c.rule⟩
      unless pf.continuing && (← hasTableRo w.toReadOnly.ledger s!"{table}.report_policy") do ManagedWarm.install link
      pure (ScheduledObservation.verifyTransfer link)
    let role := if pf.grouped then HeldRound.Role.realization firstRealization lastRealization claimants
      else NamedRealizationConsumer.Postgres.ManagedWarm.role who
    unless ← hasMan s!"{table}.held_cursor" do HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool pf.destLimits #[role] .managedWarm
    unless ← hasMan "hydra_executor_directory.roles" do hooks.provisionDirectory managed "hydra_resource_reserved" fleet.wireHistory fleet.scope
    verify; finishEvaluatorProvision source ledger e pf.routes pf.continuing
    discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, pf.destLimits, .managedWarm⟩ 1
    hooks.verifyDirectoryEmpty managed "hydra_resource_reserved" fleet.wireHistory fleet.scope claimants
    match policy with
    | .elastic _ _ =>
      unless ← heldEmpty do throw (IO.userError "expected no holds")
      for cl in claimants do unless ← hooks.fleetAdmittedNone managed fleet cl do throw (IO.userError "expected a closed worker")
    | .controlled _ => hooks.verifyControlledClosed managed fleet who term
    let (elastic, election, wb) := match policy with | .elastic el wb => (true, el, wb) | .controlled _ => (false, false, false)
    pure (setupResult hooks.encodeTerm c pf.grouped fleet e d elastic election term wb)
  | .attachGroup, .existing existing election =>
    let (fleet, d, _) ← reopenExistingManaged hooks managed c existing pf.destLimits
    hooks.verifyDirectoryReadable managed "hydra_resource_reserved" fleet.wireHistory fleet.scope
    let e ← installEvaluatorHistory source ledger c pf.capacity pf.alloc planned.evalOrigin pf.continuing
    let link : ManagedWarm.GroupLink := ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
    ManagedWarm.installGroup link (idempotent := pf.continuing)
    GroupEvaluationBudget.Postgres.attachEnroll managed w.managedService.session fleet.wireHistory fleet.scope
      c.evaluationGroupBudget c.project c.jobset e.pin.identity e.origin.evaluation pf.alloc
    ScheduledObservation.verifyGroup link; finishEvaluatorProvision source ledger e pf.routes pf.continuing
    let hasBarrier ← hooks.hasActivationBarrierRo w.toReadOnly.managed
    unless hasBarrier == pf.workerBarrier do throw (IO.userError "workerActivationBarrier mismatch on existing managed fleet")
    pure (setupResult hooks.encodeTerm c true fleet e d true election none hasBarrier)
  recordInstallationReceipt w.managedTx.toWrite kind.label pf.raw receipt
  if pf.verifyJournal then verifyRecoveredReceiptRo hooks psql w.toReadOnly c receipt.compress true
  return receipt

private def preflightAndApply {ε Issue Term : Type} {kind : InstallKind} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (c : Config Issue) (raw : Json) (continuing verifyJournal grouped : Bool)
    (destLimits : Array ResourceReservation.Limit) (offer : NamedEvaluationMaterialization.Placement)
    (evalLimits : Option Json) (alloc : Option JobsetRunRegistry.Assignment) (dest : DestinationMode Issue kind)
    (reportUnconfirmed : Bool := false) : IO Json := do
  let capacity ← evaluatorLimits c evalLimits
  let routes ← hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16
  let w := TripleWrite.ofTargets psql c
  let ro := w.toReadOnly
  let act := do
    let pf ← preflightDb (kind := kind) hooks psql ro c raw continuing verifyJournal grouped destLimits offer capacity routes alloc dest
    applyInstall hooks psql w pf
  if reportUnconfirmed then
    try act catch error =>
      reportRo "source" ro.source; reportRo "ledger" ro.ledger; reportRo "managed" ro.managed
      throw (IO.userError s!"Installation unconfirmed. Inspect all three databases before recovery. {error}")
  else act

-- The validation-only commands return before opening a database, while
-- using the same evaluation limit and endpoint decoders as preflightAndApply.
private def checkRoute {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term) (c : Config Issue)
    (evalLimits : Option Json) : IO Unit := do
  for target in [c.source, c.ledger, c.managed] do target.validate
  discard <| evaluatorLimits c evalLimits
  discard <| hooks.evaluatorRoutes c.rule.authority c.evaluationPlacement.claimant c.host c.port.toUInt16

private def runFreshSetup {ε Issue Term : Type} (hooks : SetupHooks ε Issue Term)
    (psql : System.FilePath) (c : Config Issue) (raw : Json) (continuing verifyJournal : Bool)
    (validateOnly : Bool := false) : IO Json := do
  let grouped ← IO.ofExcept (groupedSetup c raw)
  if let some budget := c.evaluationGroupBudget then
    unless grouped && c.invocationRange.isSome do
      throw (IO.userError "evaluationGroupBudget requires groupedManaged and a disjoint invocationRange")
    discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  let (election, realLimits, evalLimits) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
      Hydra.Config.fieldD fields "scalerElection" false
  let policy ← provisionMode hooks c election grouped
  if continuing then if let .controlled (some _) := policy then
    throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
  let destLimits ← realizationLimits c realLimits grouped
  let offer ← validateSetup hooks c grouped destLimits
  let admission ← IO.ofExcept (hooks.provisionManagedAdmission raw offer.worker offer.claimant offer.profile)
  let alloc ← IO.ofExcept (c.invocationRange.mapM (·.assignment))
  if validateOnly then
    checkRoute hooks c evalLimits
    return .null
  preflightAndApply (kind := .setup) hooks psql c raw continuing verifyJournal grouped
    destLimits offer evalLimits alloc (.fresh policy admission) (reportUnconfirmed := !continuing)

private def runAttachGroup {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term)
    (psql path : System.FilePath) (continuing verifyJournal : Bool)
    (validateOnly : Bool := false) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let (c, grouped, existing, evalLimits, election) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun _ c g ex el => (c, g, ex, fields.get? "evaluationResourceLimits", el)) <$>
      (match fields.get? "workerActivationBarrier" with
       | some .null => .fail (setupRefusalStyle.unsupportedKey "workerActivationBarrier") | _ => .ok ()) <*>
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
  IO.ofExcept (checkGroupedRule c.rule)
  if let some budget := c.evaluationGroupBudget then discard <| GroupEvaluationBudget.Postgres.validatePolicy budget
  if validateOnly then return ← checkRoute hooks c evalLimits
  let out ← preflightAndApply (kind := .attachGroup) hooks psql c raw continuing verifyJournal true
    destLimits offer evalLimits (some alloc) (.existing existing election)
  IO.println out.compress

/-- One read-only statement per fixed logical service. No partial output, no
cross-database snapshot or authority to continue setup or release a charge. -/
private def inspectFleet (psql file : System.FilePath) : IO Unit := do
  let services := ["source_a", "ledger_a", "journal_a", "source_b", "ledger_b", "journal_b", "managed"]
  let rows ← services.mapM fun name => do
    let svc : Hydra.Sql.Postgres.Service := ⟨psql, file, name⟩
    let raw ← svc.observation.query "SELECT evidence FROM hydra_fleet_observer.snapshot"
    let row ← IO.ofExcept (Json.parse raw)
    let pins ← IO.ofExcept (row.getObjVal? "installation")
    let id : DbOidRow ← IO.ofExcept (Lean.fromJson? pins)
    let kind ← IO.ofExcept (pins.getObjValAs? String "kind")
    unless kind == (name.takeWhile (· != '_')).toString do
      throw (IO.userError s!"wrong fleet database kind for {name}")
    return ((id.sysId, id.oid), (name, row))
  unless (rows.map Prod.fst).allDistinct do throw (IO.userError "aliased fleet databases")
  let report := Json.mkObj (rows.map Prod.snd)
  let pin (service field : String) : IO String := IO.ofExcept do
    let installation ← (← report.getObjVal? service).getObjVal? "installation"
    installation.getObjValAs? String field
  for lane in ["a", "b"] do
    unless (← pin ("source_" ++ lane) "ledgerHistory") == (← pin ("ledger_" ++ lane) "lineage") do
      throw (IO.userError s!"crossed source and ledger for lane {lane}")
  if (← pin "journal_a" "authority") == (← pin "journal_b" "authority") then
    throw (IO.userError "aliased journal authorities")
  IO.println report.compress

inductive SetupCommand where
  | validate (psql path : System.FilePath) (kind : InstallKind)
  | inspectFleet (psql file : System.FilePath)
  | setup (psql path : System.FilePath) (verifyJournal : Bool)
  | attachGroup (psql path : System.FilePath) (verifyJournal : Bool)
  | expandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool)
  | recoverReceipt (psql path : System.FilePath) (kind : String) (verifyJournal : Bool)
  | inspectInstallation (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)
  | continueSetup (psql path : System.FilePath) (kind : InstallKind) (verifyJournal : Bool)

def executeCommand {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term) :
    SetupCommand → IO Unit
  | .validate psql path .setup => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    discard <| runFreshSetup hooks psql c raw false false true
  | .validate psql path .attachGroup => runAttachGroup hooks psql path false false true
  | .inspectFleet psql file => inspectFleet psql file
  | .attachGroup psql path verifyJournal => runAttachGroup hooks psql path false verifyJournal
  | .recoverReceipt psql path kind verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := (TripleWrite.ofTargets psql c).toReadOnly
    unless ← hasTableRo ro.managed s!"{ResourceReservedPostgres.table}.installation_receipts" do
      throw (IO.userError s!"installation receipt table missing for {kind} recovery")
    let some savedReceipt ← tryVerifySavedReceiptRo hooks psql ro c kind raw verifyJournal
      | throw (IO.userError s!"no installation receipt recorded for {kind} intent")
    IO.println savedReceipt
  | .inspectInstallation psql path kind verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := (TripleWrite.ofTargets psql c).toReadOnly
    let (srcInfo, ledInfo, manInfo) ← checkDistinctThreeRo ro
    if let some savedReceipt ← tryVerifySavedReceiptRo hooks psql ro c kind.label raw verifyJournal then
      IO.println (Json.mkObj [("status", Json.str "committed"), ("kind", Json.str kind.label), ("resumable", toJson false), ("receipt", ← IO.ofExcept (Json.parse savedReceipt))]).compress
      return
    if kind == .attachGroup then
      excludeConflictingAttachment ro.managed c.source c.ledger srcInfo ledInfo (some raw)
      discard <| checkAttachBarrierRo hooks ro c (← strictBoolFlag raw "scalerElection")
    if kind == .setup && c.issue.isSome && !(c.reserveWhileCold.getD false) && !(← strictBoolFlag raw "groupedManaged") then
      throw (IO.userError "cannot continue setup for leased controlled intake; controllerTerm is not persisted in precommitted intent")
    let (srcPre, ledPre) := (← readPrecommittedRo ro.source kind raw, ← readPrecommittedRo ro.ledger kind raw)
    let foreignMsg := s!"foreign, conflicting, or unrecorded partial Hydra schemas without matching precommitted intent for {kind.label}"
    match ← readPrecommittedRo ro.managed kind raw (allowExistingApp := kind == .attachGroup) with
    | some (_, some planned) =>
      checkPlannedMatch kind.label planned srcInfo ledInfo manInfo srcPre ledPre foreignMsg
      if verifyJournal then hooks.verifyLiveJournal c.host c.port.toUInt16 (← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority))
      IO.println (Json.mkObj [("status", Json.str "interrupted_precommit"), ("kind", Json.str kind.label), ("resumable", toJson true)]).compress
    | some (_, none) => throw (IO.userError foreignMsg)
    | none =>
      if srcPre.isSome || ledPre.isSome then throw (IO.userError foreignMsg)
      IO.println (Json.mkObj [("status", Json.str "uninitialized"), ("kind", Json.str kind.label), ("resumable", toJson false)]).compress
  | .continueSetup psql path .attachGroup verifyJournal => runAttachGroup hooks psql path true verifyJournal
  | .continueSetup psql path .setup verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    let ro := (TripleWrite.ofTargets psql c).toReadOnly
    discard <| checkDistinctThreeRo ro
    if let some savedReceipt ← tryVerifySavedReceiptRo hooks psql ro c "setup" raw verifyJournal then
      IO.println savedReceipt; return
    IO.println (← runFreshSetup hooks psql c raw true verifyJournal).compress
  | .expandGroup psql path allowNew => do
    let cfg : GroupExpansion.Config ← IO.ofExcept (Lean.fromJson? (← Hydra.Cli.parseJsonFile path))
    let cfg := if allowNew then { cfg with allowNewResourceNames := true } else cfg
    IO.println (← GroupExpansion.expandGroup psql cfg (fun lim => (hooks.encodeOffer lim).validateRule)).compress
  | .setup psql path verifyJournal => do
    let (raw, c) ← loadSetup (Issue := Issue) path
    IO.println (← runFreshSetup hooks psql c raw false verifyJournal).compress

def runMainWith {ε Issue Term : Type} [Lean.FromJson Issue] (hooks : SetupHooks ε Issue Term)
    (usage : String) (parseArgs : List String → Except String SetupCommand)
    (args : List String) : IO Unit :=
  Hydra.Cli.dispatchWrappedUnitAt 1 usage parseArgs (fun cmd =>
    try executeCommand hooks cmd finally Hydra.Sql.Postgres.closePool) args

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Setup
