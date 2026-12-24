module

import HydraDirectoryPostgres.ExecutorDirectory
import HydraFoundation.Cli
import HydraFoundation.Distinct
import HydraQueuePostgres.NamedRealizationConsumer.ManagedWarm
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
  controlledIntake : Option Bool := none
  controllerTerm : Option Json := none
  issue : Option WarmPool.Postgres.Managed.Intake.Lease.Issue := none
  invocationRange : Option NamedEvaluationMaterialization.Postgres.ScheduledConfig.RangePin := none
  deriving Lean.FromJson

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 1⟩]

private inductive Mode where
  | elastic (election : Bool)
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
    | "rule" | "groupedManaged" | "reserveWhileCold" | "scalerElection" | "invocationRange" => pure ()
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
  if election && !elastic then
    throw (IO.userError "scalerElection requires reserveWhileCold")
  if elastic && c.issue.isSome then
    throw (IO.userError "issue conflicts with reserveWhileCold")
  unless c.controlledIntake.all (· == !elastic) do
    throw (IO.userError "controlledIntake must agree with the chosen setup mode")
  unless c.issue.all (·.valid) do throw (IO.userError "invalid initial controller identity")
  return if elastic then .elastic election else .controlled c.issue

-- Each evaluator grant charges the full placement until settlement. An
-- authorized replacement may overlap its predecessor without releasing it.
private def evaluatorLimits (c : Setup) (input : Option Json) :
    IO (Array ResourceReservation.Limit) := do
  let demand := c.evaluationPlacement.demand
  let some value := input | do
    unless demand == #[⟨"cpu", 1⟩] do throw (IO.userError "expected one CPU for the evaluator")
    return limits
  let configured : Array ResourceReservation.Limit ← IO.ofExcept (Lean.fromJson? value)
  unless toJson configured == value do throw (IO.userError "expected named evaluation resource limits")
  ResourceReservedPostgres.validateLimits "evaluation" configured
  discard <| IO.ofExcept (ResourceReservation.Binding.encode ⟨"", demand⟩)
  unless demand.all (fun charge =>
      configured.any (fun bound => charge.name == bound.name && charge.units ≤ bound.maximum)) do
    throw (IO.userError "evaluation placement exceeds configured limits")
  return configured.qsort (fun a b => a.name < b.name)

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
  let configured : Array ResourceReservation.Limit ← IO.ofExcept (Lean.fromJson? value)
  unless toJson configured == value do
    throw (IO.userError "expected named realization resource limits")
  ResourceReservedPostgres.validateLimits "warm" configured
  return configured.qsort (fun a b => a.name < b.name)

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
    (mode : ResourceReservedPostgres.Mode) : IO Unit := do
  match c.allocation with
  | none => discard <| PostgresJobsetRunRegistry.openWith source
  | some a => discard <| PostgresJobsetRunRegistry.openAssigned source a
  discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
  provisionSource source c
  provisionLedger source writer c mode
  provisionCaller source writer c mode
  provisionEnrollment source writer c mode

private def setupResult (c : Setup) (grouped : Bool) (fleet : WarmPool.Postgres.Config)
    (e d : Config) (elastic election : Bool)
    (term : Option WarmPool.Postgres.Managed.Intake.Lease.Term := none) : Json :=
  let receipt config registry writer range :=
    if grouped then ((history config range).setObjVal! "registry" (toJson (registry : ServiceTarget))).setObjVal!
      "ledger" (toJson (writer : ServiceTarget))
    else history config range
  let pins := Json.mkObj [("evaluator", receipt e c.source c.ledger c.invocationRange),
    ("destination", receipt d c.managed c.managed none),
    ("wireHistory", toJson fleet.wireHistory), ("scope", toJson fleet.scope),
    ("evaluationPlacement", toJson c.evaluationPlacement), ("rule", toJson c.rule)]
  let result := Json.mkObj [("project", toJson c.project), ("jobset", toJson c.jobset),
    ("host", toJson c.host), ("port", toJson c.port), ("managedWarmQueue", pins)]
  if elastic then
    let pins :=
      if grouped then
        let g := result.setObjVal! "groupedManaged" true
        if c.reserveWhileCold.getD false then g.setObjVal! "reserveWhileCold" true else g
      else result.setObjVal! "reserveWhileCold" true
    if election then pins.setObjVal! "scalerElection" true else pins
  else term.elim result (fun t => result.setObjVal! "controllerTerm" (toJson t))

private def evaluatorRoutes (c : Setup) :
    IO (Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) := do
  let id ← IO.ofExcept (Hydra.Evaluator.JournalAuthority.parse c.rule.authority)
  return #[Endpoint.bound (Protected.grpc id c.evaluationPlacement.claimant ⟨c.host, c.port.toUInt16, 10000⟩)]

private def installEvaluatorHistory (source ledger : Tx) (c : Setup)
    (capacity : Array ResourceReservation.Limit) (alloc : Option JobsetRunRegistry.Assignment) :
    IO Config := do
  let evaluator ← ResourceReservedPostgres.openWith ledger "evaluation" capacity
  let some pin := evaluator.authority.lineage | throw (IO.userError "missing evaluator pin")
  let scope := (toJson (c.project, c.jobset)).compress
  let e : Config := ⟨pin, ← freshOrigin, "evaluation", capacity, #[scope], none, alloc⟩
  installHistory source ledger e .ordinary
  return e

private def finishEvaluatorProvision (source ledger : Tx) (e : Config)
    (routes : Array (Endpoint Hydra.Evaluator.Grpc.Start.Error)) : IO Unit := do
  NamedEvaluationConsumer.Postgres.provision source ledger e routes
  discard <| HeldRound.Postgres.Cursor.openSource ledger
    ⟨NamedEvaluationConsumer.Postgres.role routes, e.pin, e.pool, e.limits, .ordinary⟩ 1

private partial def canonicalizeJson : Json → Json
  | .obj fields =>
    let sorted := fields.toArray.qsort (fun a b => a.1 < b.1)
    Json.mkObj (sorted.toList.map fun (k, v) => (k, canonicalizeJson v))
  | .arr items => Json.arr (items.map canonicalizeJson)
  | other => other

private def canonicalIntentBytes (kind : String) (raw : Json) : ByteArray :=
  (Json.mkObj [("kind", toJson kind), ("intent", canonicalizeJson raw)]).compress.toUTF8

private def ensureInstallationReceiptsTable (tx : Tx) : IO Unit := do
  let table := ResourceReservedPostgres.table
  let sql := s!"
    CREATE TABLE IF NOT EXISTS {table}.installation_receipts (
      intent_hash text PRIMARY KEY,
      kind text NOT NULL,
      intent_json bytea NOT NULL,
      receipt_json text NOT NULL);
    DO $inst_rec_trig$ BEGIN
      IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_trigger
          WHERE tgname = 'retain_installation_receipts' AND tgrelid = '{table}.installation_receipts'::regclass) THEN
        CREATE OR REPLACE FUNCTION {table}.retain_installation_receipts() RETURNS trigger LANGUAGE plpgsql AS $keep$
        BEGIN RAISE EXCEPTION 'immutable installation receipt'; END $keep$;
        CREATE TRIGGER retain_installation_receipts BEFORE UPDATE OR DELETE OR TRUNCATE
          ON {table}.installation_receipts FOR EACH STATEMENT EXECUTE FUNCTION {table}.retain_installation_receipts();
      END IF;
    END $inst_rec_trig$;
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
    'present', EXISTS (SELECT FROM pg_namespace WHERE starts_with(nspname,'hydra_')))" true
  let obj ← IO.ofExcept (Json.parse result)
  let db ← IO.ofExcept (obj.getObjValAs? String "db")
  let sysId ← IO.ofExcept (obj.getObjValAs? String "sysId")
  let present ← IO.ofExcept (obj.getObjValAs? Bool "present")
  unless present do
    throw (IO.userError s!"{role} database {toJson db} is missing Hydra schemas")
  return (db, sysId, present)

private def sameTarget (a b : ServiceTarget) : Bool :=
  a.service == b.service && a.serviceFile == b.serviceFile

private def verifyRecoveredReceipt (psql : System.FilePath) (c : Setup) (savedReceipt : String) : IO Unit := do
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
  unless sameTarget scheduledCfg.evaluator.registry c.source &&
      sameTarget scheduledCfg.evaluator.ledger c.ledger &&
      sameTarget scheduledCfg.destination.registry c.managed &&
      sameTarget scheduledCfg.destination.ledger c.managed do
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

private def recoverReceipt (psql path : System.FilePath) (kind : String) : IO Unit := do
  let raw ← Hydra.Cli.parseJsonFile path
  let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
  let tx := (c.managed.connection psql).transaction
  let table := ResourceReservedPostgres.table
  let intentHex := Hydra.Sql.encodeBlob (canonicalIntentBytes kind raw)
  let kindHex := Hydra.Sql.encodeBlob kind.toUTF8
  let existsReply ← tx s!"SELECT CASE WHEN to_regclass('{table}.installation_receipts') IS NULL THEN 'missing' ELSE 'present' END" true
  unless existsReply == "present" do
    throw (IO.userError s!"installation receipt table missing for {kind} recovery")
  let rowReply ← tx s!"
    SELECT COALESCE((
      SELECT json_build_object(
        'kindMatch', kind = convert_from(decode('{kindHex}', 'hex'), 'UTF8'),
        'intentMatch', intent_json = decode('{intentHex}', 'hex'),
        'receipt', receipt_json)::text
      FROM {table}.installation_receipts
      WHERE intent_hash = encode(sha256(decode('{intentHex}', 'hex')), 'hex')), 'missing')" true
  if rowReply == "missing" || rowReply.isEmpty then
    throw (IO.userError s!"no installation receipt recorded for {kind} intent")
  let row ← IO.ofExcept (Json.parse rowReply)
  let kindMatch ← IO.ofExcept (row.getObjValAs? Bool "kindMatch")
  let intentMatch ← IO.ofExcept (row.getObjValAs? Bool "intentMatch")
  unless kindMatch && intentMatch do
    throw (IO.userError s!"installation receipt mismatch for {kind} intent")
  let savedReceipt ← IO.ofExcept (row.getObjValAs? String "receipt")
  verifyRecoveredReceipt psql c savedReceipt
  IO.println savedReceipt

private def prepare (c : Setup) (raw : Json) : IO (Tx → Tx → Tx → IO Json) := do
  let grouped ← IO.ofExcept (groupedSetup c raw)
  let (election, realLimits, evalLimits) ← IO.ofExcept <| Hydra.Config.decodeObj raw fun fields =>
    (fun e => (e, fields.get? "realizationResourceLimits", fields.get? "evaluationResourceLimits")) <$>
      Hydra.Config.fieldD fields "scalerElection" false
  let policy ← mode c election grouped
  let destLimits ← realizationLimits c realLimits grouped
  let offer ← validate c grouped destLimits
  let capacity ← evaluatorLimits c evalLimits
  let admission ← IO.ofExcept (RealizationEligibility.provisionManaged
    raw offer.worker offer.claimant offer.profile)
  let routes ← evaluatorRoutes c
  return fun source ledger managed => do
    let databases ← [source, ledger, managed].mapM inspect
    unless (databases.map Prod.fst).allDistinct && databases.all (!·.2) do
      throw (IO.userError "expected three distinct fresh databases without Hydra schemas")
    let alloc ← IO.ofExcept (c.invocationRange.mapM (·.assignment))
    let e ← installEvaluatorHistory source ledger c capacity alloc
    let claimants := c.rule.placements.map (·.claimant)
    let who := offer.claimant
    let fresh : WarmPool.Postgres.Config :=
      ⟨"", Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), "warm", destLimits,
        Hydra.Sql.encodeBlob (← IO.getRandomBytes 32), claimants⟩
    let (fleet, term) ← match policy with
      | .elastic true => pure (← WarmPool.Postgres.Managed.Election.provision managed fresh, none)
      | .elastic false => pure (← WarmPool.Postgres.Managed.provision managed fresh, none)
      | .controlled none => pure (← WarmPool.Postgres.Managed.Intake.provision managed fresh, none)
      | .controlled (some i) => do
        let (f, t) ← WarmPool.Postgres.Managed.Intake.Lease.provision managed fresh i.installation i.holder
        pure (f, some t)
    let pool ← WarmPool.Postgres.Managed.reopen managed fleet who
    let some destination := pool.store.lineage | throw (IO.userError "missing destination pin")
    let d : Config := ⟨destination, ← freshOrigin, "warm", destLimits, #[], admission, none⟩
    installHistory managed managed d .managedWarm
    let verify ← if grouped then do
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
      NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link)
    else do
      let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.Link :=
        ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, fleet.route who, c.rule⟩
      NamedEvaluationMaterialization.Postgres.ManagedWarm.install link
      pure (NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyTransfer link)
    let role := if grouped then HeldRound.Role.realization firstRealization lastRealization claimants
      else NamedRealizationConsumer.Postgres.ManagedWarm.role who
    HeldRound.Postgres.Cursor.provision managed d.pin fleet.pool destLimits #[role] .managedWarm
    let directoryId : ExecutorDirectory.Identity := ⟨"hydra_resource_reserved", fleet.wireHistory, fleet.scope⟩
    ExecutorDirectory.Postgres.provision managed directoryId
    verify
    finishEvaluatorProvision source ledger e routes
    discard <| HeldRound.Postgres.Cursor.openSource managed ⟨role, d.pin, d.pool, destLimits, .managedWarm⟩ 1
    let directory ← ExecutorDirectory.Postgres.openWith managed directoryId
    let view ← directory.read
    for claimant in claimants do
      unless view.revision (.realization claimant) == 0 && (view.lookup (.realization claimant)).isNone do
        throw (IO.userError "expected an unregistered worker")
    match policy with
    | .elastic _ =>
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
    let (elastic, election) := match policy with
      | .elastic el => (true, el)
      | .controlled _ => (false, false)
    let receipt := setupResult c grouped fleet e d elastic election term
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

private def attachGroup (psql path : System.FilePath) : IO Unit := do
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
  let databases ← [source, ledger, managed].mapM inspect
  let validDatabases := (databases.map Prod.fst).allDistinct &&
    databases[0]?.any (!·.2) && databases[1]?.any (!·.2) && databases[2]?.any (·.2)
  unless validDatabases do
    throw (IO.userError "expected two fresh evaluator databases and one existing managed fleet database")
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
  let e ← installEvaluatorHistory source ledger c capacity (some alloc)
  let link : NamedEvaluationMaterialization.Postgres.ManagedWarm.GroupLink :=
    ⟨⟨source, ledger, e⟩, ⟨managed, managed, d⟩, ⟨fleet.wireHistory, fleet.scope⟩, c.rule⟩
  NamedEvaluationMaterialization.Postgres.ManagedWarm.installGroup link
  NamedEvaluationMaterialization.Postgres.ScheduledObservation.verifyGroup link
  finishEvaluatorProvision source ledger e routes
  let receipt := setupResult c true fleet e d true election
  recordInstallationReceipt managed "attach-group" raw receipt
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
  "usage: hydra-managed-warm-setup-postgres [--attach-group | --recover-receipt | --recover-attach-receipt] CONFIG | --expand-group [--allow-new-resource-names] CONFIG"

private inductive SetupCommand where
  | setup (psql path : System.FilePath)
  | attachGroup (psql path : System.FilePath)
  | expandGroup (psql path : System.FilePath) (allowNewResourceNames : Bool)
  | recoverReceipt (psql path : System.FilePath) (kind : String)

private def parseArgs : List String → Except String SetupCommand
  | [psql, "--attach-group", path] => .ok (.attachGroup psql path)
  | [psql, "--recover-receipt", path] => .ok (.recoverReceipt psql path "setup")
  | [psql, "--recover-attach-receipt", path] => .ok (.recoverReceipt psql path "attach-group")
  | [psql, "--expand-group", "--allow-new-resource-names", path] => .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path, "--allow-new-resource-names"] => .ok (.expandGroup psql path true)
  | [psql, "--expand-group", path] =>
    if path == "--allow-new-resource-names" then
      Hydra.Cli.failUsage usage
    else .ok (.expandGroup psql path false)
  | [psql, path] =>
    if path == "--attach-group" || path == "--expand-group" ||
        path == "--recover-receipt" || path == "--recover-attach-receipt" ||
        path == "--allow-new-resource-names" then
      Hydra.Cli.failUsage usage
    else .ok (.setup psql path)
  | _ => Hydra.Cli.failUsage usage

private def execute : SetupCommand → IO Unit
  | .attachGroup psql path => attachGroup psql path
  | .recoverReceipt psql path kind => recoverReceipt psql path kind
  | .expandGroup psql path allowNew => runExpandGroup psql path allowNew
  | .setup psql path => do
    let raw ← Hydra.Cli.parseJsonFile path
    let c : Setup ← IO.ofExcept (Lean.fromJson? raw)
    let install ← prepare c raw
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
