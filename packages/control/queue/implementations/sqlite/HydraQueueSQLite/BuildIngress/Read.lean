module

public import HydraQueue.BuildIngress
import HydraFoundation.Config
import HydraFoundation.Distinct
public import Lean.Data.Json
import HydraQueue.DurableQueue.Capacity.Placements
import HydraCompletionApi.ResourceReservation.Json
import HydraQueue.DurableQueue.RequestRange
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraQueueNix.NamedPlacement.Offer
import HydraRegistryStorage.RealizationRegistration
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraNixApi.Nix.Path
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client

/-! Validate frozen direct targets and observe the pinned named queue.
Only the database paths, pool and named limits concern the worker. -/

namespace Hydra.Controller.BuildIngress.SQLite

open Hydra.Completion
open Hydra.Completion.ResourceReservation (Limit)
open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson, ToJson for Build

private structure Target where
  build : Build
  originStore : String
  placements : Array NamedPlacement
  deriving FromJson, ToJson

private def buildKey (b : Build) :
    String × String × String × String × String × Option String × String × Option String :=
  (b.source, b.inputManifestSha256, b.storeDir, b.derivationPath,
    b.outputName, b.expectedPath, b.policy, b.destination)

private def validText (s : String) : Bool :=
  !s.trimAscii.isEmpty && s.toList.all (fun c => 32 ≤ c.toNat && c.toNat != 127)

private def evidence (limits : Array Limit) (target : Target) : Except String ByteArray := do
  let b := target.build
  let some digest := Sql.decodeBlob b.inputManifestSha256 | throw "invalid input manifest digest"
  unless digest.size == 32 && Sql.encodeBlob digest == b.inputManifestSha256 &&
      validText b.source && validText b.policy && b.destination.isNone do
    throw "expected a source, lowercase SHA-256 digest and local realization policy"
  unless validText b.storeDir && validText target.originStore &&
      (Store.Nix.pathName? b.storeDir b.derivationPath).isSome &&
      b.expectedPath.all (fun path => (Store.Nix.pathName? b.storeDir path).isSome) &&
      validText b.outputName && b.outputName.toList.all (fun c => c.isAlphanum || "+-._?=".contains c) do
    throw "expected Nix store paths and one literal output name"
  for placement in target.placements do
    unless [placement.worker, placement.id, placement.profile, placement.targetStore].all validText &&
        placement.demand.all (fun charge => validText charge.name) do
      throw "invalid worker placement text"
  NamedPlacement.validate limits b.storeDir target.originStore b.outputName target.placements
  let job : Evaluator.Iets.Job := ⟨b.derivationPath, #[(b.outputName, b.expectedPath)]⟩
  let offers ← target.placements.mapM
    (NamedPlacement.encodeOffer limits b.storeDir target.originStore b.outputName job)
  return (Json.mkObj [("directBuild", toJson target), ("placements", toJson offers)]).compress.toUTF8

private def prepareTarget (limits : Array Limit) (json : Json) : Except String (Build × ByteArray) := do
  let target : Target ← fromJson? json
  let (rootFields, fields) ← Hydra.Config.decodeObj json fun obj =>
    Prod.mk obj <$> Hydra.Config.fieldWith obj "build" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
  unless rootFields.size == 3 &&
      fields.size == (if target.build.expectedPath.isSome then 7 else 6) &&
      !fields.contains "destination" do
    throw "unexpected direct build target fields"
  for p in ← Hydra.Config.decodeObj json (Hydra.Config.field (α := Array Json) · "placements") do
    let pObj ← p.getObj?
    unless pObj.size == 7 do throw "unexpected placement fields"
    for d in ← Hydra.Config.decodeObj p (Hydra.Config.field (α := Array Json) · "demand") do
      unless (← d.getObj?).size == 2 do throw "unexpected demand fields"
  return (target.build, ← evidence limits target)

-- Check the exact bytes that a later indexed read will decode. This runs
-- when loading approvals and leaves the format of retained rows unchanged.
private def frozenBuild? (bytes : ByteArray) : Option Build := do
  let text ← String.fromUTF8? bytes
  let json ← (Json.parse text).toOption
  let target ← (json.getObjValAs? Target "directBuild").toOption
  return target.build

private def readTarget (limits : Array Limit) (json : Json) : Except String (Build × ByteArray) := do
  let pair ← prepareTarget limits json
  if frozenBuild? pair.2 = some pair.1 then return pair
  throw "direct build approval failed to round trip"

private structure Source where
  registrations : System.FilePath
  ledger : System.FilePath
  pool : String
  deriving FromJson

private structure Backend where
  sqlite : System.FilePath
  queue : Source
  source : String
  limits : Array Limit
  scope : Scope

private def invalid := IO.userError "inconsistent direct build history"

private def name (id : Identity) : List String :=
  ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token]

private def sourceGuard (db : Backend) : String :=
  DurableQueue.Pins.sourceGuard (DurableQueue.Pins.sourceMatches db.source)

-- A single indexed origin lookup, including the registration pin. No other
-- build's evidence is read. A missing or changed source fails even on a miss.
private def lookup (db : Backend) (id : Identity) : IO (Option (Build × Key × Json)) := do
  unless id.toScope == db.scope && !id.token.trimAscii.isEmpty do throw invalid
  let (pins, expected, _) ← DurableQueue.Pins.readBound db.sqlite db.queue.registrations db.queue.ledger
    db.queue.pool db.limits
  unless pins.history == id.history && pins.scope == id.scope && expected == db.source do throw invalid
  let answer ← Sql.readOnlySQLite db.sqlite db.queue.registrations s!"
    BEGIN;
    {sourceGuard db}
    {SQLiteRealizationRegistration.selectionRows}
      WHERE invocation = '0' AND attempt_number = '0'
        AND job_name = X'{RegistrationSql.encodeName (name id)}' AND selection = X'';
    COMMIT;"
  if answer.isEmpty then return none
  let #[(intent, key)] ← RegistrationSql.decodeInventory SQLiteRealizationRegistration.decodeRequest
      answer | throw invalid
  unless intent.ordinal == 0 && key.request >= DurableQueue.firstRealization do throw invalid
  let some text := String.fromUTF8? intent.evidence | throw invalid
  let json ← IO.ofExcept (Json.parse text)
  let target : Target ← IO.ofExcept (json.getObjValAs? Target "directBuild")
  unless (← IO.ofExcept (evidence db.limits target)) == intent.evidence do throw invalid
  return some (target.build, key, json)

private def winner (offers : Array (LiveAdmission.Placement UInt64 UInt64 String))
    (_ : Key) (entry : Authorized.Entry) (row : String) :
    IO (Option Grant) := do
  if row == "-" && entry.assignment.isNone then return none
  let [op, who, assignment, held] := row.splitOn ":" | throw invalid
  let some current := entry.assignment | throw invalid
  unless assignment == toString current && (held == "0" || held == "1") do throw invalid
  let operation ← RegistrationSql.decodeUInt64 op
  -- The indexed receipt below must also match this operation, assignment
  -- and the complete request. Do not discard the winner's claimant.
  unless offers.all (fun p => p.operation != operation || who == toString p.claimant) do throw invalid
  return some ⟨operation, current, held == "1"⟩

private def observe (db : Backend) (id : Identity) (expected : Option Key) :
    IO BuildIngress.Observation := do
  let some (build, key, json) ← lookup db id | return .absent
  if expected.any (· != key) then return .keyMismatch
  -- Only the stored registration, checked byte for byte by lookup, can
  -- supply requests for the winning grant. Never use today's approved list.
  let offers ← IO.ofExcept ((DurableQueue.Capacity.Mode.named db.limits).decodePlacements json)
  let requests := offers.map fun offer =>
    ((), offer.operation, GrantRecovery.Request.mk offer.claimant none offer.descriptor)
  let lineage := SQLiteHistory.atIdentity "hydra_resource_reserved" id.history db.sqlite db.queue.ledger
  let [evaluation, realization, _] := db.source.splitOn ":" | throw invalid
  let [(_, entry, some grant, reads)] ← ResourceReservedSQLite.decisionPage db.sqlite db.queue.ledger
      lineage id.scope (evaluation ++ ":" ++ realization) #[(key, requests)] (some (winner offers)) | throw invalid
  if let some g := grant then
    unless reads.any (fun (_, op, result) =>
        op == g.operation && result == some (.recorded (.granted g.assignment))) do throw invalid
  return .registered key build entry.observe grant

/-- Read-only check for an operator issuing a direct delivery. Require the
saved submission and its complete frozen target to remain approved. The
worker supplies its own executable and ledger path. No registration is opened
for writing, even on a miss. Keep the histories protected across both reads. -/
public def approved (sqlite ledger : System.FilePath) (config : Json) (id : Identity)
    (expected : Key) (saved : Json) :
    IO (CheckedExpectation × Array (UInt64 × UInt64 × String) × Json) := do
  let ((queue, limits, slots), authority, history, scope, targets, configObj) ←
    IO.ofExcept <| Hydra.Config.decodeObj config fun obj =>
      (fun q a h sc t => (q, a, h, sc, t, obj)) <$>
        Hydra.Config.fieldWith obj "queue" (fun raw =>
          Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj raw fun qObj =>
            (fun src lim sl => (src, lim, sl)) <$>
              Hydra.Config.Validate.ofExcept (fromJson? (α := Source) raw) <*>
              Hydra.Config.field (α := Array Limit) qObj "resourceLimits" <*>
              Hydra.Config.optField (α := Nat) qObj "slots") <*>
        Hydra.Config.field (α := String) obj "authority" <*>
        Hydra.Config.field (α := String) obj "history" <*>
        Hydra.Config.field (α := String) obj "scope" <*>
        Hydra.Config.field (α := Array Json) obj "targets"
  let .none := slots | throw invalid
  unless queue.ledger == ledger && configObj.size == 5 &&
      authority == id.authority && history == id.history && scope == id.scope &&
      validText id.authority && [sqlite, queue.registrations, ledger].all
        (fun p => p.isAbsolute && !p.toString.contains '\x00') do throw invalid
  let approved ← IO.ofExcept (targets.mapM (readTarget limits))
  unless approved.allDistinctBy (buildKey ∘ Prod.fst) do throw invalid
  let source ← Sql.readOnlySQLite sqlite queue.registrations DurableQueue.Pins.source
  unless source.endsWith (":" ++ id.scope) do throw invalid
  let db : Backend := ⟨sqlite, queue, source, limits, id.toScope⟩
  let some (build, key, json) ← lookup db id | throw invalid
  let some path := build.expectedPath | throw invalid
  let some target := targets.find? (fun t =>
      (t.getObj?.toOption.bind (·.get? "build")) == some saved)
    | throw (IO.userError "direct build is no longer approved")
  unless key == expected && (← IO.ofExcept (readTarget limits target)) == (build, json.compress.toUTF8) do
    throw (IO.userError "direct registration or approved target changed")
  let .registered found work (.terminal .succeeded) (some grant) ← observe db id (some key)
    | throw (IO.userError "expected a successful direct assignment")
  unless key == found && build == work do throw invalid
  let offers ← IO.ofExcept ((DurableQueue.Capacity.Mode.named limits).decodePlacements json)
  return (⟨id, key, build, grant, path⟩,
    offers.map (fun p => (p.operation, p.claimant, p.descriptor)), json)

end Hydra.Controller.BuildIngress.SQLite
