module

public import HydraQueue.BuildIngress
public import Lean.Data.Json
import HydraQueue.DurableQueue.Capacity.Placements
import HydraQueueSQLite.DurableQueue.Config
import HydraQueue.DurableQueue.RequestRange
import HydraQueueSQLite.DurableQueue.Pins
import all HydraQueueSQLite.DurableQueue.Pins.Core
import HydraQueueSQLite.DurableQueue.Identity
import HydraQueueNix.NamedPlacement.Offer
import HydraRegistryStorage.RealizationRegistration
import all HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.ResourceReserved
import HydraNix.Nix.Path
import HydraCompletionSQLite.History
import HydraCompletionSql.Codec
import HydraSqlSQLite.Client

/-! Use the scheduler's append-only registration allocator. Invocation zero
is reserved for direct enrollments, outside the positive evaluator interval.
The deployment protects both paths, keeps one writable history per identity,
and provisions the approved inputs independently of the submission service. -/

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

private def readTarget (limits : Array Limit) (json : Json) : Except String (Build × ByteArray) := do
  let target : Target ← fromJson? json
  let fields ← (← json.getObjVal? "build").getObj?
  unless (← json.getObj?).size == 3 &&
      fields.size == (if target.build.expectedPath.isSome then 7 else 6) &&
      !fields.contains "destination" do
    throw "unexpected direct build target fields"
  for p in ← json.getObjValAs? (Array Json) "placements" do
    unless (← p.getObj?).size == 7 do throw "unexpected placement fields"
    for d in ← p.getObjValAs? (Array Json) "demand" do
      unless (← d.getObj?).size == 2 do throw "unexpected demand fields"
  return (target.build, ← evidence limits target)

private structure Backend where
  sqlite : System.FilePath
  queue : DurableQueue.Config
  source : String
  limits : Array Limit
  scope : Scope

private def invalid := IO.userError "inconsistent direct build history"

private def name (id : Identity) : List String :=
  ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token]

-- A single indexed origin lookup, including the registration pin. No other
-- build's evidence is read. A missing or changed source fails even on a miss.
private def lookup (db : Backend) (id : Identity) : IO (Option (Build × Key × Json)) := do
  unless id.toScope == db.scope && !id.token.trimAscii.isEmpty do throw invalid
  let pins ← DurableQueue.Pins.read db.queue
  unless pins.history == id.history && pins.scope == id.scope do throw invalid
  let answer ← Sql.readOnlySQLite db.sqlite db.queue.registrations s!"
    BEGIN;
    {DurableQueue.Pins.source}
    {SQLiteRealizationRegistration.selectionRows}
      WHERE invocation = '0' AND attempt_number = '0'
        AND job_name = X'{RegistrationSql.encodeName (name id)}' AND selection = X'';
    COMMIT;"
  let source :: rows := answer.splitOn "\n" | throw invalid
  unless source == db.source do throw invalid
  if rows.isEmpty then return none
  let #[(intent, key)] ← RegistrationSql.decodeInventory SQLiteRealizationRegistration.decodeRequest
      (String.intercalate "\n" rows) | throw invalid
  unless intent.ordinal == 0 && key.request >= DurableQueue.firstRealization do throw invalid
  let some text := String.fromUTF8? intent.evidence | throw invalid
  let json ← IO.ofExcept (Json.parse text)
  let target : Target ← IO.ofExcept (json.getObjValAs? Target "directBuild")
  unless (← IO.ofExcept (evidence db.limits target)) == intent.evidence do throw invalid
  return some (target.build, key, json)

private def submit (db : Backend) (approved : Array (Build × ByteArray)) (id : Identity)
    (build : Build) : IO Result := do
  if let some (saved, key, _) ← lookup db id then return replay saved build key
  let some (_, bytes) := approved.find? (·.1 == build) | return .rejected
  match ← SQLiteRealizationRegistration.ensure db.sqlite db.queue.registrations
      ⟨⟨⟨0, 0⟩, name id, ""⟩, 0, bytes⟩ with
  | .registered key => return .registered key
  | .exhausted => return .exhausted
  | .conflict =>
    -- A concurrent writer could have frozen different placements for the same work.
    let some (saved, key, _) ← lookup db id | throw invalid
    return replay saved build key

private def winner (_ : Key) (entry : Authorized.Entry) (row : String) :
    IO (Option Grant) := do
  if row == "-" && entry.assignment.isNone then return none
  let [op, _, assignment, held] := row.splitOn ":" | throw invalid
  let some current := entry.assignment | throw invalid
  unless assignment == toString current && (held == "0" || held == "1") do throw invalid
  return some ⟨← RegistrationSql.decodeUInt64 op, current, held == "1"⟩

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
      lineage id.scope (evaluation ++ ":" ++ realization) #[(key, requests)] (some winner) | throw invalid
  if let some g := grant then
    unless reads.any (fun (_, op, result) =>
        op == g.operation && result == some (.recorded (.granted g.assignment))) do throw invalid
  return .registered key build entry.observe grant

/-- Require an initialized, named queue and explicitly supplied history and
worker scope. Pin an empty registration source once before accepting work. -/
public def openService (json : Json) : IO (Scope × Service) := do
  let queue : DurableQueue.Config ← IO.ofExcept (json.getObjValAs? _ "queue")
  let some limits := queue.resourceLimits | throw invalid
  let some sqlite ← queue.sqlite.elim (do return (← IO.getEnv "HYDRA_SCHEDULER_SQLITE").map System.FilePath.mk)
      (pure ∘ some) | throw (IO.userError "configure an absolute SQLite executable")
  let queue := { queue with sqlite := some sqlite }
  let scope : Scope := ⟨← IO.ofExcept (json.getObjValAs? String "authority"),
    ← IO.ofExcept (json.getObjValAs? String "history"), ← IO.ofExcept (json.getObjValAs? String "scope")⟩
  let targets ← IO.ofExcept (json.getObjValAs? (Array Json) "targets" >>= (·.mapM (readTarget limits)))
  let builds := targets.toList.map Prod.fst
  unless validText scope.authority && builds.eraseDups.length == builds.length &&
      (← IO.ofExcept json.getObj?).size == 5 do throw (IO.userError "invalid build ingress configuration")
  let pins ← DurableQueue.Pins.read queue
  unless pins.history == scope.history && pins.scope == scope.scope do throw invalid
  DurableQueue.SQLiteIdentity.pin sqlite queue.registrations scope.scope
  discard <| SQLiteRealizationRegistration.openRegistration sqlite queue.registrations
    DurableQueue.firstRealization DurableQueue.lastRealization
  let source ← Sql.readOnlySQLite sqlite queue.registrations DurableQueue.Pins.source
  unless source.endsWith (":" ++ scope.scope) do throw invalid
  let db : Backend := ⟨sqlite, queue, source, limits, scope⟩
  return (scope, ⟨submit db targets, observe db⟩)

/-- Read-only check for an operator issuing a direct delivery. Require the
saved submission and its complete frozen target to remain approved. The
worker supplies its own executable and ledger path. No registration is opened
for writing, even on a miss. Keep the histories protected across both reads. -/
public def approved (sqlite ledger : System.FilePath) (config : Json) (id : Identity)
    (expected : Key) (saved : Json) :
    IO (CheckedExpectation × Array (UInt64 × UInt64 × String) × Json) := do
  let queue : DurableQueue.Config ← IO.ofExcept (config.getObjValAs? _ "queue")
  let some limits := queue.resourceLimits | throw invalid
  unless queue.ledger == ledger && (← IO.ofExcept config.getObj?).size == 5 &&
      (← IO.ofExcept (config.getObjValAs? String "authority")) == id.authority &&
      (← IO.ofExcept (config.getObjValAs? String "history")) == id.history &&
      (← IO.ofExcept (config.getObjValAs? String "scope")) == id.scope &&
      validText id.authority && queue.registrations.isAbsolute do throw invalid
  let targets ← IO.ofExcept (config.getObjValAs? (Array Json) "targets")
  let approved ← IO.ofExcept (targets.mapM (readTarget limits))
  let builds := approved.toList.map Prod.fst
  unless builds.eraseDups.length == builds.length do throw invalid
  let source ← Sql.readOnlySQLite sqlite queue.registrations DurableQueue.Pins.source
  unless source.endsWith (":" ++ id.scope) do throw invalid
  let db : Backend := ⟨sqlite, {queue with sqlite := some sqlite}, source, limits, id.toScope⟩
  let some (build, key, json) ← lookup db id | throw invalid
  let some path := build.expectedPath | throw invalid
  let some target := targets.find? (fun t => (t.getObjVal? "build").toOption == some saved)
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
