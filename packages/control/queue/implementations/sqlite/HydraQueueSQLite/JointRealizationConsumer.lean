module

public import HydraAdmission.LiveAdmission
public import HydraQueueSQLite.NamedEvaluationMaterialization.Joint
public import HydraQueue.JointRealizationConsumer
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionSQLite.History
import HydraAdmissionSQLite.GrantProposalJournal
import HydraFoundation.Config
import HydraCompletionSQLite.Reserved
import HydraQueue.DurableQueue.RegistrationAdmission
import HydraWorkerRecoverySQLite.ReservationScope
import all HydraQueueSQLite.DurableQueue.Pins.Core

/-! A dedicated, preactivated evidenced unit ledger. The original evaluator
enrollment pins its target. Conversely this ledger admits only one named
source, and stores each exact checked child before proposal preparation.
One unit of an existing evidenced pool serves one complete family. -/

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Agent Hydra.Agent.NixExecutionBoundary Hydra.Evaluator
open Hydra.Protocol.WorkerControl.Joint DurableQueue.RegistrationAdmission NamedEvaluationMaterialization.Joint
open Lean (Json toJson fromJson? FromJson ToJson)

/-- One explicitly addressed grouped enrollment. The command names the
parent, never a child key, grant, descriptor or claimed completion. -/
public structure Config where
  sqlite : System.FilePath
  registrations : System.FilePath
  ledger : System.FilePath
  pool : String
  resourceLimits : Array ResourceReservation.Limit
  history : String
  scope : String
  policy : Policy
  invocation : UInt64
  attempt : UInt64
  rule : Rule
  database : System.FilePath
  unitPool : String
  slots : UInt64
  host : String
  port : Nat
  deriving FromJson, ToJson

public structure Binding where
  private mk ::
  config : Config
  target : Target
  pin : LedgerLineage
  source : String
  item : RealizationHandoff.SelectedIntent
  key : Key
  offer : LiveAdmission.Placement UInt64 UInt64 String
  authority : ReservedEvidenceStore UInt64 UInt64 String ByteArray

private def Config.selection (c : Config) : IO (String × RealizationHandoff.SelectedIntent × Key × String) := do
  let (id, expected, actual) ← DurableQueue.Pins.readBound c.sqlite c.registrations c.ledger c.pool c.resourceLimits
  DurableQueue.ensure (expected == actual && id.history == c.history && id.scope == c.scope) "joint admission requires the original pinned source"
  let (item, key, job) ← readJob c.sqlite c.registrations c.ledger c.history c.scope c.resourceLimits c.policy ⟨c.invocation, c.attempt⟩ c.rule
  return (actual, item, key, ← IO.ofExcept (descriptor c.rule job))

private def Binding.activeSql (b : Binding) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_native_worker_evidenced_scope WHERE singleton = 1 AND identity = X'{b.target.scope}')"

private def Binding.owner (b : Binding) : String :=
  Sql.encodeBlob (toJson (b.source, b.config.history, b.config.scope, b.target)).compress.toUTF8

private def Binding.query (b : Binding) (sql : String) : IO String :=
  let cond := s!"{b.activeSql} AND EXISTS (SELECT 1 FROM hydra_joint_source WHERE singleton = 1 AND owner = X'{b.owner}')
     AND EXISTS (SELECT 1 FROM hydra_joint_children WHERE {SQLiteHistory.keyCondition b.key}
       AND citation = X'{Sql.encodeBlob b.item.evidence}' AND descriptor = X'{Sql.encodeBlob b.offer.descriptor.toUTF8}')"
  SQLiteHistory.queryPinnedWhen b.pin b.config.sqlite b.config.database 5000 cond sql

public def Binding.journalScope (b : Binding) : String :=
  s!"joint-{b.target.history}-{b.key.request}-{b.key.generation}"

/-- A pre-existing assignment may never acquire provenance after the fact.
A lost setup reply can only repeat the exact same binding. -/
private def Binding.install (b : Binding) : IO Unit := do
  -- Establish the existing proposal schema before testing for any earlier
  -- preparation. Even an unreserved pending proposal must retain its pins.
  discard <| SQLiteGrantProposalJournal.openJournal b.config.sqlite b.config.database b.journalScope
  let (key, active) := (SQLiteHistory.keyCondition b.key, b.activeSql)
  discard <| SQLiteHistory.queryPinnedWrite b.pin b.config.sqlite b.config.database #[
    "CREATE TABLE IF NOT EXISTS hydra_joint_source (singleton INTEGER PRIMARY KEY CHECK (singleton = 1), owner BLOB NOT NULL) STRICT;",
    "CREATE TABLE IF NOT EXISTS hydra_joint_children (request_id TEXT NOT NULL, generation TEXT NOT NULL, citation BLOB NOT NULL, descriptor BLOB NOT NULL, reference BLOB, successor BLOB, CHECK ((reference IS NULL) = (successor IS NULL)), PRIMARY KEY (request_id, generation)) STRICT;",
    s!"INSERT INTO hydra_joint_source SELECT 1, X'{b.owner}' WHERE {active} AND NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests) AND NOT EXISTS (SELECT 1 FROM hydra_joint_children) AND NOT EXISTS (SELECT 1 FROM hydra_grant_proposals) ON CONFLICT DO NOTHING;",
    s!"INSERT INTO hydra_joint_children (request_id, generation, citation, descriptor) SELECT '{b.key.request}', '{b.key.generation}', X'{Sql.encodeBlob b.item.evidence}', X'{Sql.encodeBlob b.offer.descriptor.toUTF8}' WHERE {active} AND EXISTS (SELECT 1 FROM hydra_joint_source WHERE singleton = 1 AND owner = X'{b.owner}') AND NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests WHERE {key}) AND NOT EXISTS (SELECT 1 FROM hydra_grant_proposals WHERE {key}) ON CONFLICT DO NOTHING;"]

public def Binding.verify (b : Binding) : IO Unit := do
  let (source, item, key, desc) ← b.config.selection
  DurableQueue.ensure (source == b.source && item == b.item && key == b.key && desc == b.offer.descriptor && (← b.query "SELECT 1;") == "1")
    "joint source, registration or placement changed"

public def Binding.open (c : Config) (admit : Bool) : IO Binding := do
  let some target := c.policy.target | throw (IO.userError "no joint worker was enrolled")
  let nonce : Array Nat ← IO.ofExcept ((Json.parse target.boundary).bind fromJson?)
  DurableQueue.ensure (nonce.size == 16 && nonce.all (· < 256) && (toJson nonce).compress == target.boundary &&
    ReservationScope.valid target.history && ReservationScope.valid target.scope && !target.destination.isEmpty &&
    (System.FilePath.mk target.directory).isAbsolute &&
    Hydra.Config.isSafeAbsolutePath c.database &&
    c.slots > 0 && !c.unitPool.trimAscii.isEmpty && c.port > 0 && c.port < 65536) "invalid joint target or pool"
  let (source, item, key, desc) ← c.selection
  let pin := SQLiteHistory.atIdentity "hydra_reserved_evidenced" target.history c.sqlite c.database
  DurableQueue.ensure ((← ReservationScope.observePinnedSQLite c.sqlite c.database .evidenced pin) == (target.history, some target.scope)) "inactive joint target"
  let authority ← ReservedSQLite.openEvidenceStore c.sqlite c.database c.unitPool c.slots
  let some lineage := authority.lineage | throw (IO.userError "unidentified joint ledger")
  DurableQueue.ensure (lineage.domain == pin.domain && lineage.identity == pin.identity) "joint ledger changed"
  let offer : LiveAdmission.Placement UInt64 UInt64 String := ⟨"joint", target.boundary, target.operation, target.claimant, desc⟩
  let b : Binding := ⟨c, target, pin, source, item, key, offer, authority⟩
  if admit then b.install
  b.verify; return b

private def Binding.check (b : Binding) (h : Control.DispatchHandle) (bytes : ByteArray) : IO Unit :=
  DurableQueue.ensure (h.key == b.key && h.dispatch.operation == b.target.operation && h.dispatch.claimant == b.target.claimant &&
    h.dispatch.descriptor == b.offer.descriptor && NamedDemand.valid ⟨{ history := b.target.history, scope := b.target.scope, claimant := b.target.claimant, boundary := b.target.boundary }, h, .read⟩ bytes)
    "unexpected joint receipt owner"

public def Binding.save (b : Binding) (h : Control.DispatchHandle) (r t : ByteArray) : IO Unit := do
  b.check h r; let target := b.target
  DurableQueue.ensure (NamedDemand.retained target.destination target.directory ⟨{ history := target.history, scope := target.scope, claimant := target.claimant, boundary := target.boundary }, h, .retain r⟩ r t) "unexpected joint successor"
  discard <| b.query s!"UPDATE hydra_joint_children SET reference = X'{Sql.encodeBlob r}', successor = X'{Sql.encodeBlob t}'
    WHERE {SQLiteHistory.keyCondition b.key} AND reference IS NULL AND EXISTS (
      SELECT 1 FROM hydra_reserved_evidenced_requests WHERE {SQLiteHistory.keyCondition b.key} AND state = 'succeeded' AND success_reference = X'{Sql.encodeBlob r}');"

public def Binding.saved (b : Binding) (h : Control.DispatchHandle) (r : ByteArray) : IO (Option ByteArray) := do
  b.check h r
  let bytes ← b.query s!"SELECT lower(hex(successor)) FROM hydra_joint_children WHERE {SQLiteHistory.keyCondition b.key} AND reference = X'{Sql.encodeBlob r}';"
  return if bytes.isEmpty then none else Sql.decodeBlob bytes

/-- Only the tagged object selects this profile. Reject mixed configurations. -/
public def parse (json : Json) : Except String (Option Config) := do
  let some value := (← json.getObj?).get? "jointRealization" | return none
  let c : Config ← fromJson? value
  unless json == Json.mkObj [("jointRealization", toJson c)] do throw "expected only the canonical jointRealization profile"
  return some c

/-- Let the existing planner consider one registered offer. Recheck the
same enrollment before preparing, retrying, and granting. The unit ledger
compares its own capacity and wins the grant in a single transaction. -/
public def reconcile (config : Config) : IO Unit := do
  let b ← Binding.open config true
  let journal ← SQLiteGrantProposalJournal.openJournal config.sqlite config.database b.journalScope
  let call := b.offer.firstCall b.key; let check := fun candidate => b.verify *> pure (candidate == call)
  let inventory := b.verify *> pure (⟨b.journalScope, #[⟨b.key, .realization, #[b.offer]⟩]⟩ : LiveAdmission.Inventory UInt64 UInt64 String)
  let observe := fun (observations : Array (AdmissionLoop.Observation UInt64 UInt64 String)) => do
    for o in observations do if let some cause := o.unavailable then throw cause
  discard <| LiveAdmission.run journal (guardGrant check b.authority) config.unitPool config.slots.toNat
    inventory (fun snapshot => pure snapshot.plan) (authorizeUsing check) (pure .stop) observe (routes := pure (· == call))

public def valid (q : Request ByteArray) (r : ByteArray) : Bool :=
  r.size ≤ SQLiteHistory.referenceLimit && NamedDemand.valid q r

public abbrev Connect := (Request ByteArray → ByteArray → Bool) → (Request ByteArray → ByteArray → ByteArray → Bool) → Port ByteArray ByteArray

/-- Visit the installed worker through the supplied typed transport.
No new grant and no setup of the binding are allowed in this path. -/
public def execute (config : Config) (connect : Connect) : IO (Result ByteArray ByteArray) := do
  let b ← Binding.open config false; let t := b.target
  let retained := NamedDemand.retained t.destination t.directory
  let client : Client ByteArray ByteArray := {
    authority := b.authority, route := { history := t.history, scope := t.scope, claimant := t.claimant, boundary := t.boundary }, port := connect valid retained
    valid, retained, verify := b.verify, save := b.save, saved := b.saved }
  client.visit (b.offer.firstCall b.key)

end Hydra.Controller.JointRealizationConsumer
