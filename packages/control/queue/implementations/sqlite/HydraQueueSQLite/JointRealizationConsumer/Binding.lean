module

public import HydraAdmission.LiveAdmission
public import HydraQueueSQLite.NamedEvaluationMaterialization.Joint
public import HydraQueue.JointRealizationConsumer
public import HydraCompletionApi.ResourceReservation.Json
public import HydraCompletionSQLite.History
import HydraCompletionSQLite.Reserved
import HydraAdmissionSQLite.GrantProposalJournal
import HydraWorkerRecoverySQLite.ReservationScope
import all HydraQueueSQLite.DurableQueue.Pins.Core

/-! A dedicated, preactivated evidenced unit ledger. The original evaluator
enrollment pins its target. Conversely this ledger admits only one named
source, and stores each exact checked child before proposal preparation. -/

namespace Hydra.Controller.JointRealizationConsumer

open Hydra.Completion Hydra.Agent Hydra.Evaluator
open NamedEvaluationMaterialization.Joint
open Lean (toJson FromJson ToJson)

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

private def Config.selection (c : Config) :
    IO (String × RealizationHandoff.SelectedIntent × Key × String) := do
  let (id, expected, actual) ← DurableQueue.Pins.readBound c.sqlite c.registrations c.ledger
    c.pool c.resourceLimits
  unless expected == actual && id.history == c.history && id.scope == c.scope do
    throw (IO.userError "joint admission requires the original pinned source")
  let (item, key, job) ← readJob c.sqlite c.registrations c.ledger c.history c.scope
    c.resourceLimits c.policy ⟨c.invocation, c.attempt⟩ c.rule
  return (actual, item, key, ← IO.ofExcept (descriptor c.rule job))

private def Binding.owner (b : Binding) : String :=
  Sql.encodeBlob (toJson (b.source, b.config.history, b.config.scope, b.target)).compress.toUTF8

private def Binding.guard (b : Binding) : String :=
  s!"EXISTS (SELECT 1 FROM hydra_native_worker_evidenced_scope
        WHERE singleton = 1 AND identity = X'{b.target.scope}')
     AND EXISTS (SELECT 1 FROM hydra_joint_source WHERE singleton = 1 AND owner = X'{b.owner}')
     AND EXISTS (SELECT 1 FROM hydra_joint_children WHERE {SQLiteHistory.keyCondition b.key}
        AND citation = X'{Sql.encodeBlob b.item.evidence}'
        AND descriptor = X'{Sql.encodeBlob b.offer.descriptor.toUTF8}')"

private def Binding.query (b : Binding) (sql : String) : IO String :=
  SQLiteHistory.queryPinnedWhen b.pin b.config.sqlite b.config.database 5000 b.guard sql

public def Binding.journalScope (b : Binding) : String :=
  s!"joint-{b.target.history}-{b.key.request}-{b.key.generation}"

/-- A pre-existing assignment may never acquire provenance after the fact.
A lost setup reply can only repeat the exact same binding. -/
private def Binding.install (b : Binding) : IO Unit := do
  -- Establish the existing proposal schema before testing for any earlier
  -- preparation. Even an unreserved pending proposal must retain its pins.
  discard <| SQLiteGrantProposalJournal.openJournal b.config.sqlite b.config.database b.journalScope
  let key := SQLiteHistory.keyCondition b.key
  let active := s!"EXISTS (SELECT 1 FROM hydra_native_worker_evidenced_scope
    WHERE singleton = 1 AND identity = X'{b.target.scope}')"
  discard <| SQLiteHistory.queryPinnedWrite b.pin b.config.sqlite b.config.database #[
    "CREATE TABLE IF NOT EXISTS hydra_joint_source (
       singleton INTEGER PRIMARY KEY CHECK (singleton = 1), owner BLOB NOT NULL) STRICT;",
    "CREATE TABLE IF NOT EXISTS hydra_joint_children (
       request_id TEXT NOT NULL, generation TEXT NOT NULL, citation BLOB NOT NULL,
       descriptor BLOB NOT NULL, reference BLOB, successor BLOB,
       CHECK ((reference IS NULL) = (successor IS NULL)), PRIMARY KEY (request_id, generation)) STRICT;",
    s!"INSERT INTO hydra_joint_source SELECT 1, X'{b.owner}'
       WHERE {active} AND NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests)
         AND NOT EXISTS (SELECT 1 FROM hydra_joint_children)
         AND NOT EXISTS (SELECT 1 FROM hydra_grant_proposals) ON CONFLICT DO NOTHING;",
    s!"INSERT INTO hydra_joint_children (request_id, generation, citation, descriptor)
       SELECT '{b.key.request}', '{b.key.generation}', X'{Sql.encodeBlob b.item.evidence}',
         X'{Sql.encodeBlob b.offer.descriptor.toUTF8}'
       WHERE {active} AND EXISTS (SELECT 1 FROM hydra_joint_source WHERE singleton = 1 AND owner = X'{b.owner}')
         AND NOT EXISTS (SELECT 1 FROM hydra_reserved_evidenced_requests WHERE {key})
         AND NOT EXISTS (SELECT 1 FROM hydra_grant_proposals WHERE {key})
       ON CONFLICT DO NOTHING;" ]

public def Binding.verify (b : Binding) : IO Unit := do
  let (source, item, key, descriptor) ← b.config.selection
  unless source == b.source && item == b.item && key == b.key && descriptor == b.offer.descriptor &&
      (← b.query "SELECT 1;") == "1" do
    throw (IO.userError "joint source, registration or placement changed")

public def Binding.open (c : Config) (admit : Bool) : IO Binding := do
  let some target := c.policy.target | throw (IO.userError "no joint worker was enrolled")
  let nonce : Array Nat ← IO.ofExcept ((Lean.Json.parse target.boundary).bind Lean.fromJson?)
  unless nonce.size == 16 && nonce.all (· < 256) && (toJson nonce).compress == target.boundary &&
      ReservationScope.valid target.history && ReservationScope.valid target.scope &&
      !target.destination.isEmpty && (System.FilePath.mk target.directory).isAbsolute &&
      c.database.isAbsolute && !c.database.toString.contains '\x00' && c.slots > 0 &&
      !c.unitPool.trimAscii.isEmpty && c.port > 0 && c.port < 65536 do
    throw (IO.userError "invalid joint target or pool")
  let (source, item, key, descriptor) ← c.selection
  let pin := SQLiteHistory.atIdentity "hydra_reserved_evidenced" target.history c.sqlite c.database
  unless (← ReservationScope.observePinnedSQLite c.sqlite c.database .evidenced pin) ==
      (target.history, some target.scope) do throw (IO.userError "inactive joint target")
  let authority ← ReservedSQLite.openEvidenceStore c.sqlite c.database c.unitPool c.slots
  let some lineage := authority.lineage | throw (IO.userError "unidentified joint ledger")
  unless lineage.domain == pin.domain && lineage.identity == pin.identity do
    throw (IO.userError "joint ledger changed")
  let offer : LiveAdmission.Placement UInt64 UInt64 String := ⟨"joint", target.boundary, target.operation, target.claimant, descriptor⟩
  let b : Binding := ⟨c, target, pin, source, item, key, offer, authority⟩
  if admit then b.install
  b.verify
  return b

private def Binding.check (b : Binding) (h : Control.DispatchHandle) (bytes : ByteArray) : IO Unit := do
  unless h.key == b.key && h.dispatch.operation == b.target.operation &&
      h.dispatch.claimant == b.target.claimant && h.dispatch.descriptor == b.offer.descriptor &&
      NixExecutionBoundary.NamedDemand.valid
        ⟨⟨b.target.history, b.target.scope, b.target.boundary, b.target.claimant⟩, h, .read⟩ bytes do
    throw (IO.userError "unexpected joint receipt owner")

public def Binding.save (b : Binding) (h : Control.DispatchHandle) (r t : ByteArray) : IO Unit := do
  b.check h r
  let target := b.target
  unless NixExecutionBoundary.NamedDemand.retained target.destination target.directory
      ⟨⟨target.history, target.scope, target.boundary, target.claimant⟩, h, .retain r⟩ r t do
    throw (IO.userError "unexpected joint successor")
  discard <| b.query s!"UPDATE hydra_joint_children
    SET reference = X'{Sql.encodeBlob r}', successor = X'{Sql.encodeBlob t}'
    WHERE {SQLiteHistory.keyCondition b.key} AND reference IS NULL AND EXISTS (
      SELECT 1 FROM hydra_reserved_evidenced_requests WHERE {SQLiteHistory.keyCondition b.key}
        AND state = 'succeeded' AND success_reference = X'{Sql.encodeBlob r}');"

public def Binding.saved (b : Binding) (h : Control.DispatchHandle) (r : ByteArray) : IO (Option ByteArray) := do
  b.check h r
  let bytes ← b.query s!"SELECT lower(hex(successor)) FROM hydra_joint_children
    WHERE {SQLiteHistory.keyCondition b.key} AND reference = X'{Sql.encodeBlob r}';"
  return if bytes.isEmpty then none else Sql.decodeBlob bytes

end Hydra.Controller.JointRealizationConsumer
