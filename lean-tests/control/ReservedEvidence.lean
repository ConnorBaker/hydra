import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Evidence
import HydraDeliveryNix.RetainedPublication.Nix
import HydraAdmissionSQLite.SharedRealization
import HydraCompletionLaws.Execution.ReservedEvidence

open Hydra.Completion

private abbrev JointStore := ReservedEvidenceStore UInt64 UInt64 String ByteArray

private def key : Key := ⟨(UInt64.size - 1).toUInt64, 7⟩
private def other : Key := ⟨5, 8⟩
private def first : GrantRecovery.Request UInt64 String := ⟨10, none, "first dispatch"⟩
private def successor : GrantRecovery.Request UInt64 String := ⟨20, some 0, "replacement dispatch"⟩
private def nextJob : GrantRecovery.Request UInt64 String := ⟨30, none, "other dispatch"⟩
private def reference := ByteArray.mk #[0, 255, 39, 10, 58, 128]

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def seed (sqlite database : System.FilePath) : IO Unit := do
  let legacy ← ReservedSQLite.openStore sqlite database "legacy" 1
  legacy.reserve key
  require ((← legacy.grant key 1 first) = .grant (.recorded (.granted 0)))
    "legacy pool failed to claim its own key"
  let evaluation ← ReservedSQLite.openScopedStore sqlite database "evaluation" 1 "evaluation"
  require ((← evaluation.read key) = .unknown ∧ (← evaluation.held).isEmpty)
    "the standalone evaluation scope inherited a realization grant"
  evaluation.reserve key
  require ((← evaluation.grant key 1 first) = .grant (.recorded (.granted 0)))
    "the scoped pool did not admit despite the legacy pool being full"
  let .error _ ← (ReservedSQLite.openScopedStore sqlite database "evaluation" 1 "Evaluation").toBaseIO
    | throw (IO.userError "a case-variant name aliased another SQLite scope")
  let store ← ReservedSQLite.openEvidenceStore sqlite database "publication" 2
  require ((← store.read key) = .unknown) "opening the new pool interpreted a legacy grant"
  store.reserve key
  store.reserve other
  require ((← store.grant key 1 first) = .grant (.recorded (.granted 0)))
    "publication pool did not acquire its initial slot"
  require ((← store.grant key 2 successor) = .grant (.recorded (.granted 1)))
    "replacement did not reserve its own slot"
  require ((← store.resolve key 10 0 (.succeeded ByteArray.empty)) = .stale)
    "replaced claimant committed evidence"
  require ((← store.dispatch key) = some ⟨2, 20, 1, successor.descriptor⟩)
    "successor dispatch was not authoritative before resolution"
  let uncertain : Execution UInt64 UInt64 String (Evidenced.Decision ByteArray) := {
    store.execution with resolve := fun key claimant assignment decision => do
    let result ← store.resolve key claimant assignment decision
    require (result = .committed)
      "guard did not accept the successor's evidence"
    throw (IO.userError "lost completion reply after commit") }
  let .error (.userError "lost completion reply after commit") ←
      (uncertain.resolve key 20 1 (.succeeded reference)).toBaseIO
    | throw (IO.userError "fault did not obscure a real commit")
  let result ← store.grant other 1 nextJob
  require (result = .reservationRefused)
    "terminal success freed a physical reservation"
  require ((← store.lookupGrantReceipt other 1 nextJob).isNone)
    "capacity refusal consumed the unrelated operation"

private def checkRetained (store : JointStore) : IO Unit := do
  require ((← store.read key) = .terminal (.succeeded reference))
    "cold process lost the exact committed reference"
  require ((← store.readStatus key) = .terminal .succeeded)
    "compatibility read gave a different completion status"
  require ((← store.resolve key 20 1 (.succeeded reference)) = .alreadyCommitted)
    "exact resolve replay did not recover the immutable result"
  require ((← store.resolve key 20 1 (.succeeded (reference.push 0))) = .conflict)
    "same-status replay replaced the exact reference"
  require ((← store.resolve key 10 0 (.succeeded reference)) = .stale)
    "a stale claimant replayed another dispatch's success"
  require ((← store.grant key 1 first) = .grant (.recorded (.granted 0)))
    "historical grant replay depended on the live pool or assignment"
  require ((← store.dispatch key).isNone ∧ (← store.discover).all (· != key))
    "terminal history was exposed as a pending dispatch"

private def recover (sqlite database : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database "publication" 2
  checkRetained store
  let holds ← store.held
  require (holds.size = 2 ∧ holds.contains (key, 0) ∧ holds.contains (key, 1))
    "cold process failed to account for both superseded and completed work"
  require (!(← store.release key 2)) "release erased a different assignment's hold"
  require ((← store.release key 0) ∧ !(← store.release key 0))
    "settlement did not release the exact superseded hold once"
  require ((← store.held) = #[(key, 1)]) "settlement erased a live unrelated hold"
  require ((← store.grant other 1 nextJob) = .grant (.recorded (.granted 0)))
    "the exact previous capacity refusal could not be retried"
  checkRetained store
  let legacy ← ReservedSQLite.openStore sqlite database "legacy" 1
  require ((← legacy.read key) = .pending ∧ (← legacy.held) = #[(key, 0)])
    "joint settlement or resolution leaked into the status-only reservation pool"
  let evidenced ← SQLiteEvidence.openStore sqlite database
  require ((← evidenced.read key) = .unknown)
    "joint completion shared a terminal slot with unreserved evidence"

-- Serialize the same two calls in both orders on independent connections.
-- The fixture launches no workers, so it can settle each idle grant.
private def settledPending (sqlite database : System.FilePath) (resultFirst : Bool) : IO Unit := do
  let pool := if resultFirst then "result-first" else "grant-first"
  let database := database.addExtension pool
  let store ← ReservedSQLite.openEvidenceStore sqlite database pool 1
  store.reserve key
  let retry := { first with claimant := 20, expected := some 0 }
  require ((← store.grant key 1 first) = .grant (.recorded (.granted 0)))
    "missing original attempt"
  require ((← store.grant key 2 retry) = .reservationRefused ∧
      (← store.lookupGrantReceipt key 2 retry).isNone)
    "a full pool let a replacement consume a comparison"
  require (← store.release key 0) "original slot did not settle"
  let peer ← ReservedSQLite.openEvidenceStore sqlite database pool 1
  require ((← peer.read key) = .pending ∧ (← peer.dispatch key).isNone ∧ (← peer.held).isEmpty)
    "settlement exposed a dispatch or recorded a terminal result"
  let wrong := { retry with expected := some 1 }
  require ((← peer.grant key 3 wrong) = .grant (.recorded .rejected) ∧ (← store.held).isEmpty)
    "a comparison against a future stamp acquired a slot"
  if resultFirst then
    require ((← store.resolve key 10 0 (.succeeded reference)) = .committed)
      "settlement blocked the current claimant's exact proposal"
    require ((← peer.grant key 2 retry) = .grant (.recorded .rejected) ∧
        (← peer.read key) = .terminal (.succeeded reference) ∧ (← peer.held).isEmpty)
      "successor displaced a terminal original result"
  else
    require ((← peer.grant key 2 retry) = .grant (.recorded (.granted 1)))
      "settled pending stamp did not admit its successor"
    require ((← store.resolve key 10 0 (.succeeded reference)) = .stale ∧
        !(← store.release key 0) ∧ (← store.read key) = .pending)
      "old proposal or repeated settlement changed the successor"
    require ((← store.grant key 1 first) = .grant (.recorded (.granted 0)))
      "replaying the old grant lost its historical receipt"
    require ((← peer.dispatch key) = some ⟨2, 20, 1, first.descriptor⟩ ∧ (← peer.held) = #[(key, 1)])
      "old replay disturbed the sole successor charge"
    require (← peer.release key 1) "successor slot did not settle"
    require ((← store.grant key 3 wrong) = .grant (.recorded .rejected) ∧ (← store.held).isEmpty)
      "a refused operation ran again when its expected stamp became current"
    require ((← peer.resolve key 20 1 (.succeeded ByteArray.empty)) = .committed)
      "successor did not commit its own reference"
  let reopened ← ReservedSQLite.openEvidenceStore sqlite database pool 1
  let accepted := if resultFirst then reference else ByteArray.empty
  let receipt : GrantRecovery.Receipt := if resultFirst then .rejected else .granted 1
  require ((← reopened.grant key 1 first) = .grant (.recorded (.granted 0)) ∧
      (← reopened.grant key 2 retry) = .grant (.recorded receipt) ∧
      (← reopened.grant key 3 wrong) = .grant (.recorded .rejected) ∧
      (← reopened.read key) = .terminal (.succeeded accepted) ∧ (← reopened.held).isEmpty)
    "reopening and replaying the comparisons changed evidence or capacity"

private def race (sqlite database : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database "publication" 2
  let peer ← ReservedSQLite.openEvidenceStore sqlite database "publication" 2
  require (← store.release key 1) "completed slot was lost before settlement"
  let left : Key := ⟨7, 3⟩
  let right : Key := ⟨7, 4⟩
  store.reserve left
  peer.reserve right
  let start ← IO.Promise.new (α := Unit)
  let a ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> store.grant left 1 first)
  let b ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> peer.grant right 1 nextJob)
  start.resolve ()
  let a ← IO.ofExcept (← IO.wait a)
  let b ← IO.ofExcept (← IO.wait b)
  let winner ← match a, b with
    | .grant (.recorded (.granted 0)), .reservationRefused => pure left
    | .reservationRefused, .grant (.recorded (.granted 0)) => pure right
    | _, _ => throw (IO.userError "competing SQLite connections did not serialize on the last slot")
  let holds ← peer.held
  require (holds.size = 2 ∧ holds.contains (winner, 0) ∧ holds.contains (other, 0))
    "shared inventory omitted the exactly winning hold"
  checkRetained peer
  require (← peer.release other 0) "the separate settlement did not finish the other assignment"
  let late ← peer.resolve other 30 0 (.succeeded ByteArray.empty)
  require (late = .committed ∧ (← peer.read other) = .terminal (.succeeded ByteArray.empty))
    "an exact guarded success after settlement lost its empty evidence reference"
  settledPending sqlite database true
  settledPending sqlite database false
  IO.println "Joint completion preserved exact evidence, superseded holds, and shared capacity."

private def verifyNix (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let directory ← IO.FS.realPath directory
  let database := directory / "completion.sqlite"
  let client : Hydra.Store.Nix.Client := ⟨nixStore, s!"local?root={directory / "store"}"⟩
  let scope : Hydra.Store.PublicationEvidence.Scope := ⟨"joint-fixture", "capture", "/nix/store"⟩
  let invoke := fun args => IO.Process.run {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ args
  }
  let input := directory / "artifact"
  IO.FS.writeFile input "shared admission with exact evidence"
  let path := (← invoke #["store", "add-file", input.toString]).trimAscii.toString
  let metadata ← invoke #["path-info", "--json", "--json-format", "2", "--", path]
  let table ← IO.ofExcept (Hydra.Store.PublicationEvidence.readMetadata scope.storeDir metadata)
  let some root := Hydra.Store.PublicationEvidence.resolve table path
    | throw (IO.userError "the Nix fixture artifact has no exact identity")
  let destination ← Hydra.Store.PublicationEvidence.capture nix client scope #[root] (some table)
  let (registry, _) ← Hydra.Store.Retention.openLocal nix client (directory / "roots")
    scope.destination scope.storeDir
  let retention := Hydra.Controller.RetainedPublication.nixRetention (Claimant := UInt64)
    (Descriptor := String) registry 47 (pure "live")
  let pool ← Hydra.Controller.SharedRealization.openEvidenceSQLite sqlite database "publication" 1
  let .acquired lease ← pool.acquire key path
    | throw (IO.userError "the fixture did not get a fresh exact launch permission")
  let .alreadyAccounted ← pool.acquire key path
    | throw (IO.userError "the same exact launch permission was acquired twice")
  require (!(← pool.recoverCompleted key path fun _ => pure none))
    "missing evidence allowed the recovered claim to settle"
  let accepted ← retention.prepare lease.key lease.dispatch destination
  require ((← retention.observe accepted).isSome) "retention did not observe the exact preparation"
  let store ← ReservedSQLite.openEvidenceStore sqlite database "publication" 1
  let receipt ← store.resolve lease.key lease.dispatch.claimant lease.dispatch.assignment (.succeeded accepted)
  require (receipt = .committed ∧ (← store.held).size = 1)
    "the original process did not leave a committed decision with a separate held slot"
  let pool ← Hydra.Controller.SharedRealization.openEvidenceSQLite sqlite database "publication" 1
  let .error (.userError "realization grant is bound to a different dispatched request") ←
      (pool.recoverCompleted key "different dispatch" fun _ => pure none).toBaseIO
    | throw (IO.userError "changed input recovered the original grant")
  let inspect : GrantRecovery.Dispatch UInt64 UInt64 String → IO (Option (Evidenced.Decision ByteArray)) := fun dispatch => do
    let some reference ← retention.prepared key dispatch | return none
    return if (← retention.observe reference).isSome then some (.succeeded reference) else none
  require (← pool.recoverCompleted key path inspect)
    "recovering the jointly guarded success did not settle"
  require (← pool.recoverCompleted key path inspect)
    "an exact settlement retry did not recover the committed success"
  let store ← ReservedSQLite.openEvidenceStore sqlite database "publication" 1
  require ((← store.read key) = .terminal (.succeeded accepted) ∧ (← store.held).isEmpty)
    "reopening the joint pool lost success or failed to observe release"
  let (reopened, _) ← Hydra.Store.Retention.openLocal nix client (directory / "roots")
    scope.destination scope.storeDir
  let .retained retained ← reopened.observeReference accepted "reopened"
    | throw (IO.userError "the reopened private Nix store did not retain the accepted evidence")
  require (retained.observation.roots = #[root] ∧ retained.handle.reference = accepted)
    "the joint authority resolved a different retained closure"
  IO.println "The shared pool recovered a verified private Nix closure and released its exact slot."

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | ["race", sqlite, database] => race sqlite database
  | ["nix", sqlite, nix, nixStore, directory] => verifyNix sqlite nix nixStore directory
  | _ => throw (IO.userError "expected seed|recover|race SQLITE DATABASE or nix SQLITE NIX NIX-STORE DIRECTORY")
