import HydraEvaluationShardSQLite.Registry

open Hydra.Controller.ShardAuthority.SQLite

private def root : Obligation := ⟨"root", "a,b,c"⟩
private def parent : Parent := ⟨"parent:\"\n", "bound input:\nπ", root⟩
private def successors : Array Obligation := #[⟨"left\":", "b"⟩, ⟨"right'\n", "c"⟩]
private def replacement : Assignment := ⟨2, "replacement"⟩
private def settlement : Command := .settle root.id replacement "a" "sealed:證拠" successors
private def partitionParent : Parent := { parent with id := "static peers", root := ⟨"whole", "b,c"⟩ }
private def left : Obligation := successors[0]'(by decide)
private def right : Obligation := successors[1]'(by decide)
private def different : Obligation := { left with scope := "different scope" }
private def partition : Array Obligation := #[right, left]
private def peerAssignment : Assignment := ⟨1, "peer-journal"⟩
private def abandonPeer : Command := .abandon left.id peerAssignment

private def check (condition : Prop) [Decidable condition] (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def verify : CheckSettlement := fun bound original assignment covered evidence children => do
  check (bound = parent ∧ original = root) "verification received the wrong immutable binding"
  if assignment.epoch == 2 then
    check (assignment = replacement) "verification received the wrong worker for this epoch"
  let scopes := children.map (·.scope)
  return covered == "a" && evidence == "sealed:證拠" &&
    scopes.size == 2 && scopes.contains "b" && scopes.contains "c"

private def observe (registry : Registry) (bound := parent) : IO Snapshot := do
  let some state ← registry.snapshot bound.id | throw (IO.userError "parent was not retained")
  check (state.parent = bound) "parent input or root changed"
  return state

private def findEntry (state : Snapshot) (id : String) : IO Entry := do
  let some entry := state.entries.find? (·.obligation.id == id)
    | throw (IO.userError s!"missing obligation {repr id}")
  return entry

private def observePeers (registry : Registry) (bound : Parent) (expected : Array Obligation) : IO Unit := do
  let state ← observe registry bound
  check (state.entries.size = expected.size) "initial peer frontier had missing or extra entries"
  for scope in expected do
    check ((← findEntry state scope.id) = ⟨scope, none, 0, none, none⟩)
      "registration did not install each real peer at epoch zero with no predecessor"

private def seedPartitions (registry : Registry) : IO Unit := do
  check ((← registry.ensurePartition partitionParent #[]) = .conflict) "empty partition created a parent"
  check ((← registry.ensurePartition partitionParent #[left, different]) = .conflict)
    "duplicate partition key created a parent"
  check ((← registry.snapshot partitionParent.id) = none) "rejected partitions left a parent"
  check ((← registry.ensurePartition partitionParent partition) = .created) "initial partition was refused"
  check ((← registry.ensure partitionParent) = .conflict) "dynamic registration changed the initial partition"
  check ((← registry.ensurePartition parent #[root]) = .conflict) "partition registration changed a dynamic root"
  observePeers registry partitionParent partition

  let raced := { partitionParent with id := "competing static peers" }
  let altered := #[right, different]
  let first ← IO.asTask (registry.ensurePartition raced partition)
  let second ← IO.asTask (registry.ensurePartition raced altered)
  let winner ← match ← IO.ofExcept (← IO.wait first), ← IO.ofExcept (← IO.wait second) with
    | .created, .conflict => pure partition
    | .conflict, .created => pure altered
    | _, _ => throw (IO.userError "competing partition bindings did not yield one winner")
  observePeers registry raced winner

private def advancePeer (registry : Registry) : IO Unit := do
  check ((← registry.ensurePartition partitionParent partition.reverse) = .existing)
    "reordering initial peers changed the committed descriptor"
  check ((← registry.submit partitionParent.id "claim-peer" (.claim left.id 0 peerAssignment.worker)) =
    .recorded (.assigned peerAssignment)) "the retained left peer could not be assigned"
  check ((← registry.submit partitionParent.id "abandon-peer" abandonPeer) = .recorded .abandoned)
    "one initial peer could not retire independently"

private def recoverPeers (registry : Registry) : IO Unit := do
  check ((← registry.ensurePartition partitionParent partition.reverse) = .existing)
    "retirement changed the retained initial partition"
  check ((← registry.ensurePartition partitionParent #[left]) = .conflict) "omitting a peer rebound the partition"
  check ((← registry.ensurePartition partitionParent #[right, different]) = .conflict) "peer scope was rebound"
  check ((← registry.ensurePartition { partitionParent with input := "other" } partition) = .conflict)
    "the partition reopened under a different input"
  let snapshot ← observe registry partitionParent
  check (snapshot.entries.size = 2) "a conflicting replay changed the partition"
  check ((← findEntry snapshot left.id) = ⟨left, none, 1, some peerAssignment.worker, some abandonPeer⟩)
    "replaying the partition reset the retired left peer"
  check ((← findEntry snapshot right.id) = ⟨right, none, 0, none, none⟩)
    "replaying the partition changed the outstanding right peer"

-- Preserve the descriptor while disturbing only its retained obligations.
private def checkPartitionRows (sqlite : System.FilePath) : IO Unit := IO.FS.withTempDir fun scratch => do
  let key := blob partitionParent.id
  let rows := "hydra_shard_obligations"
  let peer := s!"parent={key} AND shard={blob left.id}"
  let damaged := fun name change => do
    let path := scratch / name
    let port ← openRegistry sqlite path verify
    check ((← port.ensurePartition partitionParent partition) = .created) "missing static test parent"
    let result ← IO.Process.output {
      cmd := sqlite.toString, args := #["-batch", "-bail", "-init", "/dev/null", "-ifexists", "--",
        path.toString, change] }
    unless result.exitCode == 0 do throw (IO.userError result.stderr)
    check ((← port.ensurePartition partitionParent partition.reverse) = .conflict)
      s!"accepted an unchanged descriptor with {name}"
  damaged "missing peer" s!"DELETE FROM {rows} WHERE {peer};"
  damaged "changed scope" s!"UPDATE {rows} SET scope={blob different.scope} WHERE {peer};"
  -- Leading whitespace preserves the decoded JSON but changes the BLOB used for lookup.
  damaged "noncanonical key" s!"UPDATE {rows} SET shard=CAST(X'20'||shard AS BLOB) WHERE {peer};"
  damaged "noncanonical scope" s!"UPDATE {rows} SET scope=CAST(X'20'||scope AS BLOB) WHERE {peer};"
  damaged "false predecessor" s!"UPDATE {rows} SET predecessor={blob right.id} WHERE {peer};"
  damaged "extra peer" s!"INSERT INTO {rows}(parent,shard,scope) VALUES ({key},{blob root.id},{blob root.scope});"

  let child : Obligation := ⟨"deferred", left.scope⟩
  let port ← openRegistry sqlite (scratch / "delegated") fun bound original assignment covered evidence children =>
    pure (bound == partitionParent && original == left && assignment == peerAssignment &&
      covered == "" && evidence == "defer" && children == #[child])
  check ((← port.ensurePartition partitionParent partition) = .created) "missing delegation parent"
  check ((← port.submit partitionParent.id "claim" (.claim left.id 0 peerAssignment.worker)) =
    .recorded (.assigned peerAssignment)) "peer was not assigned"
  check ((← port.submit partitionParent.id "delegate" (.settle left.id peerAssignment "" "defer" #[child])) =
    .recorded .settled) "peer did not delegate"
  check ((← port.ensurePartition partitionParent partition.reverse) = .existing)
    "a successor was mistaken for an original peer"
  let state ← observe port partitionParent
  check ((← findEntry state child.id).predecessor = some left.id) "retry lost the successor"

private def replaceDuringVerification (sqlite database : System.FilePath) : IO Unit := do
  let raced := {parent with id := "verification race"}
  let entered ← IO.Promise.new (α := Unit)
  let resume ← IO.Promise.new (α := Unit)
  let delayed ← openRegistry sqlite database fun bound original assignment covered evidence children => do
    let result ← verify {bound with id := parent.id} original assignment covered evidence children
    check (bound = raced) "verification changed the parent of a concurrent settlement"
    entered.resolve ()
    let some () ← IO.wait resume.result? | throw (IO.userError "verifier could not resume")
    return result
  check ((← delayed.ensure raced) = .created) "could not create the concurrent parent"
  let first : Assignment := ⟨1, "old execution"⟩
  check ((← delayed.submit raced.id "claim" (.claim root.id 0 first.worker)) =
    .recorded (.assigned first)) "could not claim the concurrent root"
  let proposed := Command.settle root.id first "a" "sealed:證拠" successors
  let pending ← IO.asTask (delayed.submit raced.id "compare-after-check" proposed)
  let some () ← IO.wait entered.result? | throw (IO.userError "verifier did not begin")
  let current : Assignment := ⟨2, "current execution"⟩
  try
    check ((← delayed.submit raced.id "replace" (.claim root.id 1 current.worker)) =
      .recorded (.assigned current)) "replacement could not proceed during verification"
  finally resume.resolve ()
  check ((← IO.ofExcept (← IO.wait pending)) = .recorded .refused)
    "verified evidence from an earlier assignment changed the current frontier"
  let some state ← delayed.snapshot raced.id | throw (IO.userError "concurrent parent disappeared")
  check (state.entries = #[⟨root, none, 2, some current.worker, none⟩])
    "a fresh comparison failed to preserve the replacement and unresolved root"

private def seed (sqlite database : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite database verify
  check ((← registry.submit parent.id "before-begin" (.claim root.id 0 "initial")) =
    .unknownParent) "unknown parent acquired a receipt"
  check ((← registry.ensure parent) = .created) "could not begin the parent"
  check ((← registry.ensure {parent with input := "other"}) = .conflict) "parent input was rebound"
  check ((← registry.ensure {parent with root := ⟨"other", root.scope⟩}) = .conflict)
    "parent root was rebound"
  check ((← registry.ensure parent) = .existing) "ensure did not replay the exact parent"
  let state ← observe registry
  check (state.entries = #[⟨root, none, 0, none, none⟩]) "initial parent has no exact root"

  let first ← IO.asTask (registry.submit parent.id "claim-a" (.claim root.id 0 "a"))
  let second ← IO.asTask (registry.submit parent.id "claim-b" (.claim root.id 0 "b"))
  let first ← IO.ofExcept (← IO.wait first)
  let second ← IO.ofExcept (← IO.wait second)
  let (accepted, acceptedOp, refused, refusedOp) ← match first, second with
    | .recorded (.assigned assigned), .recorded .refused => pure (assigned, "claim-a", "b", "claim-b")
    | .recorded .refused, .recorded (.assigned assigned) => pure (assigned, "claim-b", "a", "claim-a")
    | _, _ => throw (IO.userError "one competing claim must win and the other must be refused")
  check (accepted.epoch = 1) "the new assignment has the wrong epoch"
  check ((← registry.submit parent.id "replace" (.claim root.id 1 replacement.worker)) =
    .recorded (.assigned replacement)) "could not advance the epoch"
  check ((← registry.submit parent.id acceptedOp (.claim root.id 0 accepted.worker)) =
    .replayed (.assigned accepted)) "historical winning receipt did not replay after replacement"
  check ((← registry.submit parent.id refusedOp (.claim root.id 0 refused)) =
    .replayed .refused) "historical refusal did not replay after replacement"
  check ((← registry.submit parent.id refusedOp (.claim root.id 2 refused)) = .conflict)
    "reusing a refused operation identity with changed arguments changed authority"

  check ((← registry.submit parent.id "stale"
      (.settle root.id accepted "a" "sealed:證拠" successors)) = .recorded .refused)
    "a superseded child settled"
  check ((← registry.submit parent.id "wrong-execution" (.abandon root.id ⟨2, "wrong worker"⟩)) =
    .recorded .refused) "the correct epoch admitted a different worker"
  check ((← registry.submit parent.id "wrong-evidence"
      (.settle root.id replacement "a" "different certificate" successors)) = .recorded .refused)
    "a failed scope check accepted settlement"
  check ((← registry.submit parent.id "colliding-root"
      (.settle root.id replacement "a" "sealed:證拠" #[⟨root.id, "b"⟩, ⟨"fresh", "c"⟩])) =
    .recorded .refused) "a successor reused the predecessor's identity"
  check ((← registry.submit parent.id "colliding-successors"
      (.settle root.id replacement "a" "sealed:證拠" #[⟨"duplicate", "b"⟩, ⟨"duplicate", "c"⟩])) =
    .recorded .refused) "two successors reused the same identity"
  let after ← observe registry
  check (after.entries = #[⟨root, none, 2, some replacement.worker, none⟩])
    "a refused settlement changed the frontier or accepted assignment"
  replaceDuringVerification sqlite database
  seedPartitions registry

private def commit (sqlite database : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite database verify
  check ((← registry.submit parent.id "publish-split" settlement) = .recorded .settled)
    "the exact predecessor could not publish its successors"
  advancePeer registry

private def recover (sqlite database : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite database fun _ _ _ _ _ _ =>
    throw (IO.userError "retry rechecked a committed verifier dependency")
  let state ← observe registry
  check ((← findEntry state root.id).terminal = some settlement)
    "the terminal command lost its covered scope, evidence, or successors"
  check (state.entries.size = 3) "the terminal predecessor and its successors were not all visible"
  for child in successors do
    check ((← findEntry state child.id) = ⟨child, some root.id, 0, none, none⟩)
      "deferred scope was initialized with the wrong attributes"
  check ((← registry.submit parent.id "publish-split" settlement) = .replayed .settled)
    "the independent controller did not recover the original settlement"
  check ((← registry.submit parent.id "publish-split"
      (.settle root.id replacement "a" "sealed:證拠" successors.reverse)) = .replayed .settled)
    "permuting the successor map changed its settlement receipt"
  check ((← registry.submit parent.id "publish-split" (.abandon root.id replacement)) = .conflict)
    "a conflicting command reused the settlement receipt"
  check ((← observe registry) = state) "replay or conflict overwrote the committed frontier"
  let child := successors[0]'(by decide)
  let assignment : Assignment := ⟨1, "deferred-worker"⟩
  check ((← registry.submit parent.id "new-child" (.claim child.id 0 assignment.worker)) =
    .recorded (.assigned assignment)) "a retained successor could not be assigned"
  let abandon := Command.abandon child.id assignment
  check ((← registry.submit parent.id "child-failed" abandon) = .recorded .abandoned)
    "a current child could not record failure"
  check ((← findEntry (← observe registry) child.id).terminal = some abandon)
    "failure was not visible independently of the published split"
  recoverPeers registry
  checkPartitionRows sqlite
  IO.println "SQLite shard authority recovered the exact settlement, then assigned its retained successor"

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed sqlite database
  | ["commit", sqlite, database] => commit sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | _ => throw (IO.userError "expected seed|commit|recover SQLITE DATABASE")
