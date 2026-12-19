import HydraCompletionSQLite.Store
import HydraCompletionSQLite.Evidence
import HydraAdmission.Recoverable
import HydraCompletionSQLiteLaws.Store

open Hydra.Completion
open Hydra.Controller

private abbrev BytesStore := EvidenceStore UInt64 UInt64 String ByteArray

private def original : Key := ⟨(UInt64.size - 1).toUInt64, 18⟩
private def missing : Key := ⟨(UInt64.size - 1).toUInt64, 19⟩
private def reference := ByteArray.mk #[0, 255, 39, 10, 58, 128]

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def concurrently (left : IO α) (right : IO β) : IO (α × β) := do
  let start ← IO.Promise.new (α := Unit)
  let first ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> left)
  let second ← IO.asTask (prio := .dedicated) (IO.wait start.result! *> right)
  start.resolve ()
  return (← IO.ofExcept (← IO.wait first), ← IO.ofExcept (← IO.wait second))

private def openAttempt (store : BytesStore) (key : Key) : IO Unit := do
  store.reserve key
  require ((← store.grant key 1 ⟨8, none, "selected output"⟩) = .recorded (.granted 0))
    "attempt did not acquire the initial assignment"

private def record (sqlite database : System.FilePath) : IO Unit := do
  let store ← SQLiteEvidence.openStore sqlite database
  require ((← store.read missing) = .unknown) "a missing request was observed"
  require ((← store.resolve missing 8 0 .failed) = .unknown)
    "resolution created an unreserved request"
  openAttempt store original
  require ((← store.grant original 2 ⟨9, some 0, "replacement output"⟩) = .recorded (.granted 1))
    "the replacement did not acquire the assignment"
  require ((← store.resolve original 8 0 (.succeeded ByteArray.empty)) = .stale)
    "the replaced assignment committed evidence"
  require ((← store.read original) = .pending) "stale resolution changed the request"
  let uncertain := { store with resolve := fun key claimant assignment decision => do
    require ((← store.resolve key claimant assignment decision) = .committed)
      "authority did not commit the original evidence"
    throw (IO.userError "completion reply lost after commit") }
  let observed ← Recoverable.runEvidenced uncertain original
    (fun key dispatch => do
      require (key = original ∧ dispatch.claimant = 9 ∧ dispatch.assignment = 1 ∧
        dispatch.descriptor = "replacement output") "runner did not recover the current dispatch"
      return some reference)
    (fun _ _ checked => pure (some (.succeeded checked)))
  let ⟨.resolutionAttempted _ returned (.error (.userError "completion reply lost after commit")), decision⟩ :=
    observed | throw (IO.userError "runner did not expose an uncertain completion")
  require (returned = reference ∧ decision = .succeeded reference)
    "the runner lost the exact decision submitted for resolution"

private def verifyCompetingEvidence (first second : BytesStore) : IO Unit := do
  let key : Key := ⟨7, 11⟩
  openAttempt first key
  let claimed := reference.push 1
  let competing := reference.push 2
  let (left, right) ← concurrently
    (first.resolve key 8 0 (.succeeded claimed))
    (second.resolve key 8 0 (.succeeded competing))
  let winner ← match left, right with
    | .committed, .conflict => pure claimed
    | .conflict, .committed => pure competing
    | _, _ => throw (IO.userError "competing evidence did not produce one immutable decision")
  require ((← second.read key) = .terminal (.succeeded winner))
    "the terminal read did not retain the winner's evidence"

private def verifyGrantRace (first second : BytesStore) : IO Unit := do
  let key : Key := ⟨7, 12⟩
  openAttempt first key
  let (resolution, grant) ← concurrently
    (first.resolve key 8 0 (.succeeded reference))
    (second.grant key 2 ⟨9, some 0, "replacement"⟩)
  match resolution, grant with
  | .committed, .recorded .rejected =>
    require ((← second.read key) = .terminal (.succeeded reference))
      "a refused replacement changed the accepted decision"
  | .stale, .recorded (.granted 1) =>
    require ((← second.read key) = .pending) "a superseded resolution recorded a decision"
    require ((← second.resolve key 9 1 .cancelled) = .committed)
      "the winner could not resolve the still-pending attempt"
    require ((← first.read key) = .terminal .cancelled) "cancellation changed the observation"
  | _, _ => throw (IO.userError "replacement and resolution did not observe a legal order")

private def recover (sqlite database : System.FilePath) : IO Unit := do
  let first ← SQLiteEvidence.openStore sqlite database
  let second ← SQLiteEvidence.openStore sqlite database
  require ((← first.read original) = .terminal (.succeeded reference))
    "the replaced process did not observe the original reference bytes"
  require ((← second.readStatus original) = .terminal .succeeded)
    "readStatus did not project the accepted outcome"
  require ((← second.resolve original 9 1 (.succeeded reference)) = .alreadyCommitted)
    "exact retry did not confirm the committed evidence after losing the reply"
  require ((← second.resolve original 9 1 (.succeeded (reference.push 0))) = .conflict)
    "the original winner changed the evidence on retry"
  require ((← second.resolve original 9 1 .failed) = .conflict)
    "the original winner replaced a terminal success with failure"
  require ((← second.resolve original 8 0 (.succeeded reference)) = .stale)
    "a stale claimant replayed the current claimant's decision"
  require ((← second.dispatch original).isNone) "terminal request still had a pending dispatch"
  let resumed ← Recoverable.runEvidenced second original
    (fun _ _ => throw (IO.userError "replacement started a settled generation"))
    (fun _ _ (_ : ByteArray) => pure (some .failed))
  let .noDispatch := resumed.result
    | throw (IO.userError "settled generation was redispatched after reopening")
  require ((← second.grant original 1 ⟨8, none, "selected output"⟩) = .recorded (.granted 0))
    "the historical grant receipt was lost"
  let emptyKey : Key := ⟨7, 13⟩
  openAttempt first emptyKey
  require ((← first.resolve emptyKey 8 0 (.succeeded ByteArray.empty)) = .committed ∧
    (← second.read emptyKey) = .terminal (.succeeded ByteArray.empty))
    "empty evidence was lost or mistaken for NULL"
  verifyCompetingEvidence first second
  verifyGrantRace first second
  let legacy ← SQLite.openRecoverableStore sqlite database
  require ((← legacy.read original) = .unknown) "evidenced history overlapped legacy completion"
  let parked := database.withExtension "parked"
  IO.FS.rename database parked
  try
    let .error _ ← (second.read original).toBaseIO
      | throw (IO.userError "a storage error was reported as a successful observation")
    pure ()
  finally
    IO.FS.rename parked database
  IO.println "SQLite evidenced completion preserved recovery, exact bytes, and guarded conflicts."

-- A fixture binding from a numbered run to a claimant and assignment.
-- The delivery's session and build ID can change without granting new work.
private def report (commit : Bool) (sqlite database : System.FilePath)
    (key epoch seq value : String) : IO Unit := do
  let number := fun (s : String) => do
    let some n := s.toNat? | throw (IO.userError "invalid report identity")
    unless n < UInt64.size && toString n == s do throw (IO.userError "invalid report identity")
    pure n.toUInt64
  let [req, gen] := key.splitOn "/" | throw (IO.userError "invalid report key")
  let k : Key := ⟨← number req, ← number gen⟩
  let store ← SQLiteEvidence.openStore sqlite database
  let held : Key := ⟨12, 3⟩
  if commit then
    openAttempt store held
    let .recorded (.granted 1) ← store.grant held 2 ⟨9, some 0, "replacement output"⟩
      | throw (IO.userError "report fixture failed to grant the winning assignment")
  let result ← store.resolve k (← number epoch) (← number seq).toNat (.succeeded value.toUTF8)
  if commit then
    require (result = .committed) "initial report did not commit"
    IO.Process.exit 75
  require ((← store.read held) = .terminal (.succeeded "out:abc".toUTF8))
    "report replay changed the committed evidence"
  IO.println (match result with
    | .alreadyCommitted => "alreadyCommitted"
    | .unknown => "unknown"
    | .stale => "stale"
    | .conflict => "conflict"
    | .committed => "committed")

def main : List String → IO Unit
  | ["commit", sqlite, database, key, epoch, seq, value] => report true sqlite database key epoch seq value
  | ["replay", sqlite, database, key, epoch, seq, value] => report false sqlite database key epoch seq value
  | ["record", sqlite, database] => record sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | _ => throw (IO.userError "expected record|recover SQLITE DATABASE or commit|replay SQLITE DATABASE KEY EPOCH SEQ VALUE")
