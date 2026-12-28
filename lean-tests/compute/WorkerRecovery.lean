import HydraWorkerRecoverySQLite.Recovery
import HydraWorker.ExecutionAuthority.Core
import HydraCompletionSQLite.Reserved
import HydraTestSupport.Assertions

open Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)
open Hydra.TestSupport (require)

private def grant (store : ReservedStore) (key : Key) (operation : UInt64)
    (expected : Option Authorized.Assignment := none) : IO (Dispatch UInt64 UInt64 String) := do
  let claimant : UInt64 := 5
  let descriptor := "recorded 'profile'\n\x00"
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key operation ⟨claimant, expected, descriptor⟩
    | throw (IO.userError "expected a held test grant")
  return ⟨operation, claimant, assignment, descriptor⟩

private def seed (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "recovery" 8
  let legacyKey : Key := ⟨1, 1⟩
  let legacy ← grant store legacyKey 1
  let tooLate ← (openSQLite sqlite db).toBaseIO
  require (!tooLate.isOk) "a new launch journal accepted a pool with held legacy work"
  require (!(← isEnabledSQLite sqlite db)) "failed activation changed the pool's launch mode"
  require (← store.release legacyKey legacy.assignment) "legacy fixture slot was not discharged"
  discard <| openSQLite sqlite db
  require (← isEnabledSQLite sqlite db) "first activation was not recorded"
  discard <| grant store ⟨2, 1⟩ 2

private def observeLostReply (sqlite db : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite db "recovery" 8
  let journal ← openSQLite sqlite db
  let key : Key := ⟨2, 1⟩
  let some dispatch ← store.dispatch key | throw (IO.userError "missing committed grant")
  require (decide ((← journal.claim ⟨key, dispatch⟩) = .acquired)) "fresh claim was not recorded"

-- One slot per generation and assignment, not one per request or full
-- handle. Refuse all fresh authority reads after the initial attachments.
private def cacheOrder : IO Unit := do
  let first : Handle UInt64 UInt64 String := ⟨⟨9, 2⟩, ⟨4, 5, 1, "job"⟩⟩
  let earlier := { first with key := ⟨9, 1⟩ }
  let other := { first with key := ⟨8, 2⟩ }
  let successor := { first with dispatch := { first.dispatch with assignment := 2^128 + 1 } }
  let fresh ← IO.mkRef true
  let worker ← openDirectWorker none (fun h => (⟨fun _ => do
      unless ← fresh.get do throw (IO.userError "cache hit consulted dispatch")
      return some h.dispatch,
    fun _ _ _ _ => throw (IO.userError "unexpected resolve")⟩ : Execution UInt64 UInt64 String))
    (fun h => pure (h == earlier)) (fun _ => pure ()) (fun _ _ => pure false) none
  let order := #[first, earlier, other, successor]
  for h in order do require ((← worker.bind h) == .bound) "lost distinct binding"
  fresh.set false
  require ((← worker.revoke earlier) == some .quiescent) "revoke changed the wrong generation"
  require ((← worker.inventory).map Prod.fst == order) "inventory reordered on revoke"
  require ((← worker.settle earlier) == .settled true) "wrong release target"
  let changed := { earlier with dispatch := { earlier.dispatch with descriptor := "replacement" } }
  require ((← worker.bind changed) == .conflict && (← worker.settle changed) == .unknown &&
    (← worker.observe changed).isNone) "tombstone admitted a changed dispatch"
  require ((← worker.bind earlier) == .bound && (← worker.settle earlier) == .settled false &&
    (← worker.start earlier) == .unavailable) "tombstone permitted relaunch or release"
  let remaining ← worker.inventory
  require (remaining.map Prod.fst == #[first, other, successor] && remaining.all (·.2.phase == .pending))
    "settlement removed or disturbed a neighboring binding"

private def recover (sqlite db : System.FilePath) : IO Unit := do
  cacheOrder
  let store ← ReservedSQLite.openStore sqlite db "recovery" 8
  let journal ← openSQLite sqlite db
  let oldKey : Key := ⟨2, 1⟩
  let some old ← store.dispatch oldKey | throw (IO.userError "missing original grant")
  require (decide ((← journal.read ⟨oldKey, old⟩) = .claimed)) "reopening lost the claimed launch"
  require (decide ((← journal.claim ⟨oldKey, old⟩) = .alreadyClaimed)) "exact retry granted a second launch"
  require (decide ((← journal.claim ⟨oldKey, { old with claimant := 7 }⟩) = .refused))
    "wrong claimant could claim"
  require (decide ((← journal.retire ⟨oldKey, { old with descriptor := "altered" }⟩) = .unavailable))
    "wrong profile could retire"
  let .committed ← store.resolve oldKey old.claimant old.assignment .succeeded
    | throw (IO.userError "fixture resolve failed")
  require (decide ((← journal.retire ⟨oldKey, old⟩) = .claimed)) "logical completion made the claim unused"
  require (decide ((← journal.claim ⟨oldKey, old⟩) = .refused)) "retired claim was reacquired"
  require ((← store.held).contains (oldKey, old.assignment)) "ambiguous work lost its capacity hold"

  let staleKey : Key := ⟨3, 1⟩
  let stale ← grant store staleKey 3
  let current ← grant store staleKey 4 (some stale.assignment)
  require (decide ((← journal.claim ⟨staleKey, stale⟩) = .refused)) "superseded held assignment could launch"
  require (decide ((← journal.retire ⟨staleKey, stale⟩) = .unused)) "unclaimed superseded assignment could not retire"
  require (decide ((← journal.claim ⟨staleKey, current⟩) = .acquired)) "current assignment could not launch"

  let raceKey : Key := ⟨4, 1⟩
  let race ← grant store raceKey 5
  let peer ← openSQLite sqlite db
  let left ← IO.asTask (journal.claim ⟨raceKey, race⟩) (prio := .dedicated)
  let right ← IO.asTask (peer.claim ⟨raceKey, race⟩) (prio := .dedicated)
  let left ← IO.ofExcept (← IO.wait left)
  let right ← IO.ofExcept (← IO.wait right)
  require (decide ((left, right) = (.acquired, .alreadyClaimed) ∨
    (left, right) = (.alreadyClaimed, .acquired))) "exactly one racing launch must win"

  let retireKey : Key := ⟨5, 1⟩
  let retiring ← grant store retireKey 6
  let left ← IO.asTask (journal.claim ⟨retireKey, retiring⟩) (prio := .dedicated)
  let right ← IO.asTask (peer.retire ⟨retireKey, retiring⟩) (prio := .dedicated)
  let left ← IO.ofExcept (← IO.wait left)
  let right ← IO.ofExcept (← IO.wait right)
  require (decide ((left, right) = (.acquired, .claimed) ∨ (left, right) = (.refused, .unused)))
    "claim and retirement had incompatible receipts"
  require (decide ((← journal.claim ⟨retireKey, retiring⟩) = .refused)) "claim succeeded after retirement"

  let beforeClaim : Handle UInt64 UInt64 String := ⟨⟨6, 1⟩, ← grant store ⟨6, 1⟩ 7⟩
  let first ← openWorker store (fun _ => pure ()) (fun _ => pure false) (some journal)
  let second ← openWorker store (fun _ => pure ()) (fun _ => pure false) (some peer)
  require (decide ((← first.bind beforeClaim) = .bound)) "first worker could not bind"
  require (decide ((← second.bind beforeClaim) = .bound)) "second worker did not bind before the claim"
  require (decide ((← first.start beforeClaim) = .started)) "first worker could not consume the claim"
  require (decide ((← second.start beforeClaim) = .unavailable)) "second worker launched the same handle"
  require ((← second.revoke beforeClaim).isNone) "a process-local pending binding certified prior work stopped"
  require (decide ((← second.settle beforeClaim) = .busy)) "ambiguous prior work could settle"
  require ((← store.held).contains (beforeClaim.key, beforeClaim.dispatch.assignment))
    "a racing retirement dropped the older physical hold"

  let unused : Handle UInt64 UInt64 String := ⟨⟨7, 1⟩, ← grant store ⟨7, 1⟩ 8⟩
  require (decide ((← first.bind unused) = .bound)) "unused handle was not bound"
  require (decide ((← first.revoke unused) = some .quiescent)) "unused handle could not retire"
  require (decide ((← second.bind unused) = .bound)) "durable retirement was not recovered"
  require (decide ((← second.start unused) = .unavailable)) "recovered retirement reopened a launch"
  require (decide ((← second.settle unused) = .settled true)) "recovered unused hold could not settle"
  IO.println "Recovered exact durable launch claims and unused retirements"

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed sqlite database
  | ["claim", sqlite, database] => observeLostReply sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | _ => throw (IO.userError "expected seed|claim|recover SQLITE DATABASE")
