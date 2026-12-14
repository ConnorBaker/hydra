import HydraAdmission.RetiringAdmission
import HydraCompletionSQLite.Reserved.Retirement
import HydraAdmission.SQLiteGrantProposalJournal

open Hydra.Completion
open Hydra.ProposalRetirement (Call Ledger)
open Hydra.Controller
open Hydra.Controller.GrantProposalJournal (Journal)
open Hydra.PreparedPlacement (Policy)

private def old : Call := ⟨⟨1, 0⟩, 10, ⟨5, none, "original worker"⟩⟩
private def other : Call := ⟨old.key, 11, ⟨6, none, "another pending worker"⟩⟩
private def replacement : Call := ⟨old.key, 12, ⟨8, none, "replacement worker"⟩⟩

private def inventory : LiveAdmission.Inventory UInt64 UInt64 String :=
  ⟨"frame", #[⟨old.key, .realization, #[
    ⟨"original", "a", old.operation, old.request.claimant, old.request.descriptor⟩,
    ⟨"changed", "a", old.operation, old.request.claimant, "stale offer with changed binding"⟩,
    ⟨"another", "b", other.operation, other.request.claimant, other.request.descriptor⟩,
    ⟨"replacement", "c", replacement.operation, replacement.request.claimant, replacement.request.descriptor⟩]⟩]⟩

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def once (journal : Journal UInt64 UInt64 String) (ledger : Ledger) (policy : Call → IO Policy) :
    IO RetiringAdmission.Sweep := do
  let report ← IO.mkRef (none : Option RetiringAdmission.Sweep)
  let .stopped ← RetiringAdmission.run journal ledger "fixture" 1 (pure inventory) (fun snapshot => pure snapshot.plan)
    policy (fun _ action => some <$> action) (pure .stop) (fun sweep => report.set (some sweep))
    | throw (IO.userError "the admission runner did not stop after one sweep")
  let some observed ← report.get | throw (IO.userError "the sweep supplied no observations")
  return observed

private def unresolved (ledger : Ledger) : IO Unit := do
  expect ((← ledger.pool.held).isEmpty && (← ledger.pool.dispatch old.key).isNone)
    "an alternate was submitted while a pending operation remained live"

private def retirementWins (sqlite directory : System.FilePath) : IO Unit := do
  let db := directory / "retirement.sqlite"
  let storeFile := directory / "retirement-proposals.sqlite"
  let ledger ← ReservedSQLite.Retirement.openStore sqlite db "fixture" 1
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite storeFile "admission"
  let .pending ← journal.prepare old | throw (IO.userError "the original call was not prepared")
  let waited ← once journal ledger (fun _ => pure .wait)
  let #[.observed _ (.ok none)] := waited.retirement
    | throw (IO.userError "temporary deferral issued a retirement request")
  unresolved ledger

  let losesReply := { ledger with retire := fun call permitted => do
    let .observed .retired ← ledger.retire call permitted
      | throw (IO.userError "the fixture could not retire the original call")
    throw (IO.userError "lost reply after retirement committed") }
  let lost ← once journal losesReply (fun _ => pure .withdraw)
  let #[.observed _ (.ok none), .withdrawal _ (.error cause)] := lost.retirement
    | throw (IO.userError "a lost retirement reply was classified as confirmation")
  expect (cause.toString.contains "lost reply after retirement committed") "the injected cut was not observed"
  unresolved ledger
  expect (decide ((← ledger.observe old) = some .retired)) "the authority did not retain the lost fence"
  let .pending ← journal.prepare other | throw (IO.userError "the independent operation was not prepared")

  let reopened ← ReservedSQLite.Retirement.openStore sqlite db "fixture" 1
  let restarted ← SQLiteGrantProposalJournal.openJournal sqlite storeFile "admission"
  let _ ← once restarted reopened (fun _ => pure .wait)
  unresolved reopened

  let report ← once restarted reopened (fun _ => pure .withdraw)
  let #[.submission chosen _] := report.admission
    | throw (IO.userError "expected one fresh alternative after observing both exact retirements")
  expect (decide (chosen = replacement)) "the planner selected a retired operation or reused its key"
  expect (decide ((← reopened.observe other) = some .retired) &&
      (← reopened.pool.held) == #[(replacement.key, 0)])
    "retiring the last pending operation did not permit the distinct replacement"
  expect ((← restarted.pending).size == 2 && (← reopened.pool.lookupGrantReceipt old.key
      old.operation old.request).isNone)
    "a retirement tombstone was written into the comparison journal"

private def grantWins (sqlite directory : System.FilePath) : IO Unit := do
  let ledger ← ReservedSQLite.Retirement.openStore sqlite (directory / "grant.sqlite") "fixture" 1
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite (directory / "grant-proposals.sqlite") "admission"
  let .pending ← journal.prepare old | throw (IO.userError "the raced call was not prepared")
  let committed ← IO.mkRef false
  let races := { ledger with
    observe := fun call => do
      if ← committed.get then throw (IO.userError "an extra history read after the known comparison is unavailable")
      ledger.observe call
    retire := fun call permitted => do
      ledger.pool.reserve call.key
      let .grant (.grant (.recorded (.granted 0))) ← ledger.submit call
        | throw (IO.userError "the original grant did not win before retirement")
      committed.set true
      ledger.retire call permitted }
  let report ← once journal races (fun _ => pure .withdraw)
  let #[.observed _ (.ok none), .withdrawal _ (.ok (.observed (.comparison (.recorded (.granted 0)))))] :=
    report.retirement | throw (IO.userError "retirement did not recover the concurrently recorded comparison")
  let #[.recovered _ (.lookedUp (.ok (some (.recorded (.granted 0)))) (some (.ok .settled)))] :=
    report.admission | throw (IO.userError "the known comparison missed the ordinary caller settlement")
  let .settled recorded (.granted 0) ← journal.lookup old.key old.operation
    | throw (IO.userError "reconciliation discarded the winning receipt")
  expect (decide (recorded = old) && (← ledger.pool.held) == #[(old.key, 0)])
    "recovery changed the original hold or its exact request"

-- The same operation can be both retired and granted across independent
-- histories. A substitute must keep even a delayed submit on the fenced pool.
private def independentHistories (first second : Ledger) : IO Unit := do
  first.pool.reserve old.key
  second.pool.reserve old.key
  let mixed := { first with submit := second.submit }
  let delayed := mixed.submit old
  let .observed .retired ← mixed.retire old true
    | throw (IO.userError "the first history did not retire the prepared operation")
  let .retired ← first.submit old
    | throw (IO.userError "a late submit crossed the original fence")
  let .grant (.grant (.recorded (.granted assignment))) ← delayed
    | throw (IO.userError "the independent history unexpectedly shared the fence")
  expect (decide ((← mixed.observe old) = some .retired) && (← mixed.pool.held).isEmpty &&
      (← second.pool.held) == #[(old.key, assignment)])
    "the two histories failed to retain their independent decisions"

def main : List String → IO Unit
  | [sqlite, directory] => do
    retirementWins sqlite directory
    grantWins sqlite directory
    let openPool := fun file => ReservedSQLite.Retirement.openStore sqlite
      (System.FilePath.mk directory / file) "fixture" 1
    independentHistories (← openPool "first.sqlite") (← openPool "second.sqlite")
  | _ => throw (IO.userError "expected pinned SQLite and a scratch directory")
