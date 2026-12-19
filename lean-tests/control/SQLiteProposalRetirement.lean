import HydraAdmissionLaws.ReservationGrantTrace
import HydraCompletionSQLite.Reserved.Retirement
import HydraAdmission.ReservationGrantTrace
import HydraAdmissionSQLite.GrantProposalJournal
import HydraAuthority.ProposalRetirement
import HydraCompletionApi.ReservedGrant
import Mathlib.Data.List.Perm.Basic

open Hydra.Completion
open Hydra.ProposalRetirement (Call Ledger)
open Hydra.Controller
open Hydra

private def old : Call := ⟨⟨1, 0⟩, 10, ⟨5, none, "original worker"⟩⟩
private def replacement : Call := ⟨old.key, 11, ⟨8, none, "replacement worker"⟩⟩
private def changed : Call := { old with request := { old.request with expected := some 0 } }

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

section
open ReservationGrantTrace

-- A private constructor once let clients supply a different proposal's
-- invocation by filling in the fields of an arbitrary Run.
example (trace : Run old) : Run old := by
  fail_if_success constructor
  exact trace

variable (pool : ReservedStore)
example : BaseIO (Run old) := run pool old
#guard_msgs (drop info) in
#check_failure (show BaseIO (Run old) from run pool changed)

private def retryCommitted (pool : ReservedStore) : IO Unit := do
  let calls ← IO.mkRef (#[] : Array Call)
  let dropFirst := { pool with grant := fun key operation request => do
    calls.modify (·.push ⟨key, operation, request⟩)
    let answer ← pool.grant key operation request
    if (← calls.get).size = 1 then throw (IO.userError "lost grant reply")
    return answer }
  let first ← run dropFirst old
  let .error _ := first.result | throw (IO.userError "expected an uncertain grant")
  expect ((← pool.held) == #[(old.key, 0)]) "the lost reply preceded the commit"
  let some second ← first.retry | throw (IO.userError "uncertain grant did not retry")
  let .ok (.grant (.recorded (.granted 0))) := second.result
    | throw (IO.userError "the original grant did not replay")
  expect (← second.retry).isNone "retried a confirmed comparison"
  expect (decide ((← calls.get) = #[old, old])) "grant retry changed the original proposal"

end

private structure Fixture where
  lean : String
  file : String
  sqlite : System.FilePath
  directory : System.FilePath

private def Fixture.database (fixture : Fixture) (lane : String) : System.FilePath :=
  fixture.directory / s!"{lane}.sqlite"

private def Fixture.pool (fixture : Fixture) (lane : String) : IO ReservedStore :=
  ReservedSQLite.openStore fixture.sqlite (fixture.database lane) lane 1

private def Fixture.ledger (fixture : Fixture) (lane : String) : IO Ledger :=
  ReservedSQLite.Retirement.openStore fixture.sqlite (fixture.database lane) lane 1

private def Fixture.journal (fixture : Fixture) (lane : String) :
    IO (GrantProposalJournal.Journal UInt64 UInt64 String) :=
  SQLiteGrantProposalJournal.openJournal fixture.sqlite (fixture.directory / "journal.sqlite") lane

private def Fixture.launch (fixture : Fixture) (mode : String) :
    IO (IO.Process.Child {stdin := .null}) :=
  IO.Process.spawn {
    cmd := fixture.lean
    stdin := .null
    args := #["--run", fixture.file, mode, fixture.lean, fixture.file, fixture.sqlite.toString,
      fixture.directory.toString] }

private def Fixture.check (fixture : Fixture) (mode : String) : IO Unit := do
  expect ((← (← fixture.launch mode).wait) == 0) s!"{mode} failed"

private def Fixture.waitFor (fixture : Fixture) (marker : String) : IO Unit := do
  for _ in [:400] do
    if ← (fixture.directory / marker).pathExists then return
    IO.sleep 20
  throw (IO.userError s!"timed out waiting for {marker}")

private abbrev Allocation := Key × UInt64
private abbrev Reference := ProposalRetirement.State Allocation Unit UInt64 UInt64 Unit String

private def referenceCall (call : Call) :
    GrantProposal.Call UInt64 UInt64 (ReservedGrant.Placement Allocation Unit String) :=
  ⟨call.key, call.operation, ⟨call.request.claimant, call.request.expected,
    ⟨(), [(call.key, call.operation)], call.request.descriptor⟩⟩⟩

private def referenceSubmit (reference : Reference) (call : Call) :=
  let allow : Reservation.State Allocation Unit → Reservation.Proposal Allocation (Key × UInt64 × Unit) → Prop :=
    fun _ _ => True
  letI : DecidableRel allow := fun _ _ => isTrue trivial
  ProposalRetirement.submit (fun _ (_ : Unit) => (1 : Nat)) (fun _ _ _ => 1)
    allow allow reference (referenceCall call)

private inductive Action where
  | submit (call : Call)
  | retire (call : Call) (allowed : Bool)

private def expectEqual [DecidableEq α] [Repr α] (context : String) (actual expected : α) : IO Unit :=
  expect (decide (actual = expected))
    s!"trace divergence at {context}\nexpected {repr expected}\nobserved {repr actual}"

private def runAction (ledger : Ledger) (reference : Reference) (action : Action)
    (deliver : Bool) : IO Reference := do
  match action with
  | .submit call =>
    let (expected, next) := referenceSubmit reference call
    let actual ← ledger.submit call
    if deliver then expectEqual "submit reply" actual expected
    return next
  | .retire call allowed =>
    let (expected, next) := ProposalRetirement.retire reference (referenceCall call) allowed
    let actual ← ledger.retire call allowed
    if deliver then expectEqual "retirement reply" actual expected
    return next

private def compareRetained (ledger : Ledger) (reference : Reference) : IO Unit := do
  for call in [old, changed, replacement] do
    expectEqual "retained proposal observation" (← ledger.observe call)
      (ProposalRetirement.lookup reference (referenceCall call))
  let dispatch : Option (GrantRecovery.Dispatch UInt64 UInt64 String) :=
    (reference.authority.completion.pendingDispatch old.key).map fun pending =>
      ⟨pending.operation, pending.claimant, pending.assignment, pending.descriptor.work⟩
  expectEqual "dispatch binding" (← ledger.pool.dispatch old.key) dispatch
  let held ← ledger.pool.held
  expectEqual "number of charged slots" held.size reference.authority.reservation.held.card
  expectEqual "charged assignments" held.toList (dispatch.toList.map fun pending => (old.key, pending.assignment))

private def Fixture.runTrace (fixture : Fixture) (name : String) (trace : List Action)
    (dropReply : Option Nat) (hideRetirement := false) : IO Unit := do
  let openLedger := fixture.ledger name
  (← openLedger).pool.reserve old.key
  let mut reference : Reference :=
    ProposalRetirement.State.initial ⟨⟨∅, ()⟩, GrantRecovery.State.empty.reserve old.key⟩
  for (action, index) in trace.zipIdx do
    let ledger ← openLedger
    reference ← runAction ledger reference action (some index != dropReply)
    let reopened ← openLedger
    let observed := if hideRetirement then
      { reopened with observe := fun call => do
          let actual ← reopened.observe call
          return actual.filter fun result => decide (result ≠ .retired) }
      else reopened
    compareRetained observed reference

private def Fixture.compareTraces (fixture : Fixture) : IO Unit := do
  let actions := [Action.submit old, .retire old true, .submit replacement]
  let histories := actions.permutations
  for (history, number) in histories.zipIdx do
    for cut in [none, some 1, some 2, some 3] do
      let name := s!"trace-{number}-{cut.getD 0}"
      try
        fixture.runTrace name ([.retire old false] ++ history ++ [.submit old, .retire changed true]) cut
      catch error =>
        throw (IO.userError s!"{name}: {error}")
  let .error divergence ←
      (fixture.runTrace "trace-omitted-retirement" [.retire old true] (some 0) (hideRetirement := true)).toBaseIO
    | throw (IO.userError "a hidden retirement passed the differential check")
  expect ((divergence.toString.splitOn "trace divergence at retained proposal observation").length == 2)
    s!"the ablation failed for an unrelated reason: {divergence}"

private def Fixture.exercise (fixture : Fixture) : IO Unit := do
  let delayed ← fixture.launch "delay-legacy-grant"
  try
    fixture.waitFor "opened"
    fixture.check "record-retirement"
  finally
    IO.FS.writeFile (fixture.directory / "send") ""
  expect ((← delayed.wait) == 0) "a legacy grant crossed the retirement fence"
  fixture.check "recover-retirement"
  fixture.check "record-grant"
  fixture.check "recover-grant"
  fixture.compareTraces

def main : List String → IO Unit
  | [mode, lean, file, sqlite, directory] => do
    let fixture : Fixture := ⟨lean, file, sqlite, directory⟩
    match mode with
    | "exercise" => fixture.exercise
    | "delay-legacy-grant" =>
      let journal ← fixture.journal "retirement-first"
      let pool ← fixture.pool "retirement-first"
      let .pending ← journal.prepare old | throw (IO.userError "could not prepare the original call")
      pool.reserve old.key
      IO.FS.writeFile (fixture.directory / "opened") ""
      fixture.waitFor "send"
      let .error _ ← (pool.grant old.key old.operation old.request).toBaseIO
        | throw (IO.userError "a previously opened stock caller bypassed the fence")
      expect ((← pool.held).isEmpty && (← pool.lookupGrantReceipt old.key old.operation old.request).isNone)
        "the stock grant left a slot or a comparison at a retired key"
    | "record-retirement" =>
      let ledger ← fixture.ledger "retirement-first"
      let .declined ← ledger.retire old false | throw (IO.userError "retirement did not check permission")
      expect ((← ledger.observe old).isNone) "a declined withdrawal recorded evidence"
      let .observed .retired ← ledger.retire old true | throw (IO.userError "exact retirement did not commit")
    | "recover-retirement" =>
      let ledger ← fixture.ledger "retirement-first"
      let journal ← fixture.journal "retirement-first"
      let #[original] ← journal.pending | throw (IO.userError "the caller's original preparation was lost")
      expect (decide (original = old)) "retirement recovery changed the prepared call"
      expect (decide ((← ledger.observe original) = some .retired ∧
        (← ledger.retire original false) = .observed .retired ∧
        (← ledger.submit original) = .retired)) "a cold caller could not recover its retained fence"
      expect (decide ((← ledger.observe changed) = some .conflict ∧
        (← ledger.retire changed true) = .observed .conflict ∧
        (← ledger.submit changed) = .conflict)) "a changed binding replayed as an exact retirement"
      let .grant (.grant (.recorded (.granted 0))) ← ledger.submit replacement
        | throw (IO.userError "a distinct replacement could not acquire the slot")
      expect (decide ((← ledger.submit original) = .retired) &&
        (← ledger.pool.held) == #[(replacement.key, 0)] &&
        (← ledger.pool.lookupGrantReceipt old.key old.operation old.request).isNone)
        "the archived retirement was converted to an ordinary comparison"
    | "record-grant" =>
      let pool ← fixture.pool "grant-first"
      let journal ← fixture.journal "grant-first"
      let .pending ← journal.prepare old | throw (IO.userError "could not prepare the original call")
      pool.reserve old.key
      retryCommitted pool
    | "recover-grant" =>
      let ledger ← fixture.ledger "grant-first"
      let journal ← fixture.journal "grant-first"
      let #[original] ← journal.pending | throw (IO.userError "the original preparation was lost")
      expect (decide (original = old)) "grant recovery changed the prepared call"
      expect (decide ((← ledger.retire original true) = .observed (.comparison (.recorded (.granted 0))) ∧
        (← ledger.retire original false) = .observed (.comparison (.recorded (.granted 0))) ∧
        (← ledger.observe original) = some (.comparison (.recorded (.granted 0))) ∧
        (← ledger.submit original) = .grant (.grant (.recorded (.granted 0)))))
        "retirement superseded a historical comparison"
      let some dispatch ← ledger.pool.dispatch old.key | throw (IO.userError "the original dispatch was lost")
      expect (dispatch.operation == old.operation && (← ledger.pool.held) == #[(old.key, 0)])
        "observing the original decision changed its live hold or worker"
      let .grant .reservationRefused ← ledger.submit replacement
        | throw (IO.userError "the retained original hold failed to consume the last slot")
    | _ => throw (IO.userError "unknown retirement fixture mode")
  | _ => throw (IO.userError "expected mode, pinned Lean, this test, pinned SQLite, and scratch directory")
