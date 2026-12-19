module

import HydraAdmission.Recoverable
import HydraCompletionApi.GrantRecovery
import HydraCompletionSQLite.Reserved
import HydraEvaluationApi.Backend
import HydraEvaluationSQLite.Journal
import HydraEvaluationNixCache.IetsJournal
import HydraAdmission.AdmissionLoop
import HydraAdmissionSQLite.GrantProposalJournal
import HydraRegistry.EvaluationWork
import Std.Sync.Mutex
meta import HydraCompletionSQLite.Reserved
meta import HydraAdmission.AdmissionLoop
meta import HydraRegistry.EvaluationWork
meta import HydraAdmission.Recoverable
meta import HydraAdmissionSQLite.GrantProposalJournal
meta import HydraEvaluationNixCache.IetsJournal
meta import HydraEvaluationSQLite.Journal
public import HydraAdmissionLaws.AdmissionLoop

open Hydra Hydra.Completion

namespace HydraVMTest

private def expect [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"{label}: expected {repr expected}, got {repr actual}")

private def awaitWorker (label : String) (started : IO.Promise Unit) : IO Unit := do
  for _ in [:1000] do
    if ← started.isResolved then return ()
    IO.sleep 10
  throw (IO.userError s!"worker did not reach its gate: {label}")

namespace EvaluationWorkFixture

open Hydra.Controller
open Hydra.Evaluator

private abbrev Descriptor := EvaluationWork.Descriptor ByteArray
private abbrev Evidence := EvaluationWork.Evidence ByteArray ByteArray
private abbrev Dispatch := GrantRecovery.Dispatch UInt64 UInt64 Descriptor
private abbrev Store := RecoverableStore UInt64 UInt64 Descriptor

private def completionStore : IO Store := do
  let history ← Std.Mutex.new (GrantRecovery.State.empty : GrantRecovery.State UInt64 UInt64 Descriptor)
  return {
    reserve := fun key => history.atomically (modify (·.reserve key))
    grant := fun key operation request => history.atomically (modifyGet (·.grant key operation request))
    dispatch := fun key => history.atomically (do return (← get).pendingDispatch key)
    resolve := fun key claimant assignment outcome =>
      history.atomically (modifyGet (·.resolve key claimant assignment outcome))
    read := fun key => history.atomically (do return (← get).authority.read key)
  }

private def observedExit := "evaluation exited".toUTF8

private def launch (starts : IO.Ref Nat) (gate : Option (IO.Promise Unit × IO.Promise Unit))
    (input : ByteArray) : Backend ByteArray ByteArray Unit ByteArray where
  interpret := fun report => (["ci"], .ok report)
  run := fun report => do
    starts.modify (· + 1)
    report input
    if let some (published, release) := gate then
      published.resolve ()
      IO.wait release.result!
    report "second report".toUTF8
    return observedExit

private def accept (_ : Key) (dispatch : Dispatch) (evidence : Evidence) : IO Bool :=
  pure (decide (evidence.descriptor = dispatch.descriptor) &&
    evidence.terminal.reportCount == 2 && evidence.terminal.outcome == observedExit)

private def checkEvaluationWork : IO Unit := IO.FS.withTempDir fun directory => do
  let executable : System.FilePath := "@sqliteExecutable@"
  let database := directory / "evaluation.sqlite3"
  let journal ← SQLiteJournal.openJournal executable database
  let store ← completionStore
  let key : Key := ⟨17, 3⟩
  let original : Descriptor := ⟨⟨17, 1⟩, "locked source and ci selection".toUTF8⟩
  let replacement : Descriptor := { original with attempt := ⟨17, 2⟩ }
  store.reserve key
  expect "grant the original evaluation" (← store.grant key 1 ⟨7, none, original⟩) (.recorded (.granted 0))
  let starts ← IO.mkRef (0 : Nat)
  let published ← IO.Promise.new (α := Unit)
  let producerRelease ← IO.Promise.new (α := Unit)
  let loseSealReply := { journal with
    «seal» := fun attempt marker => do
      expect "seal commits before the reply is lost" (← journal.seal attempt marker) .sealed
      throw (IO.userError "seal reply lost") }
  let initialWork := EvaluationWork.work loseSealReply (launch starts (some (published, producerRelease))) id some
  let initial ← BaseIO.asTask (prio := .dedicated) (Recoverable.runOne store key initialWork accept)
  try
    awaitWorker "first evaluation report" published
    let .page page ← journal.reader.readPage original.attempt 0 1
      | throw (IO.userError "the committed report was unavailable while the producer waited")
    expect "early report bytes" (page.reports.map (·.report.data)) #[original.input.data]
    expect "the producer has not yet sealed" page.terminal.isNone true
    let retryWork := EvaluationWork.work journal (launch starts none) id some
    let .missingEvidence _ ← Recoverable.runOne store key retryWork accept
      | throw (IO.userError "retrying an open attempt must leave the generation pending")
    expect "retrying the open attempt starts no producer" (← starts.get) 1
  finally
    producerRelease.resolve ()
  let .workFailed _ cause ← IO.wait initial
    | throw (IO.userError "lost seal reply must leave the worker's result uncertain")
  expect "lost seal reply reaches the worker" cause.toString "seal reply lost"
  expect "lost seal reply leaves completion pending" (← store.read key) .pending

  let reopened ← SQLiteJournal.openJournal executable database
  let recover := EvaluationWork.work reopened (launch starts none) id some
  let .rejectedEvidence _ originalSeal ← Recoverable.runOne store key recover (fun _ _ _ => pure false)
    | throw (IO.userError "recovering a seal must still run the caller's evidence policy")
  expect "the original attempt's committed count" originalSeal.terminal.reportCount 2
  expect "the recovered exit is exact" originalSeal.terminal.outcome.data observedExit.data
  expect "evidence rejection leaves completion pending" (← store.read key) .pending

  let accepted ← IO.Promise.new (α := Unit)
  let policyRelease ← IO.Promise.new (α := Unit)
  let pausedPolicy : Key → Dispatch → Evidence → IO Bool := fun key dispatch evidence => do
    let valid ← accept key dispatch evidence
    accepted.resolve ()
    IO.wait policyRelease.result!
    return valid
  let retry ← BaseIO.asTask (prio := .dedicated) (Recoverable.runOne store key recover pausedPolicy)
  try
    awaitWorker "recovered evaluation evidence" accepted
    expect "replace the original authority with a fresh attempt"
      (← store.grant key 2 ⟨8, some 0, replacement⟩) (.recorded (.granted 1))
  finally
    policyRelease.resolve ()
  let .resolutionAttempted earlier evidence (.ok .stale) ← IO.wait retry
    | throw (IO.userError "valid evidence must not authorize a superseded assignment")
  expect "resolution retains the original claim" earlier.claimant 7
  expect "resolution retains the original attempt" evidence.descriptor.attempt original.attempt
  expect "open and sealed retries spawned no producer" (← starts.get) 1
  let .error .unknownAttempt ← EvaluationWork.observe reopened.reader replacement
    | throw (IO.userError "a seal for the original attempt must not satisfy its replacement")
  let .resolutionAttempted current evidence (.ok .committed) ← Recoverable.runOne store key recover accept
    | throw (IO.userError "the replacement should run and resolve under its own authority")
  expect "resolution uses the replacement claim" current.claimant 8
  expect "replacement evidence has a fresh attempt" evidence.descriptor.attempt replacement.attempt
  expect "only the original and replacement launched" (← starts.get) 2

  let failedKey : Key := ⟨18, 0⟩
  let failed : Descriptor := { original with attempt := ⟨18, 1⟩ }
  let successor : Descriptor := { failed with attempt := ⟨18, 2⟩ }
  let failure := IetsJournal.encodeTerminal (.commandFailed 9 "observed evaluator failure")
  for descriptor in [failed, successor] do
    expect "bind the attempt with a recorded failure"
      (← reopened.begin descriptor.attempt descriptor.input) .created
    expect "persist the failed exit" (← reopened.seal descriptor.attempt ⟨0, failure⟩) .sealed
  store.reserve failedKey
  expect "grant work with a recoverable failure seal"
    (← store.grant failedKey 1 ⟨7, none, failed⟩) (.recorded (.granted 0))
  let classify : Key → Dispatch → Evidence → IO (Option Outcome) := fun _ dispatch evidence =>
    pure (if evidence.descriptor = dispatch.descriptor then
      match IetsJournal.decodeTerminal evidence.terminal.outcome with
      | .ok (.commandFailed _ _) => some .failed
      | _ => none
    else none)
  let ⟨.rejectedEvidence .., ()⟩ ← Recoverable.runClassified store.execution failedKey recover
    (fun _ _ _ => pure none)
    | throw (IO.userError "the caller must be able to abstain on a failed exit")
  expect "abstention leaves the generation pending" (← store.read failedKey) .pending
  let ⟨.resolutionAttempted stale evidence (.ok .stale), .failed⟩ ←
    Recoverable.runClassified store.execution failedKey recover (fun key dispatch evidence => do
      let decision ← classify key dispatch evidence
      expect "policy proposes failure from the retained seal" decision (some .failed)
      expect "replace authority after observing the failure"
        (← store.grant key 2 ⟨8, some 0, successor⟩) (.recorded (.granted 1))
      return decision)
    | throw (IO.userError "the superseded assignment must not commit its failure proposal")
  expect "the stale proposal identifies its claimant and assignment" (stale.claimant, stale.assignment) (7, 0)
  expect "the stale proposal cites the original failed attempt" evidence.descriptor.attempt failed.attempt
  expect "stale failure leaves the generation pending" (← store.read failedKey) .pending
  let loseDecisionReply := { store.execution with
    resolve := fun key claimant assignment outcome => do
      expect "commit the classified failure before losing reply"
        (← store.resolve key claimant assignment outcome) .committed
      throw (IO.userError "failure decision reply lost") }
  let ⟨.resolutionAttempted _ _ (.error cause), .failed⟩ ←
      Recoverable.runClassified loseDecisionReply failedKey recover classify
    | throw (IO.userError "the classified failure should survive an uncertain receipt")
  expect "resolution reports the uncertain failed proposal" cause.toString "failure decision reply lost"
  expect "typed failure is recorded" (← store.read failedKey) (.terminal .failed)
  expect "recovering either failure seal starts no producer" (← starts.get) 2

#eval checkEvaluationWork

end EvaluationWorkFixture

namespace AdmissionLoopFixture

open Controller Completion

private abbrev Call := GrantProposal.Call UInt64 UInt64 String

private def checkAdmissionLoop : IO Unit := IO.FS.withTempDir fun directory => do
  let sqlite : System.FilePath := "@sqliteExecutable@"
  let callerDatabase := directory / "proposals.sqlite3"
  let initial ← SQLiteGrantProposalJournal.openJournal sqlite callerDatabase "admission fixture"
  let base ← ReservedSQLite.openStore sqlite (directory / "capacity.sqlite3") "one slot" 1
  let held : Call := ⟨⟨20, 0⟩, 100, ⟨7, none, "evaluation"⟩⟩
  let waiting : Call := ⟨⟨21, 0⟩, 101, ⟨8, none, "realization"⟩⟩
  let changed : Call := ⟨waiting.key, 102, ⟨9, none, "different selection"⟩⟩
  for call in #[held, waiting] do
    base.reserve call.key
    let .pending ← initial.prepare call
      | throw (IO.userError "could not prepare the original proposal")
  let .grant (.recorded (.granted 0)) ← base.grant held.key held.operation held.request
    | throw (IO.userError "the first proposal needs a committed grant whose reply is lost")
  let caller ← SQLiteGrantProposalJournal.openJournal sqlite callerDatabase "admission fixture"
  let submitted ← IO.mkRef (#[] : Array Call)
  let authority : ReservedStore := { base with
    grant := fun key operation request => do
      submitted.modify (·.push ⟨key, operation, request⟩)
      base.grant key operation request }
  let authorize : AdmissionLoop.Authorize UInt64 UInt64 String := fun _ action => some <$> action
  let broken := { caller with pending := throw (IO.userError "pending inventory unavailable") }
  let #[.pendingReadFailed (.userError "pending inventory unavailable")] ←
      AdmissionLoop.reconcile broken authority (pure #[changed]) authorize
    | throw (IO.userError "unavailable pending inventory must suppress fresh submissions")
  expect "pending inventory failure permits no submission" (← submitted.get).isEmpty true

  let cycles ← IO.mkRef (0 : Nat)
  let exit ← AdmissionLoop.run caller authority (pure #[changed]) authorize
    (do
      if (← cycles.get) == 1 then
        expect "capacity release permits another pass" (← base.release held.key 0) true
        return .reconcile
      return .stop)
    (fun observations => do
      cycles.modify (· + 1)
      if (← cycles.get) == 1 then
        let forCall (candidate : Call) := observations.filter fun
          | .recovered call _ | .submission call _ => decide (call = candidate)
          | _ => false
        expect "first pass records only the expected observations" observations.size 4
        let #[.recovered recovered (.lookedUp (.ok (some (.recorded (.granted 0)))) (some (.ok .settled)))] :=
          forCall held | throw (IO.userError "expected read-only recovery of the historical grant")
        let #[.recovered original (.lookedUp (.ok none) none), .submission proposal (.submitted reply none)] :=
          forCall waiting
          | throw (IO.userError "expected read-only recovery and an exact pending retry with no free capacity")
        let some (.deferred alternate .pendingCall) := observations.back?
          | throw (IO.userError "the fresh candidate must wait for the prepared call")
        let .ok .reservationRefused := reply.result
          | throw (IO.userError "capacity was exceeded by the pending proposal")
        expect "proposals retain their original identities and requests"
          (decide (recovered = held ∧ original = waiting ∧ proposal = waiting ∧ alternate = changed)) true)
  expect "the loop stops after one explicit wake" (exit == .stopped && (← cycles.get) == 2) true
  let .settled original (.granted 0) ← caller.lookup waiting.key waiting.operation
    | throw (IO.userError "the original waiting grant was not settled after the wake")
  expect "receipt recovery does not resubmit the held grant and the pending tuple is unchanged"
    (decide (original = waiting ∧ (← submitted.get) = #[waiting, waiting])) true

  expect "free the slot before exercising policy denial" (← base.release waiting.key 0) true
  let denied : Call := ⟨⟨22, 0⟩, 103, ⟨8, none, "deferred by current policy"⟩⟩
  base.reserve denied.key
  let .pending ← caller.prepare denied
    | throw (IO.userError "could not persist the proposal for the denied generation")
  let before ← submitted.get
  let #[.recovered checked (.lookedUp (.ok none) none), .deferred deferred .policy] ←
      AdmissionLoop.reconcile caller authority (pure #[]) (fun _ _ => pure none)
    | throw (IO.userError "an unrecorded prepared call must respect current authorization")
  expect "policy denial preserves the exact pending proposal"
    (decide (checked = denied ∧ deferred = denied ∧ (← caller.pending) = #[denied])) true
  expect "policy denial never invokes the grant action" (decide ((← submitted.get) = before)) true
  expect "policy denial leaves the grant unrecorded"
    (← base.lookupGrantReceipt denied.key denied.operation denied.request) none
  expect "policy denial leaves capacity free" (← base.held).isEmpty true

#eval checkAdmissionLoop

end AdmissionLoopFixture

end HydraVMTest
