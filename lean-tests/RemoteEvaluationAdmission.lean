import Hydra.Completion.ReservedSQLite
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Controller.PreparedGrant
import Hydra.Controller.RemoteEvaluationWork.Grpc
import Hydra.Controller.RemoteEvaluationWork.NamedCapacity
import Hydra.Controller.SQLiteGrantProposalJournal

open Hydra.Completion Hydra.Controller Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork

private abbrev AdmissionStore := ReservedStore UInt64 UInt64 String

private structure Admission where
  store : AdmissionStore
  begin : Endpoint Grpc.Start.Error → GrantCall → IO (Except (Error Grpc.Start.Error) Profiles.Admission)
  settle : Endpoint Grpc.Start.Error → GrantCall → (Seal → IO Bool) →
    IO (Except (Error Grpc.Start.Error) Settlement)

private def ensure (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def claimant : UInt64 := 23
private def authority := "fixture-evaluator-journal"
private def attempt : Journal.Attempt := ⟨42, 7⟩
private def token : ByteArray := ⟨Array.replicate 32 128⟩
private def profile : Profiles.Profile := ⟨"pinned", "ci-fixture", #[], none⟩
private def mainKey : Key := ⟨42, 1⟩
private def otherKey : Key := ⟨43, 1⟩

private def noExecutable (_ : Profiles.Request) (_ _ : ByteArray) :
    IO (Except Grpc.Start.Error Profiles.Admission) :=
  throw (IO.userError "a refused or stale dispatch reached the evaluator")

private def recoverEarly (endpoint : Endpoint Grpc.Start.Error) (descriptor : Descriptor) : IO Unit := do
  let cursor : Remote.Cursor ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome :=
    .initial descriptor.attempt descriptor.source
  for _ in [:100] do
    let .ok progress ← Remote.poll (IetsJournal.reader endpoint.reader) cursor 1
      | throw (IO.userError "trusted reader did not observe the original open attempt")
    if let #[entry] := progress.reports then
      ensure (entry.ordinal == 0 && entry.report.1.name == ["ready"] && progress.cursor.terminal.isNone)
        "the original open attempt did not supply the early positive report"
      return
    IO.sleep 25
  throw (IO.userError "timed out waiting for the first accepted report")

private def checkAttestation (call : GrantCall) (descriptor : Descriptor) (evidence : Seal) : IO Bool := do
  ensure (decide (evidence.call = call ∧ evidence.descriptor = descriptor) &&
    evidence.assignment == 0 && evidence.terminal.reportCount == 1 && evidence.terminal.outcome == .completed)
    "the boundary did not receive the original grant and its exact terminal marker"
  return true

private def start (admission : Admission) (endpoint : Endpoint Grpc.Start.Error)
    (journal : GrantProposalJournal.Journal UInt64 UInt64 String) (call : GrantCall) : IO Unit := do
  let store := admission.store
  let .error .unconfirmedGrant ← admission.begin { endpoint with start := noExecutable } call
    | throw (IO.userError "ungranted work reached Start")
  store.reserve call.key
  let cut := { store with grant := fun key operation request => do
    let .grant (.recorded (.granted 0)) ← store.grant key operation request
      | throw (IO.userError "fixture did not commit the first grant")
    throw (IO.userError "lost original reservation reply") }
  let .submitted run none ← PreparedGrant.run journal cut call
    | throw (IO.userError "grant delivery cut did not leave a pending exact call")
  let .error _ := run.result | throw (IO.userError "fixture exposed the lost grant reply")
  ensure ((← store.held) == #[(call.key, 0)]) "a committed grant with lost reply did not charge capacity"
  let cut : Endpoint Grpc.Start.Error := { endpoint with start := fun request binding operation => do
    let .ok .admitted ← endpoint.start request binding operation
      | throw (IO.userError "the original authorized native Start was not admitted")
    return .error (.transport (IO.userError "lost original Start reply")) }
  let .error (.start (.transport _)) ← admission.begin cut call
    | throw (IO.userError "attempting Start exposed the withheld reply")
  ensure ((← store.held) == #[(call.key, 0)]) "an uncertain Start released capacity"

private def reopen (admission : Admission) (endpoint : Endpoint Grpc.Start.Error)
    (journal : GrantProposalJournal.Journal UInt64 UInt64 String) (call rival : GrantCall)
    (descriptor : Descriptor) : IO Unit := do
  let store := admission.store
  let .lookedUp (.ok (some (.recorded (.granted 0)))) (some (.ok .settled)) ←
      PreparedGrant.recoverReceipt journal store call
    | throw (IO.userError "the replacement did not recover the exact first grant and settle its own journal")
  let .error .wrongEndpoint ← admission.begin { endpoint with claimant := claimant + 1, start := noExecutable } call
    | throw (IO.userError "an unrelated principal used the held grant")
  let .error .unconfirmedGrant ← admission.begin { endpoint with start := noExecutable }
    { call with request := { call.request with expected := some 0 } }
    | throw (IO.userError "launch accepted a different original grant call")
  let .ok .existing ← admission.begin endpoint call
    | throw (IO.userError "replacement Start did not replay the original binding")
  recoverEarly endpoint descriptor
  let .ok .open ← admission.settle endpoint call (fun _ => throw (IO.userError "open journal cannot attest"))
    | throw (IO.userError "an open evaluation attempted settlement")
  store.reserve rival.key
  let .reservationRefused ← store.grant rival.key rival.operation rival.request
    | throw (IO.userError "a separate gateway could overbook the shared evaluator")

private def close (admission : Admission) (endpoint : Endpoint Grpc.Start.Error)
    (call rival : GrantCall) (descriptor : Descriptor) : IO Unit := do
  let store := admission.store
  for _ in [:100] do
    match ← admission.settle endpoint call (fun _ => pure false) with
    | .ok .open => IO.sleep 25
    | .ok (.awaitingQuiescence observed) =>
      discard (checkAttestation call descriptor observed)
      ensure ((← store.held) == #[(call.key, 0)]) "a journal seal alone released capacity"
      let .pending ← store.read call.key
        | throw (IO.userError "a journal seal alone resolved completion")
      let wrongSource := { endpoint with reader := ⟨fun attempt offset limit => do
        let .page page ← endpoint.reader.readPage attempt offset limit
          | throw (IO.userError "fixture could not read the sealed page")
        return .page { page with source := "unrelated operation".toUTF8 }⟩ }
      let .error (.journal .wrongSource) ← admission.settle wrongSource call
          (fun _ => throw (IO.userError "a misattributed seal reached attestation"))
        | throw (IO.userError "settlement accepted a journal with the wrong operation token")
      let .ok (.settled _ .committed true) ← admission.settle endpoint call (checkAttestation call descriptor)
        | throw (IO.userError "a verified terminal did not settle the original grant")
      let .ok (.settled _ .alreadyCommitted false) ← admission.settle endpoint call
        (checkAttestation call descriptor)
        | throw (IO.userError "replaying exact settlement changed the original allocation")
      let .error .notDispatched ← admission.begin { endpoint with start := noExecutable } call
        | throw (IO.userError "settled work was started again")
      let .grant (.recorded (.granted 0)) ← store.grant rival.key rival.operation rival.request
        | throw (IO.userError "the competing gateway could not use the released slot")
      return
    | _ => throw (IO.userError "did not recover the expected terminal observation")
  throw (IO.userError "the evaluator never recorded its terminal marker")

private def superseded (sqlite : System.FilePath) (database : System.FilePath)
    (endpoint : Endpoint Grpc.Start.Error) (call : GrantCall) (descriptor : Descriptor) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite database "replacement evaluator pool" 2
  store.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.grant call.key call.operation call.request
    | throw (IO.userError "failed to record original grant for replacement case")
  let replacement ← IO.ofExcept (Descriptor.create ⟨42, 8⟩ authority profile.key
    descriptor.profileBinding.toUTF8 ⟨Array.replicate 32 16⟩)
  let successor : GrantCall := ⟨call.key, call.operation + 1, ⟨claimant, some 0, replacement.encode⟩⟩
  let .grant (.recorded (.granted 1)) ← store.grant successor.key successor.operation successor.request
    | throw (IO.userError "failed to replace the original assignment")
  let .error .notDispatched ← begin store { endpoint with start := noExecutable } call
    | throw (IO.userError "a superseded grant was sent to Start")
  let siblingSource := { endpoint with reader := ⟨fun attempt offset limit => do
    let .page page ← endpoint.reader.readPage attempt offset limit
      | throw (IO.userError "fixture could not read the original terminal page")
    return .page { page with source := replacement.source }⟩ }
  let .error (.journal .wrongSource) ← settle store siblingSource call
      (fun _ => throw (IO.userError "a sibling's binding reached original attestation"))
    | throw (IO.userError "the original hold accepted a terminal attributed to its successor")
  let held ← store.held
  ensure (held.size == 2 && held.contains (call.key, 0) && held.contains (successor.key, 1))
    "a misattributed terminal released a hold"
  let .ok (.settled _ .stale true) ← settle store endpoint call (checkAttestation call descriptor)
    | throw (IO.userError "the old attempt could not safely release its own hold")
  ensure ((← store.held) == #[(successor.key, 1)]) "old settlement changed the successor allocation"

private def expectLoad (store : ResourceReservation.Store) (cpuA cpuB shared : Nat) : IO Unit := do
  let current ← store.capacity
  let read name := (current.find? (·.name == name)).map (·.held)
  ensure (read "cpu-a" == some cpuA && read "cpu-b" == some cpuB && read "shared" == some shared)
    "the evaluator grant observed different named capacity charges"

private def named (phase : String) (sqlite directory executable : System.FilePath)
    (endpoint : Endpoint Grpc.Start.Error) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite (directory / "named-capacity.sqlite")
    "named evaluation fixture" #[⟨"cpu-a", 2⟩, ⟨"cpu-b", 3⟩, ⟨"shared", 1⟩]
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite (directory / "named-proposals.sqlite")
    "named evaluator coordinator"
  let admission : Admission := ⟨store.authority, NamedCapacity.begin store, NamedCapacity.settle store⟩
  let profile : Profiles.Profile := ⟨"named", "named-fixture", #[], none⟩
  let attempt : Journal.Attempt := ⟨45, 7⟩
  let descriptor ← IO.ofExcept (Descriptor.create attempt authority profile.key
    (profile.binding executable.toString) token)
  let competing ← IO.ofExcept (Descriptor.create ⟨46, 1⟩ authority profile.key
    (profile.binding executable.toString) ⟨Array.replicate 32 4⟩)
  let encode := fun work (cpu : ResourceReservation.Charge) shared =>
    IO.ofExcept (ResourceReservation.Binding.encode ⟨Descriptor.encode work, #[cpu, ⟨"shared", shared⟩]⟩)
  let charged ← encode descriptor ⟨"cpu-a", 2⟩ 1
  let forged ← encode descriptor ⟨"cpu-a", 1⟩ 1
  let competing ← encode competing ⟨"cpu-b", 3⟩ 1
  let call : GrantCall := ⟨⟨45, 7⟩, 21, ⟨claimant, none, charged⟩⟩
  let rival : GrantCall := ⟨⟨46, 1⟩, 22, ⟨claimant, none, competing⟩⟩
  let forged : GrantCall := { call with request.descriptor := forged }
  let noStart := { endpoint with start := noExecutable }
  let neverAttest := fun (_ : Seal) => throw (IO.userError "the changed demand reached attestation")
  ensure (decide (NamedCapacity.interpret call.request.descriptor = .ok descriptor ∧
    NamedCapacity.interpret forged.request.descriptor = .ok descriptor) &&
    call.request.descriptor != forged.request.descriptor) "the changed vector did not preserve the decoded work"
  match phase with
  | "named-start" => do
    expectLoad store 0 0 0
    let guarded := { endpoint with start := fun request binding operation => do
      expectLoad store 2 0 1
      endpoint.start request binding operation }
    start admission guarded journal call
    expectLoad store 2 0 1
  | "named-reopen" => do
    let .error .unconfirmedGrant ← admission.begin noStart forged
      | throw (IO.userError "the same decoded work authorized a changed demand at Start")
    let changedAuthority := { store.authority with dispatch := fun key => do
      return (← store.authority.dispatch key).map fun live => { live with descriptor := forged.request.descriptor } }
    let .error .notDispatched ← NamedCapacity.begin { store with authority := changedAuthority } noStart call
      | throw (IO.userError "the exact receipt did not require the exact current charged dispatch")
    reopen admission endpoint journal call rival descriptor
    expectLoad store 2 0 1
  | "named-settle" => do
    let .error .unconfirmedGrant ← admission.settle endpoint forged neverAttest
      | throw (IO.userError "the same decoded work authorized settlement with changed demand")
    expectLoad store 2 0 1
    close admission endpoint call rival descriptor
    expectLoad store 0 3 1
  | _ => throw (IO.userError "expected named-start, named-reopen, or named-settle")

def main (args : List String) : IO Unit := do
  let [mode, sqlite, location, portText, executable] := args
    | throw (IO.userError "expected PHASE SQLITE DIRECTORY PORT FIXTURE-EVALUATOR")
  let some port := portText.toNat? | throw (IO.userError "invalid evaluator port")
  let sqlite := System.FilePath.mk sqlite
  let directory := System.FilePath.mk location
  let endpoint := Endpoint.grpc authority claimant ⟨"127.0.0.1", port.toUInt16, 5000⟩
  if mode.startsWith "named-" then
    return ← named mode sqlite directory executable endpoint
  let store ← ReservedSQLite.openStore sqlite (directory / "capacity.sqlite") "fixture evaluator pool" 1
  let admission : Admission := ⟨store, begin store, settle store⟩
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite (directory / "proposals.sqlite") "test coordinator"
  let descriptor ← IO.ofExcept (Descriptor.create attempt authority profile.key (profile.binding executable) token)
  let competing ← IO.ofExcept (Descriptor.create ⟨43, 1⟩ authority profile.key (profile.binding executable)
    ⟨Array.replicate 32 2⟩)
  let call : GrantCall := ⟨mainKey, 10, ⟨claimant, none, descriptor.encode⟩⟩
  let rival : GrantCall := ⟨otherKey, 11, ⟨claimant, none, competing.encode⟩⟩
  ensure (decide (Descriptor.decode call.request.descriptor = .ok descriptor)) "changed immutable descriptor bytes"
  match mode with
  | "start" => start admission endpoint journal call
  | "reopen" => reopen admission endpoint journal call rival descriptor
  | "settle" => close admission endpoint call rival descriptor
  | "replace" => superseded sqlite (directory / "replacement.sqlite") endpoint call descriptor
  | _ => throw (IO.userError "expected start, reopen, settle, or replace")
