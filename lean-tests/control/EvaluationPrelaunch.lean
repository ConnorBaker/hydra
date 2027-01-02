import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.JournalAuthority.Wire
import HydraCompletionSQLite.ResourceReserved
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraQueue.NamedEvaluationConsumer
import HydraEvaluationApi.Prelaunch
import HydraEvaluationSQLite.Journal
import HydraTestSupport.Assertions

/-! Delay an authorized Start across replacement and evaluator restart. -/

open Hydra.Transport.Grpc (CallError)

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
open Hydra.Completion Hydra.Controller Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork
open Hydra.TestSupport (check)

private abbrev Route := Endpoint CallError
private abbrev GrantStore := ResourceReservation.Store

private def claimant : UInt64 := 17
private def profile : Profiles.Profile := ⟨"gated", "gate", #[], none⟩

private structure Case where
  store : GrantStore
  endpoint : Route
  old : GrantCall
  next : GrantCall
  original : Prelaunch.Request

private def setup (sqlite dir : System.FilePath) (endpoint : Route) (executable name : String)
    (id : UInt64) (aliasAttempt : Bool) : IO Case := do
  let store ← ResourceReservedSQLite.openStore sqlite (dir / s!"{name}.sqlite") "prelaunch" #[⟨"cpu", 3⟩]
  let binding := profile.binding executable
  let make (attempt operation : UInt64) (token : UInt8) (units : Nat) (expected : Option Nat) := do
    let request : Prelaunch.Request := ⟨⟨id, attempt⟩, profile.key, binding, ⟨Array.replicate 32 token⟩⟩
    let work ← IO.ofExcept (Descriptor.create request.attempt endpoint.authority profile.key binding request.operation
      (requiresAuthority := true))
    let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", units⟩]⟩)
    return ((⟨⟨id, 0⟩, operation, ⟨claimant, expected, charged⟩⟩ : GrantCall), request)
  let (old, original) ← make 1 41 11 2 none
  let (next, _) ← make (if aliasAttempt then 1 else 2) 42 12 1 (some 0)
  return ⟨store, endpoint, old, next, original⟩

private def Case.assertHeld (c : Case) (old : Bool) : IO Unit := do
  let key := c.old.key
  let held ← c.store.authority.held
  let #[load] ← c.store.capacity | throw (IO.userError "missing CPU load")
  check (held.contains (key, 1) && held.contains (key, 0) == old &&
    held.size == (if old then 2 else 1) && load.held == (if old then 3 else 1))
    "a grant lost its charge or released another grant's resources"
  let some live ← c.store.authority.dispatch key | throw (IO.userError "the successor is no longer pending")
  check (live.assignment == 1 && live.operation == c.next.operation && live.claimant == claimant &&
    live.descriptor == c.next.request.descriptor) "old settlement changed the current assignment"

private def grant (store : GrantStore) (call : GrantCall) (assignment : Nat) : IO Unit := do
  store.authority.reserve call.key
  let .grant (.recorded (.granted actual)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "could not commit grant")
  check (actual == assignment) "unexpected grant assignment"

private def Case.replace (c : Case) : IO Unit := do
  grant c.store c.next 1
  c.assertHeld true

private def Case.terminal (c : Case) : IO Unit := do
  let .page page ← c.endpoint.reader.readPage c.original.attempt 0 1
    | throw (IO.userError "no page for a durably rejected attempt")
  let some marker := page.terminal | throw (IO.userError "a fenced attempt was reopened")
  check (page.attempt == c.original.attempt && page.source == c.original.source && page.start == 0 &&
    page.reports.isEmpty && marker.reportCount == 0 && marker.outcome == IetsJournal.encodeTerminal Prelaunch.outcome)
    "the prelaunch receipt changed its counted outcome or attribution"

-- Inject faults at the trusted adapter boundary without changing the journal
-- identity or constructing a successful receipt in test code.
private def inject (endpoint : Route)
    (fault : ∀ {id : JournalAuthority.Id}, Protected CallError id → Protected CallError id) :
    Route :=
  match endpoint with
  | .bound route => .bound (fault route)
  | .legacy _ => endpoint

-- A faulty same-authority observation must not discharge work simply
-- because the echoed authority matched.
private def faultyReader {id : JournalAuthority.Id} (authority : String)
    (reader : Journal.Reader ByteArray ByteArray ByteArray) : JournalAuthority.Reader id :=
  JournalAuthority.Wire.ofChecked id fun attempt start limit => do
    IO.ofExcept (JournalAuthority.Wire.checked id authority (← reader.readPage attempt start limit))

private def noFence (endpoint : Route) : Route :=
  inject endpoint fun route =>
    { route with prelaunch := fun _ => throw (IO.userError "unjustified evaluator mutation") }

private def noProof (_ : Seal) : IO Bool := pure false

private def delay (c : Case) (dir : System.FilePath)
    (other legacy unqualified : Route) : IO Unit := do
  grant c.store c.old 0
  let noDispatch := { c.store with authority.dispatch := fun _ => pure none }
  let .ok .open ← NamedCapacity.settleSuperseded executionDecoder noDispatch (noFence c.endpoint) c.old 0 noProof
    | throw (IO.userError "an absent dispatch established supersession")
  let delayed := inject c.endpoint fun live => { live with start := fun request binding operation => do
    -- These are the exact bytes authorized for the first listener. All three
    -- services provision the same profile and could otherwise launch them.
    let rejectOther := do
      let .error (.status status) ← other.start request binding operation
        | throw (IO.userError "another journal accepted the authorized Start")
      check (status.code == .failedPrecondition) "wrong journal did not reject the authority"
    rejectOther
    let some fence := other.prelaunch | throw (IO.userError "wrong target cannot receive prelaunch")
    let .error (.status status) ← fence c.original
      | throw (IO.userError "another journal accepted the authorized prelaunch")
    check (status.code == .failedPrecondition) "wrong journal did not reject prelaunch"
    for route in [legacy, unqualified] do
      let .error (.status status) ← route.start request binding operation
        | throw (IO.userError "Start crossed the authority boundary via legacy fallback")
      check (status.code == .unimplemented) "qualified and legacy Start must use distinct methods"
    IO.FS.writeFile (dir / "authorized") "start"
    for _ in [:1200] do
      if ← (dir / "deliver").pathExists then
        c.assertHeld false
        rejectOther
        return ← live.start request binding operation
      IO.sleep 50
    throw (IO.userError "delayed Start never released") }
  let .ok .existing ← NamedCapacity.begin c.store delayed c.old
    | throw (IO.userError "the delayed Start failed to recover the prior binding")
  c.terminal
  c.assertHeld false

private def cut (c : Case) : IO Unit := do
  c.replace
  let guarded := noFence c.endpoint
  let .error .unconfirmedGrant ← NamedCapacity.settleSuperseded executionDecoder c.store guarded c.old 1 noProof
    | throw (IO.userError "accepted the successor's assignment for the old grant")
  let altered ← IO.ofExcept (ResourceReservation.Binding.decode c.old.request.descriptor)
  let wrong ← IO.ofExcept (ResourceReservation.Binding.encode { altered with demand := #[⟨"cpu", 1⟩] })
  let forged := { c.old with request.descriptor := wrong }
  let .error .unconfirmedGrant ← NamedCapacity.settleSuperseded executionDecoder c.store guarded forged 0 noProof
    | throw (IO.userError "a different resource envelope authorized prelaunch")
  let expired := inject guarded fun live =>
    { live with reader := faultyReader guarded.authority ⟨fun _ _ _ => pure (.expired 3)⟩ }
  let .error (.journal _) ← NamedCapacity.settleSuperseded executionDecoder c.store expired c.old 0 noProof
    | throw (IO.userError "mistook journal expiry for an unused attempt")
  c.assertHeld true
  let some fence := c.endpoint.prelaunch | throw (IO.userError "missing gRPC prelaunch operation")
  let lost := inject c.endpoint fun live => { live with prelaunch := fun request => do
    check (request == c.original) "the cancellation changed the attributed Start"
    let .ok .created ← fence request | throw (IO.userError "prelaunch did not win the race")
    return .error (.transport (IO.userError "lost committed prelaunch reply")) }
  let .error (.prelaunch (.transport _)) ← NamedCapacity.settleSuperseded executionDecoder c.store lost c.old 0 noProof
    | throw (IO.userError "a lost prelaunch reply supplied a decision")
  c.assertHeld true
  c.terminal

private def replay (c : Case) (executable : String) (sqlite dir : System.FilePath) : IO Unit := do
  c.assertHeld true
  c.terminal
  let some fence := c.endpoint.prelaunch | throw (IO.userError "prelaunch endpoint unavailable")
  let altered := { c.original with operation := ⟨Array.replicate 32 99⟩ }
  let .ok .conflict ← fence altered
    | throw (IO.userError "same attempt with different operation replayed a prelaunch receipt")
  let id ← IO.ofExcept (JournalAuthority.parse c.endpoint.authority)
  let read := SQLiteJournal.readPrelaunch? sqlite (dir / "journal.sqlite") id
  let some receipt ← read c.original | throw (IO.userError "missing local prelaunch receipt")
  check (receipt.value == .replayed) "local observation must only replay a retained receipt"
  let .error _ ← (read altered).toBaseIO
    | throw (IO.userError "local observation ignored a conflicting prelaunch token")
  let wrong := { profile with source := "other" }
  let .error (.status _) ← fence { c.original with profileBinding := wrong.binding executable }
    | throw (IO.userError "the evaluator accepted an unprovisioned profile binding")
  let replayed ← IO.mkRef false
  let changed := inject c.endpoint fun live => { live with
    prelaunch := fun request => do
      let .ok receipt ← live.prelaunch request | throw (IO.userError "missing durable prelaunch provenance")
      check (receipt.value == .replayed) "lost receipt never recovered"
      replayed.set true
      return .ok receipt
    reader := faultyReader c.endpoint.authority ⟨fun attempt offset limit => do
      let .page page ← c.endpoint.reader.readPage attempt offset limit
        | throw (IO.userError "missing prior page")
      if ← replayed.get then return .page { page with source := "changed".toUTF8 }
      return .page page⟩ }
  let .error (.journal _) ← NamedCapacity.settleSuperseded executionDecoder c.store changed c.old 0 noProof
    | throw (IO.userError "a prelaunch receipt bypassed exact reread")
  check (← replayed.get) "never replayed the lost prelaunch receipt"
  c.assertHeld true
  c.terminal

private def startFirst (c : Case) : IO Unit := do
  grant c.store c.old 0
  let .ok .admitted ← NamedCapacity.begin c.store c.endpoint c.old
    | throw (IO.userError "the control producer was not admitted")
  -- When still current, even a successful duplicate Start would be a bug.
  let calls ← IO.mkRef 0
  let watch := { c.store with
    authority.lookupGrantReceipt := fun key op request => do
      calls.modify (· + 1)
      c.store.authority.lookupGrantReceipt key op request
    authority.dispatch := fun _ => throw (IO.userError "rechecked dispatch on an open binding") }
  let route := inject (noFence c.endpoint) fun live => { live with
    start := fun _ _ _ => throw (IO.userError "replayed Start on an open binding") }
  NamedEvaluationConsumer.advance executionDecoder watch route c.old 0 noProof true
  check ((← calls.get) == 1) "expected only the original grant check"
  c.replace
  let some fence := c.endpoint.prelaunch | throw (IO.userError "prelaunch endpoint unavailable")
  let .ok .occupied ← fence c.original | throw (IO.userError "prelaunch erased an actual Start")
  let .ok .boundOpen ← NamedCapacity.settleSuperseded executionDecoder c.store c.endpoint c.old 0 noProof
    | throw (IO.userError "an open producer with zero reports allowed settlement")
  let .page page ← c.endpoint.reader.readPage c.original.attempt 0 1
    | throw (IO.userError "the producer binding disappeared")
  check (page.source == c.original.source && page.terminal.isNone && page.reports.isEmpty)
    "a superseded live producer changed its zero-report prefix"
  c.assertHeld true

private def finish (c : Case) : IO Unit := do
  let .ok (.awaitingQuiescence _) ← NamedCapacity.settleSuperseded executionDecoder c.store c.endpoint c.old 0 noProof
    | throw (IO.userError "the producer terminal alone discharged its hold")
  c.assertHeld true
  -- This fixture producer runs a single foreground shell and has no descendants.
  let joined := fun (evidence : Seal) => pure (evidence.descriptor.source == c.original.source &&
    evidence.assignment == 0 && evidence.terminal.reportCount == 1 && evidence.terminal.outcome == .completed)
  let .ok (.settled _ .stale true) ← NamedCapacity.settleSuperseded executionDecoder c.store c.endpoint c.old 0 joined
    | throw (IO.userError "verified old producer could not release its own hold")
  c.assertHeld false

private def ordinary (c : Case) (sqlite dir : System.FilePath) : IO Unit := do
  grant c.store c.old 0
  let id ← IO.ofExcept (JournalAuthority.parse c.endpoint.authority)
  let journal := (← SQLiteJournal.openProtected sqlite (dir / "journal.sqlite") id).store
  let .created ← journal.begin c.original.attempt c.original.source
    | throw (IO.userError "ordinary begin did not win")
  c.replace
  discard <| journal.seal c.original.attempt ⟨0, IetsJournal.encodeTerminal Prelaunch.outcome⟩
  c.terminal
  let some fence := c.endpoint.prelaunch | throw (IO.userError "prelaunch endpoint unavailable")
  let .ok .occupied ← fence c.original | throw (IO.userError "an ordinary marker forged prelaunch provenance")
  let .ok .open ← NamedCapacity.settleSuperseded executionDecoder c.store c.endpoint c.old 0 noProof
    | throw (IO.userError "an occupied attempt supplied a fence receipt")
  c.assertHeld true

-- This producer uses a single terminal byte and no manager. The decoder
-- has no journal handle and cannot replace the selected page's metadata.
private def alternative : TerminalAdapter Bool Bool Unit where
  decoder := fun _ => .ok ⟨Unit, {
    report := fun _ _ => .error "unexpected report"
    terminal := fun _ _ count bytes =>
      if count == 0 && bytes == "Y".toUTF8 then .ok true else .error "invalid marker" }⟩
  split := fun success => (success, none)
  proposal := fun success => if success then .succeeded else .failed

-- A second wire format carries one report and the common execution outcome.
-- An extra byte invalidates the row even when the marker is valid.
private def singleRow : ExecutionDecoder := fun _ _ _ => .ok ⟨Unit, {
  report := fun ordinal bytes =>
    if ordinal == 0 && bytes == "R".toUTF8 then .ok () else .error "invalid single report"
  terminal := fun _ _ count bytes =>
    if count == 1 && bytes == "Y".toUTF8 then .ok ⟨.completed, none⟩ else .error "invalid single marker" }⟩

private def checkDecoder (c : Case) : IO Unit := do
  let observe (decode : ExecutionDecoder) (row : String) := do
    let route := inject (noFence c.endpoint) fun live =>
      { live with reader := faultyReader c.endpoint.authority ⟨fun _ _ _ =>
          pure (.page ⟨c.original.attempt, c.original.source, 0, #[⟨0, row.toUTF8⟩], some ⟨1, "Y".toUTF8⟩⟩)⟩ }
    NamedCapacity.settleSuperseded decode c.store route c.old 0 noProof
  let .error cause ← (observe singleRow "R!").toBaseIO
    | throw (IO.userError "an invalid report reached settlement")
  check (cause.toString == "invalid single report") "an invalid report triggered an unrelated failure"
  let .error foreign ← (observe executionDecoder "R").toBaseIO
    | throw (IO.userError "an Iets reader accepted a foreign report")
  check (foreign.toString.startsWith "cannot read Iets report at ordinal 0:")
    "the Iets reader skipped the foreign row and failed later"
  let .ok (.awaitingQuiescence evidence) ← observe singleRow "R"
    | throw (IO.userError "a decoded row bypassed quiescence or remained unreadable")
  check (evidence.terminal.reportCount == 1 && evidence.terminal.outcome == .completed &&
    evidence.joined.isNone && decide (evidence.call = c.old)) "the reader changed the evidence"
  c.assertHeld true

private def alternate (c : Case) (other : Route) : IO Unit := do
  grant c.store c.old 0
  c.replace
  checkDecoder c
  let page (attempt : Journal.Attempt) (source bytes : ByteArray) := inject c.endpoint fun live =>
    { live with reader := faultyReader c.endpoint.authority ⟨fun _ _ _ =>
        pure (.page ⟨attempt, source, 0, #[], some ⟨0, bytes⟩⟩)⟩ }
  let exact := page c.original.attempt c.original.source "Y".toUTF8
  let settle := fun route => NamedCapacity.settleWith alternative c.store route c.old (fun _ => pure true)
  let .error .wrongEndpoint ← settle other
    | throw (IO.userError "a different protected authority could settle")
  let foreignAttempt := { c.original.attempt with number := 2 }
  let .error (.journal .wrongAttempt) ← settle (page foreignAttempt c.original.source "Y".toUTF8)
    | throw (IO.userError "accepted a foreign attempt")
  let .error (.journal .wrongSource) ← settle (page c.original.attempt "other".toUTF8 "Y".toUTF8)
    | throw (IO.userError "accepted a foreign source")
  let .error _ ← (settle (page c.original.attempt c.original.source "bad".toUTF8)).toBaseIO
    | throw (IO.userError "malformed marker reached settlement")
  let .error _ ← (NamedCapacity.settle executionDecoder c.store exact c.old noProof).toBaseIO
    | throw (IO.userError "the ordinary Iets decoder accepted foreign marker bytes")
  let .ok (.awaitingQuiescence evidence) ←
      NamedCapacity.settleWith alternative c.store exact c.old (fun _ => pure false)
    | throw (IO.userError "the alternative marker alone discharged the hold")
  check (evidence.terminal.outcome && evidence.terminal.reportCount == 0 && evidence.assignment == 0 &&
    decide (evidence.call = c.old) && evidence.descriptor.source == c.original.source)
    "the alternate settlement changed the original evidence"
  c.assertHeld true
  let .ok (.settled _ .stale true) ← settle exact
    | throw (IO.userError "the original quiescent attempt did not settle its own hold")
  let .ok (.settled _ .stale false) ← settle exact
    | throw (IO.userError "replay changed the historical decision or released twice")
  c.assertHeld false
  let next ← IO.ofExcept (NamedCapacity.interpret c.next.request.descriptor)
  let current := page next.attempt next.source "Y".toUTF8
  let finish := NamedCapacity.settleWith alternative c.store current c.next (fun _ => pure true)
  let .ok (.settled _ .committed true) ← finish
    | throw (IO.userError "the current grant did not commit")
  let .terminal .succeeded ← c.store.authority.read c.next.key
    | throw (IO.userError "the alternate producer's successful decision was lost")
  let .ok (.settled _ .alreadyCommitted false) ← finish
    | throw (IO.userError "replay changed the current decision or released twice")

def main (args : List String) : IO Unit := do
  let [phase, sqlite, dir, executable, authority, port, other, otherPort, legacyPort] := args
    | throw (IO.userError "expected PHASE SQLITE DIR PROGRAM AUTHORITY PORT OTHER OTHER_PORT LEGACY_PORT")
  let address (value : String) : IO Grpc.Endpoint := do
    let some n := value.toNat? | throw (IO.userError "invalid port")
    return ⟨"127.0.0.1", n.toUInt16, 5000⟩
  let primary ← address port
  let secondary ← address otherPort
  let legacy ← address legacyPort
  let id ← IO.ofExcept (JournalAuthority.parse authority)
  let otherId ← IO.ofExcept (JournalAuthority.parse other)
  let qualified := fun label target => Endpoint.grpcProtected label claimant target
  let endpoint := qualified id primary
  let setup := setup sqlite dir endpoint executable
  match phase with
  | "delay" =>
    delay (← setup "delayed" 61 false) dir (qualified id secondary)
      (qualified id legacy) (Endpoint.grpc "legacy" claimant primary)
  | "other" | "legacy" =>
    let route := if phase == "other" then qualified otherId secondary else Endpoint.grpc "legacy" claimant legacy
    let .ok .admitted ← route.start ⟨⟨62, 1⟩, profile.key⟩ (profile.binding executable) ⟨Array.replicate 32 11⟩
      | throw (IO.userError "matching control Start could not launch")
  | "cut" => cut (← setup "delayed" 61 false)
  | "replay" => replay (← setup "delayed" 61 false) executable sqlite dir
  | "start" => startFirst (← setup "started" 62 false)
  | "finish" => finish (← setup "started" 62 false)
  | "unused" =>
    let c ← setup "unused" 65 false
    grant c.store c.old 0
    c.replace
  | "verify-unused" =>
    let c ← setup "unused" 65 false
    c.assertHeld false
    c.terminal
    let some fence := c.endpoint.prelaunch | throw (IO.userError "prelaunch endpoint unavailable")
    let .ok .replayed ← fence c.original | throw (IO.userError "scheduler failed to create a durable fence")
  | "ordinary" =>
    alternate (← setup "alternate" 66 false) (qualified otherId secondary)
    ordinary (← setup "ordinary" 63 false) sqlite dir
  | "alias" =>
    let c ← setup "alias" 64 true
    grant c.store c.old 0
    c.replace
    let .error .sharedAttempt ← NamedCapacity.settleSuperseded executionDecoder c.store (noFence c.endpoint) c.old 0 noProof
      | throw (IO.userError "the successor still targets the attempt being fenced")
    c.assertHeld true
  | _ => throw (IO.userError "unknown test phase")
