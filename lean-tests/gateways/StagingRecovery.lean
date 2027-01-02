import HydraQueue.NamedEvaluationConsumer
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluationNixCache.Profiles
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraTestSupport.Assertions

/-! Driven by StagingRecovery.py. The protected reader and both mutations
use the same SQLite identity. Only the provider commands are scripted. -/

open Hydra.Completion Hydra.Controller.NamedEvaluationConsumer
open Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
open Hydra.TestSupport (check rejectWith)

private def profile : Profiles.Profile :=
  let artifact : InputStaging.Artifact := ⟨"sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=", 128⟩
  { key := "jobs", source := "/nix/store/00000000000000000000000000000000-jobs.nix"
    bindingDescriptor := some (Lean.Json.mkObj [("inputArtifact", Lean.toJson artifact)]) }

private def grant (authority tool : String) (number : UInt64) (expected : Option Nat) :
    IO (GrantCall × Descriptor) := do
  let token : ByteArray := ⟨Array.replicate 32 number.toUInt8⟩
  let work ← IO.ofExcept (Descriptor.create ⟨91, number⟩ authority profile.key (profile.binding tool) token true)
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"slot", 1⟩]⟩)
  return (⟨⟨91, 0⟩, 40 + number, ⟨17, expected, charged⟩⟩, work)

-- A new listener for each Start. Wait for each replay, but not for the
-- original capture: a successful Begin says nothing about its lifetime.
private def listener (sqlite db tool : System.FilePath) (id : JournalAuthority.Id)
    (blocked : Option (IO.Promise (Option Profiles.CaptureResult)) := none) (failed := false) :
    IO (Protected Profiles.Refusal id) := do
  let handle ← SQLiteJournal.openProtected sqlite db id
  let route : InputStaging.Route := ⟨profile.key, tool, tool, if blocked.isSome then "blocked" else "healthy"⟩
  return {
    claimant := 17, reader := ← SQLiteJournal.openReader sqlite db id
    prelaunch := fun request => do
      check (request.profile == profile.key && request.profileBinding == profile.binding tool.toString)
        "wrong profile for prelaunch"
      let receipt ← Prelaunch.apply handle.prelaunch request
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap receipt)
    start := fun request binding token => do
      let done ← match blocked with | some p => pure p | none => IO.Promise.new
      let worker ← Profiles.openService handle.store tool.toString #[profile] (inputStaging := #[route])
        (observeCapture := fun _ result => done.resolve (some result))
      let some answer ← worker.withStartSlot (worker.start request (some binding) (some token))
        | throw (IO.userError "unexpected drain")
      if let .error refusal := answer then
        check (refusal == .bindingConflict) s!"unexpected Start refusal {repr refusal}"
      if blocked.isNone then
        match answer, ← IO.wait done.result?, failed with
        | .ok .existing, some (some (.ok .existing)), _
        | .error .bindingConflict, some (some (.error .beginConflict)), _
        | .ok .admitted, some (some (.ok (.sealed 0 (.error (.commandFailed 42 _))))), true
        | .ok .admitted, some (some (.ok (.sealed 1 (.ok ())))), false => pure ()
        | _, _, _ => throw (IO.userError "unexpected replay or producer capture")
      return answer.map (JournalAuthority.box id Profiles.Admission).wrap }

private def exercise (sqlite tool : System.FilePath) (phase : String) (limit : Nat) : IO Unit := do
  check (["interrupt", "recover", "live", "command"].contains phase && [1, 2].contains limit) "unknown scenario"
  let dir ← IO.currentDir
  let db := dir / "journal"
  let live := phase == "live"
  let id ← if phase == "recover" then
      IO.ofExcept (JournalAuthority.parse (← IO.FS.readFile "authority"))
    else do
      let id ← JournalAuthority.SQLite.provision sqlite db
      IO.FS.writeFile "authority" id.val
      pure id
  let store ← ResourceReservedSQLite.openStore sqlite (dir / "ledger") "staging" #[⟨"slot", limit⟩]
  let (old, prior) ← grant id.val tool.toString 1 none
  let (next, fresh) ← grant id.val tool.toString 2 (some 0)
  let charged (held : Array Nat) := do
    let actual ← store.authority.held
    check (actual.size == held.size && held.all (fun n => actual.contains (old.key, n)) &&
      (← store.capacity) == #[⟨"slot", limit, held.size⟩]) s!"wrong holds, expected {held}"
  let current (call : GrantCall) (n : Nat) := do
    check ((← store.authority.dispatch call.key) == some (call.handle n).dispatch &&
      (← store.authority.authority call.key) == .pending (some n)) "wrong current grant"
  let route ← listener sqlite db tool id (failed := phase == "command")
  let endpoint := Endpoint.bound route
  -- Count consumer Starts, not just provider effects. Deliberate replay
  -- and conflict probes below use the endpoint directly, outside a visit.
  let sweep (call : GrantCall) (assignment : Nat) (trusted : Bool) (expected : Array Journal.Attempt) := do
    let starts ← IO.mkRef #[]
    let observed := { route with
      start := fun request binding token => do
        starts.modify (·.push request.attempt)
        route.start request binding token
      prelaunch := fun _ => throw (IO.userError "unexpected consumer prelaunch") }
    advance executionDecoder store (.bound observed) call assignment (·.quiescent trusted) true
    let actual ← starts.get
    check (actual == expected) s!"consumer Starts: expected {repr expected}, got {repr actual}"
  let read := (IetsJournal.reader endpoint.reader).readPage
  let original (rejected : Bool) := do
    let .page page ← read prior.attempt 0 1 | throw (IO.userError "lost predecessor")
    let .offsetAhead 0 ← read prior.attempt 1 1 | throw (IO.userError "predecessor moved past zero")
    let terminal : Option (Journal.Terminal IetsJournal.TerminalOutcome) :=
      if rejected then some ⟨0, .prelaunchRejected "evaluator input staging failed"⟩ else none
    check (page.attempt == prior.attempt && page.source == prior.source && page.reports.isEmpty &&
      page.terminal == terminal) "wrong predecessor journal"

  let done ← IO.Promise.new (α := Option Profiles.CaptureResult)
  if phase != "recover" then
    store.authority.reserve old.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant old.key old.operation old.request
      | throw (IO.userError "predecessor grant failed")
    -- Same exit code as the copy refusal, but here the command actually
    -- started. A direct producer's failure cannot establish quiescence.
    if phase == "command" then
      sweep old 0 true #[prior.attempt]
      let .ok (.awaitingQuiescence evidence) ←
          NamedCapacity.settleSuperseded executionDecoder store endpoint old 0 (·.quiescent true)
        | throw (IO.userError "direct command failure did not await quiescence")
      check (evidence.call == old && evidence.assignment == 0 && evidence.descriptor == prior &&
        evidence.terminal == ⟨0, .commandFailed 42 "producer failed\n"⟩ && evidence.joined.isNone)
        "wrong command evidence"
      sweep old 0 true #[]
      current old 0
      charged #[0]
      return

    -- Both recovery histories start with the same admission and blocked copy.
    let first ← listener sqlite db tool id (some done)
    let .ok .admitted ← NamedCapacity.begin store (.bound first) old
      | throw (IO.userError "expected fresh staging")
    let pid ← IO.FS.withFile "entered" .read (·.getLine)
    check (pid.trimAscii.toString.toNat?.isSome && !(← IO.hasFinished done.result?)) "copy not blocked"
    original false
    current old 0
    charged #[0]
    if phase == "interrupt" then
      IO.FS.writeFile "copy-pid" pid
      IO.Process.forceExit 75 -- A normal exit can wait for the blocked capture task.

  -- Explicit replay on a healthy listener does not restart the producer.
  original false
  let calls ← IO.FS.readFile "calls"
  let .ok .existing ← NamedCapacity.begin store endpoint old
    | throw (IO.userError "replay admitted another producer")
  let binding := prior.profileBinding.toUTF8
  let .error .bindingConflict ← endpoint.start ⟨prior.attempt, prior.profile⟩ binding ⟨Array.replicate 32 3⟩
    | throw (IO.userError "different token recovered predecessor")
  let .ok receipt ← route.prelaunch ⟨prior.attempt, prior.profile, binding, prior.operation⟩
    | throw (IO.userError "missing prelaunch receipt")
  let .occupied := receipt.value | throw (IO.userError "prelaunch took over open attempt")
  let visit := sweep old 0 true #[]
  visit
  original false
  current old 0
  charged #[0]

  -- This is a new authorization, not a takeover of the first Begin.
  let request := replace executionDecoder store route old 0 fresh.attempt.number next.operation
  rejectWith (request prior.operation) (·.toString.contains "fresh token") "replacement reused the token"
  let replaceOld := request fresh.operation
  if limit == 1 then
    rejectWith replaceOld (·.toString.contains "insufficient capacity") "replacement without headroom"
    check (← store.authority.lookupGrantReceipt next.key next.operation next.request).isNone "unexpected receipt"
    current old 0
    charged #[0]
  else
    check ((← replaceOld) == 1) "replacement failed"
    let .ok (work, 1) ← NamedCapacity.confirm store endpoint next | throw (IO.userError "no fresh receipt")
    check (work == fresh && work.source != prior.source) "replacement changed the authorized work"
    let .error .notDispatched ← NamedCapacity.begin store endpoint old | throw (IO.userError "stale Start")
    visit
    current next 1
    charged #[0, 1]
  let .unknown ← endpoint.reader.readPage fresh.attempt 0 1 | throw (IO.userError "replacement started work")
  check ((← IO.FS.readFile "calls") == calls) "replay touched the provider"
  let successor (trusted : Bool) := sweep next 1 trusted #[]
  if limit == 2 then
    sweep next 1 false #[fresh.attempt]
    let .page page ← read fresh.attempt 0 2 | throw (IO.userError "missing successor")
    let #[⟨0, (report, _)⟩] := page.reports | throw (IO.userError "wrong successor reports")
    check (page.attempt == fresh.attempt && page.source == fresh.source && page.terminal == some ⟨1, .completed⟩ &&
      report.name == ["fresh"] && report.result.isOk)
      "wrong successor journal"
    successor false -- No release on direct success without trust.
    current next 1
    charged #[0, 1]
  original false

  -- Only a live capture can record a staging refusal. Deliver it while
  -- the successor (if any) owns the decision but still holds its charge.
  if live then
    IO.FS.writeFile "gate" "!"
    let some (some (.ok (.sealed 0 (.error (.prelaunchRejected _))))) ← IO.wait done.result?
      | throw (IO.userError "expected returned staging refusal")
    original true
    let .ok (.settled evidence result true) ←
        NamedCapacity.settleSuperseded executionDecoder store endpoint old 0 (·.quiescent false)
      | throw (IO.userError "refusal did not settle its own charge")
    check (evidence.call == old && evidence.assignment == 0 && evidence.descriptor == prior &&
      result == (if limit == 1 then .committed else .stale)) "wrong predecessor decision"
  let remaining := if live then #[] else #[0]
  if limit == 2 then
    current next 1
    charged (remaining.push 1)
    successor true
    check ((← replaceOld) == 1) "replacement replay lost the receipt"
    visit
    check ((← store.authority.authority old.key) == .terminal 1 .succeeded) "lost successor decision"
  else if live then
    check ((← store.authority.authority old.key) == .terminal 0 .failed) "lost refusal"
  else current old 0
  charged remaining
  original live

def main (args : List String) : IO Unit := do
  let [sqlite, tool, phase, limit] := args | throw (IO.userError "expected SQLITE TOOL PHASE LIMIT")
  let some n := limit.toNat? | throw (IO.userError "invalid limit")
  exercise sqlite tool phase n
