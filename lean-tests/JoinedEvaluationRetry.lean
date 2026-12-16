import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.ManagedIets.Descriptor
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal
import HydraQueue.NamedEvaluationConsumer.JoinedRetry

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork Hydra.Evaluator
open Hydra.Controller.NamedEvaluationConsumer.JoinedRetry

private def token (n : UInt8) : ByteArray := ⟨Array.replicate 32 n⟩

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def refused (action : IO Inspection) (message : String) : IO Unit := do
  let .refused ← action | throw (IO.userError message)

/-- Test policy changes on the same diagnostic. The fixture supplies the
join and authorization as inputs, without running any evaluator. -/
private def exercise (sqlite dir : System.FilePath) (joined : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let database := dir / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite database
  let journal := (← SQLiteJournal.openProtected sqlite database id).store
  let route : Protected Unit id := {
    claimant := 17
    start := fun _ _ _ => throw (IO.userError "unexpected Start")
    reader := ← SQLiteJournal.openReader sqlite database id
    prelaunch := fun _ => throw (IO.userError "unexpected prelaunch") }
  let store ← ResourceReservedSQLite.openStore sqlite (dir / "ledger.sqlite") "retry" #[⟨"cpu", 2⟩]
  let profile : Profiles.Profile := ⟨"managed", "fixture", #[], some ManagedIets.profileDescriptor⟩
  let old ← IO.ofExcept (Descriptor.create ⟨91, 1⟩ id.val profile.key (profile.binding "/never-run")
    (token 11) (requiresAuthority := true))
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨old.encode, #[⟨"cpu", 2⟩]⟩)
  let call : GrantCall := ⟨⟨91, 0⟩, 41, ⟨17, none, charged⟩⟩
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "original grant failed")
  let intent : Intent := ⟨call, 0, 2, 42, token 12⟩
  let run := inspect IetsInventoryProfile.executionDecoder store route (·.quiescent false)
  let permit := fun (_ : Intent) (e : Seal) => e.descriptor == old && e.assignment == 0
  let .created ← journal.begin old.attempt old.source | throw (IO.userError "begin predecessor")
  refused (run intent permit) "open predecessor"
  let failure := IetsJournal.encodeTerminal (.commandFailed 1 "diagnostic")
  let unit := "hydra-iets-0123456789abcdef0123456789abcdef.service"
  let some bytes := IetsJournal.encodeJoined old.attempt old.source unit failure
    | throw (IO.userError "join encoding failed")
  let .sealed ← journal.seal old.attempt ⟨0, if joined then bytes else failure⟩
    | throw (IO.userError "seal predecessor")
  unless joined do
    refused (run intent permit) "missing join"
    refused (inspect IetsInventoryProfile.executionDecoder store route (fun _ => pure true) intent permit)
      "quiescence alone bypassed the missing join"
    return
  refused (run intent (fun _ _ => false)) "missing authorization"
  refused (inspect IetsInventoryProfile.executionDecoder store route (fun _ => pure false) intent permit)
    "missing physical confirmation"
  refused (run { intent with old := { call with key := ⟨91, 1⟩ } } permit) "crossed generation"
  refused (run { intent with assignment := 1 } (fun _ _ => true)) "crossed assignment"
  refused (run { intent with nextAttempt := 1 } permit) "reused sealed first attempt"
  refused (run { intent with nextToken := token 11 } permit) "reused token"
  refused (run { intent with nextOperation := 41 } permit) "reused operation"
  let .proposed evidence next ← run intent permit | throw (IO.userError "no proposal")
  let work ← IO.ofExcept (NamedCapacity.interpret next.request.descriptor)
  check (evidence.joined.isSome && next.key == call.key && next.operation == 42 &&
    next.request.claimant == 17 && next.request.expected == some 0 && work.attempt == ⟨91, 2⟩ &&
    work.source != old.source && work.operation == token 12 && work.profileBinding == old.profileBinding &&
    work.requiresAuthority && work.authority == id.val) "wrong proposal"
  let .created ← journal.begin ⟨91, 3⟩ work.source | throw (IO.userError "occupy attempt")
  refused (run { intent with nextAttempt := 3 } permit) "occupied target"
  check ((← store.authority.held) == #[(call.key, 0)] &&
    (← store.authority.lookupGrantReceipt next.key next.operation next.request).isNone)
    "inspection changed predecessor or acquired grant"
  -- Only the test driver performs these effects.
  check (← store.authority.release call.key 0) "predecessor release"
  -- The pending stamp can outlive its charge. A proposal alone therefore
  -- cannot witness the held premise of the physical retirement step.
  let .proposed _ _ ← run intent permit | throw (IO.userError "pending stamp lost at release")
  check (← store.authority.held).isEmpty "inspection restored a released charge"
  let .grant (.recorded (.granted 1)) ← store.authority.grant next.key next.operation next.request
    | throw (IO.userError "unavailable successor")
  let .created ← journal.begin work.attempt work.source | throw (IO.userError "successor already used")
  let .recorded 1 ← run intent (fun _ _ => false) | throw (IO.userError "lost historical receipt")
  refused (run { intent with nextToken := token 15 } permit) "conflicting receipt"
  refused (run { intent with nextAttempt := 4, nextOperation := 43, nextToken := token 16 } permit)
    "stale stamp"
  check ((← store.authority.held) == #[(call.key, 1)]) "successor charge changed"

def main (args : List String) : IO Unit := do
  let [sqlite, dir] := args | throw (IO.userError "expected SQLITE FRESH_DIR")
  exercise sqlite (System.FilePath.mk dir / "missing") false
  exercise sqlite (System.FilePath.mk dir / "joined") true
