import HydraEvaluation.IetsInventoryProfile
import HydraCompletionSQLite.Reserved
import HydraAdmission.RemoteEvaluationWork
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraQueue.NamedEvaluationMaterialization.Checkpoint
import HydraEvaluationNixCache.Profiles
import HydraEvaluationSQLite.Journal
import HydraEvaluationNixCacheLaws.Profiles

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
open Lean Hydra.Completion Hydra.Evaluator
open Hydra.Controller.RemoteEvaluationWork

private def check (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def authority := "pinned mixed evaluator journal"
private def attempt : Journal.Attempt := ⟨71, 3⟩
private def token : ByteArray := ⟨Array.replicate 32 40⟩
private def claimant : UInt64 := 17

private def descriptorFields : List (String × Json) := [
  ("version", toJson (2 : Nat)), ("context", toJson #[(42 : Nat)]),
  ("authority", toJson authority), ("count", toJson (1 : Nat)),
  ("chunk", toJson (0 : Nat)), ("depth", toJson (2 : Nat)),
  ("branchInventory", Json.mkObj [("version", toJson (1 : Nat)), ("rowLimit", toJson (64 : Nat))])]

private def checkpoint (encoded journal : String) :
    IO Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Grant := do
  let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨encoded, #[⟨"cpu", 1⟩]⟩)
  return ⟨⟨⟨attempt.invocation, 0⟩, 0, ⟨claimant, none, charged⟩⟩, 0, journal⟩

private def checkRetained : IO Unit := do
  -- Canonical encoding now includes requiresAuthority uniformly.
  let legacy := r#"{"attempt":"3","authority":"journal","invocation":"71","operation":["# ++
    "40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40" ++
    r#"],"profile":"jobs","profileBinding":"legacy","requiresAuthority":false}"#
  let fields ← IO.ofExcept (Json.parse legacy)
  for text in #["legacy", "  {broken", "{}", "{  }", "opaque" ++ String.singleton (Char.ofNat 0)] do
    let encoded := (fields.setObjVal! "profileBinding" (toJson text)).compress
    let grant ← checkpoint encoded "journal"
    let work ← IO.ofExcept grant.work
    check (work.reportKind == .ordinary && work.profileBinding == text && work.encode == encoded &&
        work.source == Profiles.journalBinding text.toUTF8 (some token))
      "recovery changed the original profile bytes or report kind"
    if text == "legacy" then
      check (work.encode == legacy) "the legacy descriptor changed on replay"
      let evidence : Seal := ⟨grant.call, 0, work, ⟨0, .completed⟩, none⟩
      check (!(← (evidence.quiescent true).toBaseIO).isOk)
        "legacy report admission bypassed the settlement policy"
  let pinned := JournalAuthority.marker ++ String.ofList (List.replicate 64 'a')
  let roster ← IO.ofExcept (Descriptor.forRoster attempt "jobs" "legacy".toUTF8 token)
  let protectedWork ← IO.ofExcept (roster pinned)
  let replay ← IO.ofExcept (← checkpoint protectedWork.encode pinned).work
  check (replay == protectedWork && replay.requiresAuthority && replay.reportKind == .ordinary)
    "the protected roster lost its report kind or authority requirement"
  check (!(Descriptor.create attempt "journal" "jobs" ⟨#[255]⟩ token).isOk)
    "a non-UTF-8 profile became an ordinary report"
  for encoded in #[" " ++ legacy, (fields.setObjVal! "reportKind" (toJson "ordinary")).compress] do
    check (!(← checkpoint encoded "journal").work.isOk) "accepted noncanonical retained work"

private def expression := r#"
  let d = derivation { name = "profile-inventory"; system = "x86_64-linux"; builder = "/bin/sh"; };
  in { leaf = d; }
"#

private def firstRow (reader : Journal.Reader ByteArray ByteArray ByteArray) : IO ByteArray := do
  for _ in [:120] do
    match ← reader.readPage attempt 0 1 with
    | .page page =>
      if let #[row] := page.reports then
        check (page.terminal.isNone && row.ordinal == 0) "ordinal zero did not precede evaluation closure"
        return row.report
    | _ => pure ()
    IO.sleep 25
  throw (IO.userError "the live collector did not produce its leading row")

def main (args : List String) : IO Unit := do
  let [iets, sqlite, location] := args | throw (IO.userError "expected IETS SQLITE DIRECTORY")
  checkRetained
  let sqlite := System.FilePath.mk sqlite
  let location ← IO.FS.realPath ⟨location⟩
  let source := location / "expression.nix"
  IO.FS.writeFile source expression
  let journal ← SQLiteJournal.openJournal sqlite (location / "profile-journal.sqlite")
  let capacity ← ReservedSQLite.openStore sqlite (location / "profile-capacity.sqlite") "mixed evaluator" 1
  let profile : Profiles.Profile := ⟨"mixed", source.toString,
    #["--no-instantiate", "--force-recurse", "--workers", "2"], some (Json.mkObj descriptorFields)⟩
  let binding := profile.binding iets
  let work ← IO.ofExcept (Descriptor.create attempt authority profile.key binding token)
  let mixed ← checkpoint work.encode authority
  let replay ← IO.ofExcept (NamedCapacity.interpret mixed.call.request.descriptor)
  check (replay.reportKind == .partitioned authority && replay.encode == work.encode && !mixed.work.isOk)
    "the ordinary checkpoint accepted a retained mixed report"
  check (!(Descriptor.create attempt "wrong namespace" profile.key binding token).isOk)
    "the grant relabelled the bound inventory authority"
  check (!(Descriptor.forRoster attempt profile.key binding token).isOk)
    "a journal-bound partition became a roster alternative"
  for (key, value) in #[("chunk", toJson (1 : Nat)), ("count", toJson (0 : Nat)),
      ("depth", toJson UInt32.size), ("context", toJson #[(256 : Nat)]),
      ("branchInventory", Json.null), ("managedExecution", toJson "unknown")] do
    let invalid := { profile with bindingDescriptor := some ((Json.mkObj descriptorFields).setObjVal! key value) }
    check (!(Descriptor.create attempt authority profile.key (invalid.binding iets) token).isOk &&
        !(IetsInventoryProfile.ofDescriptor invalid.bindingDescriptor).isOk)
      s!"admission or the producer ignored a malformed inventory field: {key}"
  -- A managed marker on an ordinary profile is checked at settlement.
  let unknown := { profile with bindingDescriptor := some (Json.mkObj [("managedExecution", toJson "unknown")]) }
  let invalid ← IO.ofExcept (Descriptor.create attempt authority profile.key (unknown.binding iets) token)
  let invalidCall : GrantCall := ⟨⟨attempt.invocation, 0⟩, 0, ⟨claimant, none, invalid.encode⟩⟩
  let evidence : Seal := ⟨invalidCall, 0, invalid, ⟨0, .completed⟩, none⟩
  check (!(← (evidence.quiescent true).toBaseIO).isOk)
    "an unknown managed marker was treated as trusted direct success"
  let some mode ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
    | throw (IO.userError "the attributed profile lost its collector mode")
  let invocation := mode.invocation attempt work.source
  let release ← IO.Promise.new (α := Unit)
  let finished ← IO.Promise.new (α := Option Profiles.CaptureResult)
  let guarded := { journal with
    appendBatch? := none
    append := fun attempt ordinal payload => do
    let result ← journal.append attempt ordinal payload
    if ordinal == 0 && result == .appended then
      let some () ← IO.wait release.result? | throw (IO.userError "could not resume the collector")
    return result }
  let service ← Profiles.openService guarded iets #[profile] fun _ outcome =>
    match outcome with
    | .ok .existing => pure ()
    | other => finished.resolve (some other)
  let endpoint : Legacy Profiles.Refusal := {
    authority, claimant
    start := fun request binding token => service.start request (some binding) (some token)
    reader := journal.reader }
  let request : Profiles.Request := ⟨attempt, profile.key⟩
  let call : GrantCall := ⟨⟨attempt.invocation, 0⟩, 0, ⟨claimant, none, work.encode⟩⟩
  let .error .invalidOperation ← service.start request (some binding)
    | throw (IO.userError "an unbound Start could select mixed rows")
  capacity.reserve call.key
  let .grant (.recorded (.granted _)) ← capacity.grant call.key call.operation call.request
    | throw (IO.userError "the mixed evaluator did not acquire its original slot")

  let leading ← try
    -- The first controller loses Start's reply after the evaluator's durable begin.
    let withholding : Legacy Profiles.Refusal := { endpoint with start := fun request binding token => do
      let .ok .admitted ← endpoint.start request binding token
        | throw (IO.userError "the original mixed Start was not admitted")
      throw (IO.userError "lost Start reply") }
    let .error _ ← (begin capacity (.legacy withholding) call).toBaseIO
      | throw (IO.userError "the original Start reply was not withheld")
    let leading ← firstRow journal.reader
    let .ok (.inventory _) := IetsInventoryJournal.decode invocation leading
      | throw (IO.userError "the test did not place a branch inventory at ordinal zero")
    let .ok .open ← settle executionDecoder capacity (.legacy endpoint) call (fun _ => throw (IO.userError "an open prefix reached settlement"))
      | throw (IO.userError "the grant probe refused the open mixed prefix")
    let .ok .existing ← begin capacity (.legacy endpoint) call
      | throw (IO.userError "the exact Start retry did not recover the running collector")
    let ordinary := { profile with bindingDescriptor := none }
    let ordinaryService ← Profiles.openService journal iets #[ordinary]
    let .error .bindingMismatch ← ordinaryService.start request (some binding) (some token)
      | throw (IO.userError "an ordinary configuration accepted the mixed Start binding")
    let .error .bindingConflict ← ordinaryService.start request (some (ordinary.binding iets)) (some token)
      | throw (IO.userError "an ordinary configuration reinterpreted the retained attempt")
    pure leading
  finally release.resolve ()

  let some (some (.ok (.sealed count (.ok ())))) ← IO.wait finished.result?
    | throw (IO.userError "the live configured collector did not seal")
  let forged := r#"{"kind":"branchInventory","attrPath":[],"drvPath":"forged.drv","outputs":{}}"#
  check (!(IetsJournal.decodeReport forged.toUTF8).isOk) "the ordinary row decoder interpreted a tagged inventory as a job"
  let managedFields ← IO.ofExcept ManagedIets.profileDescriptor.getObj?
  let hybrid := { profile with bindingDescriptor := some (Json.mkObj (descriptorFields ++ managedFields.toList)) }
  let unavailableManager : Profiles.ManagedStart := fun _ _ _ _ => throw (IO.userError "unexpected managed launch")
  let .error _ ← (Profiles.openService journal iets #[hybrid] (managedIets := some unavailableManager)).toBaseIO
    | throw (IO.userError "one profile selected both direct mixed and managed execution")

  let wrongSource : Legacy Profiles.Refusal := { endpoint with reader := ⟨fun readAttempt offset limit => do
    let .page page ← journal.reader.readPage readAttempt offset limit
      | throw (IO.userError "could not read the terminal fixture")
    return .page { page with source := Profiles.journalBinding binding (some ⟨Array.replicate 32 10⟩) }⟩ }
  let .error (.journal .wrongSource) ← settle executionDecoder capacity (.legacy wrongSource) call (fun _ => pure true)
    | throw (IO.userError "mixed settlement accepted a different operation")
  let managedTerminal : Legacy Profiles.Refusal := { endpoint with reader := ⟨fun readAttempt offset limit => do
    let .page page ← journal.reader.readPage readAttempt offset limit
      | throw (IO.userError "could not read the terminal fixture")
    let some terminal := page.terminal | throw (IO.userError "fixture lost its terminal marker")
    let some joined := IetsJournal.encodeJoined readAttempt page.source
        "hydra-iets-00000000000000000000000000000000.service" terminal.outcome
      | throw (IO.userError "could not construct the managed receipt fixture")
    return .page { page with terminal := some { terminal with outcome := joined } }⟩ }
  let .error _ ← (settle executionDecoder capacity (.legacy managedTerminal) call (fun _ => pure true)).toBaseIO
    | throw (IO.userError "the direct mixed profile accepted a managed terminal envelope")
  check ((← capacity.held).size == 1) "an unusable terminal released the original grant"

  let .ok (.settled evidence .committed true) ← settle executionDecoder capacity (.legacy endpoint) call (fun observed =>
    pure (observed.terminal.outcome == .completed && observed.terminal.reportCount == count && observed.joined.isNone))
    | throw (IO.userError "the verified mixed terminal did not release the original grant")
  check (evidence.descriptor.source == invocation.producer.binding && (← capacity.held).isEmpty)
    "settlement changed the retained attribution or the held allocation"
  let .ok (.settled _ .alreadyCommitted false) ← settle executionDecoder capacity (.legacy endpoint) call (fun _ => pure true)
    | throw (IO.userError "exact mixed settlement replay released capacity twice")
  let .ok observed ← IetsInventoryJournal.replay invocation (fun requested =>
    pure (if requested == invocation.producer then some journal.reader else none)) 1 64
    | throw (IO.userError "replay could not read through the exact mixed terminal")
  let #[first, second] := observed.rows | throw (IO.userError "a physical mixed row was lost after grant settlement")
  let .report job := second.event | throw (IO.userError "the branch inventory displaced its following report")
  check (first.raw == leading && first.ordinal == 0 && second.ordinal == 1 && job.name == ["leaf"] && job.result.isOk)
    "grant replay changed the mixed ordinals or the following positive"
  IO.println "Mixed attributed Start retry and grant settlement preserved both physical journal positions"
