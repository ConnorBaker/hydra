import HydraAdmissionSQLiteLaws.Runtime.SubscriberController
import HydraAdmissionSQLiteLaws.Runtime.Subscribers
import HydraAdmissionSQLite.SharedRealization
import HydraEvaluationLaws.Execution.SharedAdmission
import HydraCompletionSQLite.Reserved
import HydraWorkerRecoverySQLite.Recovery
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraCompletionSQLite.Store
import HydraWeb.Jobsets.SharedResult
import HydraWeb.Jobsets.SQLiteMode
import HydraCompletionSQLiteLaws.Store

open Hydra.Completion
open Hydra.Controller.SharedRealization

private structure Fixture where
  lean : String
  file : String
  sqlite : System.FilePath
  directory : System.FilePath

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def Fixture.pool (fixture : Fixture) : IO Pool :=
  openSQLite fixture.sqlite (fixture.directory / "gateway.sqlite") "realization" 1

private def Fixture.launch (fixture : Fixture) (mode : String) :
    IO (IO.Process.Child {stdin := .null}) :=
  IO.Process.spawn {
    cmd := fixture.lean
    stdin := .null
    args := #["--run", fixture.file, mode, fixture.lean, fixture.file,
      fixture.sqlite.toString, fixture.directory.toString]
  }

-- A competing controller elaborates the entire fixture before it can signal.
private def Fixture.waitFor (fixture : Fixture) (marker : String) (attempts := 1500) : IO Unit := do
  for _ in [:attempts] do
    if ← (fixture.directory / marker).pathExists then return
    IO.sleep 20
  throw (IO.userError s!"timed out waiting for {marker}")

private def Fixture.check (fixture : Fixture) (mode : String) : IO Unit := do
  let child ← fixture.launch mode
  expect ((← child.wait) == 0) s!"{mode} failed in a separate controller process"

private def Fixture.exercise (fixture : Fixture) : IO Unit := do
  discard <| fixture.pool
  let first ← fixture.launch "hold"
  try
    fixture.waitFor "acquired"
    fixture.check "compete"
  finally
    IO.FS.writeFile (fixture.directory / "finish") "finish"
  expect ((← first.wait) == 0) "original owner could not settle the successful call"
  fixture.check "after-release"
  fixture.check "lose-observation"
  fixture.check "after-restart"
  fixture.check "exact-history"

private def first : Key := ⟨0, 0⟩
private def second : Key := ⟨1, 0⟩
private def third : Key := ⟨2, 0⟩
private def fourth : Key := ⟨3, 0⟩

open Hydra.Controller.SharedSubscribers

private def latest : Key := ⟨first.request, UInt64.ofNat (2^64 - 1)⟩

private def Fixture.terms (fixture : Fixture) : IO Scope := do
  let history ← IO.FS.readFile (fixture.directory / "history")
  return ⟨history, ⟨latest, 0, ⟨0, none, "build the shared output"⟩⟩,
    [⟨second, "Alice", "out"⟩, ⟨third, "Bob", "out"⟩]⟩

private inductive Credential where
  | registrar | left | right | receiver | invalid

private def policy (scope : Scope) : Policy Credential Key where
  authenticate q := match q.credential with
    | .registrar => some "registrar"
    | .left => some "Alice"
    | .right => some "Bob"
    | .receiver => some "receiver"
    | .invalid => none
  admit requested principal := decide (requested = scope) && principal == "registrar"
  interruptUnused requested := decide (requested = scope)
  delivered requested who key token proof :=
    decide (requested = scope) && who == "receiver" && token == "out" && proof == key

private abbrev Ended := Attempt × Bool × String

private def offline : Executor Ended where
  start _ := throw (IO.userError "offline controller launched work")
  inspect _ := pure none
  quiescent actual evidence := decide (actual = evidence.1) && evidence.2.1
  accept actual evidence := if actual = evidence.1 then some (.succeeded evidence.2.2.toUTF8) else none

private def Fixture.openService (fixture : Fixture) (scope : Scope) (executor : Executor Ended) :
    IO (Service Credential Key Ended) := do
  let openAt := openControllerSQLite fixture.sqlite (fixture.directory / "group.sqlite") "closed" 1
  let gate := policy scope
  expect ((← openAt gate executor scope .invalid).isNone &&
      (← openAt gate executor scope .left).isNone &&
      (← openAt {gate with interruptUnused := fun _ => false} executor scope .registrar).isNone)
    "accepted unauthenticated, unauthorized or noninterruptible admission"
  let some service ← openAt gate executor scope .registrar | throw (IO.userError "registration refused")
  expect (← service.request ⟨scope, .registrar, .register⟩) "registration retry refused"
  return service

private def Fixture.build (fixture : Fixture) (active : Bool) : IO String := do
  let some nix ← IO.getEnv "HYDRA_SHARED_NIX" | throw (IO.userError "missing fixture Nix")
  let dir ← SQLiteHistory.absoluteDatabasePath fixture.directory
  let store := s!"local?store={dir}/store&state={dir}/state&log={dir}/log"
  let expression := r#"derivation {
    name = "shared-output";
    system = builtins.currentSystem;
    builder = builtins.getEnv "HYDRA_SHARED_BASH";
    gate = builtins.getEnv "HYDRA_SHARED_GATE";
    pause = builtins.getEnv "HYDRA_SHARED_SLEEP";
    args = [ "-ec" ''
      if [[ -n "$gate" ]]; then
        printf started > "$gate/started"
        until [[ -e "$gate/continue" ]]; do
          (( SECONDS < 90 )) || exit 1
          "$pause" 0.05
        done
      fi
      printf shared > "$out"
    '' ];
  }"#
  let output ← IO.Process.run {
    cmd := nix
    args := #["--store", store, "build", "--no-link", "--print-out-paths", "--impure", "--expr", expression]
    env := #[("NIX_CONF_DIR", some (dir / "conf").toString), ("NIX_USER_CONF_FILES", some ""),
      ("HYDRA_SHARED_GATE", some (if active then dir.toString else "")),
      ("NIX_CONFIG", some ("experimental-features = nix-command\nplugin-files =\nbuilders =\n" ++
        "max-jobs = 1\nbuild-users-group =\nsandbox = false\nsubstitute = false\n"))] }
  let path := output.trimAscii.toString
  expect ((← IO.FS.readFile path) == "shared") "wrong shared result"
  return path

private def subscribers (fixture : Fixture) (key : Key := latest) (owner := "Bob") : IO Group := do
  let call : Submission := ⟨key, 0, ⟨0, none, "build the shared output"⟩⟩
  openGroupSQLite fixture.sqlite (fixture.directory / "group.sqlite") "closed" 1 key
    call.request.descriptor [(⟨second, "Alice", "out"⟩, call), (⟨third, owner, "out"⟩, call)]

private def Fixture.sharedBuild (fixture : Fixture) (active : Bool) : IO Unit := do
  let db := fixture.directory / "group.sqlite"
  IO.FS.writeFile (fixture.directory / "history") (← historySQLite fixture.sqlite db "closed" 1)
  let scope ← fixture.terms
  discard <| fixture.openService scope offline
  let group ← subscribers fixture
  let .error _ ← (openEvidenceSQLite fixture.sqlite db "closed" 1).toBaseIO
    | throw (IO.userError "direct launch bypassed subscriber checks")
  let .error _ ← (subscribers fixture latest "Alice").toBaseIO
    | throw (IO.userError "reopening transferred subscriber ownership")
  let .error _ ← (subscribers fixture fourth).toBaseIO
    | throw (IO.userError "one subscriber joined two executions")
  let some pending ← group.prepare | throw (IO.userError "missing shared hold")
  discard <| SQLiteHistory.query fixture.sqlite db "
    CREATE TRIGGER skip_issue BEFORE UPDATE ON hydra_shared_groups BEGIN SELECT RAISE(IGNORE); END;"
  let .error _ ← pending.issue.toBaseIO | throw (IO.userError "suppressed issue returned a lease")
  discard <| SQLiteHistory.query fixture.sqlite db "DROP TRIGGER skip_issue;"
  unless active do fixture.check "withdraw"
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let expected : Attempt := ⟨scope.history, latest, ⟨0, 0, 0, "build the shared output"⟩⟩
  let launches ← IO.mkRef (0 : Nat)
  let ended ← IO.mkRef (none : Option Ended)
  let executor : Executor Ended := { offline with
    inspect := fun _ => ended.get
    start := fun attempt => do
      launches.modify (· + 1)
      expect (attempt == expected && (← authority.held) == #[(latest, 0)]) "wrong shared launch"
      let observer ← if active then some <$> fixture.launch "active-withdraw" else pure none
      let path ← try fixture.build active finally
        if let some child := observer then
          expect ((← child.wait) == 0) "active withdrawal failed"
      ended.set (some (attempt, false, path))
      throw (IO.userError "lost start reply") }
  -- The first controller obtained the claim but never returned its handle.
  -- The replacement recovers the current grant and wins against stale issuance.
  let service ← fixture.openService scope executor
  let .error (.userError "lost start reply") ← service.advance.toBaseIO
    | throw (IO.userError "expected a committed build with a lost response")
  let some (_, _, path) ← ended.get | throw (IO.userError "missing build")
  let replacement ← fixture.openService scope executor
  replacement.advance
  expect ((← pending.issue).isNone && (← group.prepare).isNone &&
    (← authority.held) == #[(latest, 0)]) "repeated launch or settlement without quiescence"
  ended.set (some ({expected with key := first}, true, path))
  expect (!(← replacement.reconcile) && (← authority.held) == #[(latest, 0)])
    "an older generation settled the current attempt"
  ended.set (some (expected, true, path))
  replacement.advance
  expect ((← launches.get) == 1 && (← authority.held).isEmpty) "did not settle exactly one build"
  fixture.check "first-receipt"
  fixture.check "second-receipt"
  fixture.check "receipts"

private def Fixture.cancelBuild (fixture : Fixture) : IO Unit := do
  for active in [false, true] do
    let db := fixture.directory / (if active then "issued.sqlite" else "unused.sqlite")
    let call : Submission := ⟨first, 0, ⟨0, none, "one"⟩⟩
    let openGroup := openGroupSQLite fixture.sqlite db "one" 1 first "one" [(⟨second, "Alice", "out"⟩, call)]
    let group ← openGroup
    let some pending ← group.prepare | throw (IO.userError "missing cancellable call")
    let lease ← if active then pending.issue else pure none
    let replacement ← openGroup
    replacement.withdraw second "Alice"
    let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "one" 1
    expect ((← replacement.prepare).isNone && (← pending.issue).isNone) "launched without demand"
    if active then
      let some issued := lease | throw (IO.userError "missing issued lease")
      expect (!(← replacement.cancelUnused) && (← authority.held) == #[(first, 0)] &&
        (← group.history).status == .pending) "withdrawal settled uncertain use"
      expect (!(← replacement.recoverCompleted fun _ _ => pure none) &&
        (← authority.held) == #[(first, 0)]) "missing evidence released an issued call"
      expect (← issued.complete .failed) "finished lease could not settle"
    else
      expect (!(← replacement.recoverCompleted fun _ _ => throw (IO.userError "unissued grant inspected")) &&
        (← replacement.cancelUnused) && (← group.history).status == .terminal .cancelled)
        "unused claim was not durably cancelled"
    expect (← authority.held).isEmpty "quiescent call kept its slot"

private def Fixture.subscriberStep (fixture : Fixture) (mode : String) : IO Unit := do
  let scope ← fixture.terms
  let service ← fixture.openService scope offline
  let send := fun credential change => service.request ⟨scope, credential, change⟩
  let unpaid := [(third, "out")]
  let paid := [(second, "out")]
  if mode == "withdraw" then
    let stale := {scope with call := {scope.call with key := first}}
    expect (!(← send .invalid (.withdraw second)) &&
      !(← service.request ⟨stale, .left, .withdraw second⟩) &&
      (← send .left (.withdraw second)) && (← send .left (.withdraw second)) &&
      !(← send .left (.withdraw third)) && !(← send .right (.withdraw ⟨third.request, 1⟩)) &&
      !(← send .receiver (.acknowledge third "other" third)) &&
      !(← send .right (.acknowledge third "out" third)) &&
      !(← send .receiver (.acknowledge third "out" second)) &&
      (← service.subscribers) == (unpaid, [])) "withdrawal or unknown receipt paid a sibling"
    return
  let .terminal (.succeeded raw) ← service.result | throw (IO.userError "lost build evidence")
  expect (← service.withdrawHeld scope .right third scope.attempt).isNone "terminal dispatch still withdrew"
  let some path := String.fromUTF8? raw | throw (IO.userError "invalid output receipt")
  expect ((← IO.FS.readFile path) == "shared") "lost result"
  service.advance
  match mode with
  | "first-receipt" =>
    expect ((← service.subscribers) == (unpaid, []) && (← send .receiver (.acknowledge second "out" second)))
      "withdrawal or late acknowledgment lost"
  | "second-receipt" =>
    expect ((← service.subscribers) == (unpaid, paid)) "replacement lost the first receipt before replay"
    expect ((← send .receiver (.acknowledge second "out" second)) && (← service.subscribers) == (unpaid, paid) &&
      (← send .receiver (.acknowledge third "out" third))) "receipt replay consumed the sibling"
  | _ =>
    let (live, receipts) ← service.subscribers
    expect (live.isEmpty && receipts.length == 2 && receipts.contains (second, "out") &&
      receipts.contains (third, "out")) "replacement lost independent receipts"

-- Synchronize with an actual builder. Neither a terminal result nor a
-- receipt exists yet. This controller cannot itself start any work.
private def Fixture.activeWithdrawal (fixture : Fixture) : IO Unit := do
  try
    fixture.waitFor "started" 3000
    let scope ← fixture.terms
    let service ← fixture.openService scope offline
    let call := scope.attempt
    let left := service.withdrawHeld scope .left second
    let db := fixture.directory / "group.sqlite"
    let before ← service.subscribers
    for stale in [{call with history := "other"}, {call with key := first},
        {call with dispatch := {call.dispatch with claimant := 1}},
        {call with dispatch := {call.dispatch with operation := 1}},
        {call with dispatch := {call.dispatch with assignment := 1}},
        {call with dispatch := {call.dispatch with descriptor := "different"}}] do
      expect (← left stale).isNone "crossed held attempt"
    expect ((← service.withdrawHeld scope .right second call).isNone &&
      (← service.withdrawHeld scope .left ⟨second.request, 1⟩ call).isNone &&
      (← service.withdrawHeld {scope with members := scope.members.reverse} .left second call).isNone)
      "crossed owner, subscriber generation or terms"
    discard <| SQLiteHistory.query fixture.sqlite db "
      CREATE TRIGGER skip_held BEFORE UPDATE ON hydra_shared_groups BEGIN SELECT RAISE(IGNORE); END;"
    expect ((← left call).isNone && (← service.subscribers) == before)
      "acknowledged a suppressed or rejected withdrawal"
    discard <| SQLiteHistory.query fixture.sqlite db "DROP TRIGGER skip_held;"
    let sibling := [(third, "out")]
    expect ((← left call) == some sibling) "held withdrawal lost the sibling"
    let replacement ← fixture.openService scope offline
    expect ((← replacement.withdrawHeld scope .left second call) == some sibling)
      "held withdrawal replay changed remaining demand"
    replacement.advance
    let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
    expect ((← replacement.result) == .pending && (← authority.held) == #[(latest, 0)] &&
      (← replacement.subscribers) == ([(third, "out")], []))
      "withdrawal lost the active sibling, settled early or released its hold"
  finally
    IO.FS.writeFile (fixture.directory / "continue") "continue"

-- Hold the issuing controller at its conditional subscriber update, before the write
-- or after the commit but before the response reaches Pending.issue.
private def Fixture.issueRace (fixture : Fixture) (wrapper : System.FilePath)
    (issuedFirst : Bool) : IO Unit := do
  let db := fixture.directory / "group.sqlite"
  IO.FS.writeFile (fixture.directory / "history") (← historySQLite fixture.sqlite db "closed" 1)
  let later := {second with generation := 1}
  let scope := { (← fixture.terms) with members := [⟨second, "Alice", "out"⟩, ⟨later, "Bob", "out"⟩] }
  let owner ← fixture.openService scope offline
  let paid := [(second, "out")]
  let live := [(later, "out")]
  expect ((← owner.request ⟨scope, .receiver, .acknowledge second "out" second⟩) &&
    (← owner.subscribers) == (live, paid)) "receipt discharged a different generation"
  let group ← openGroupSQLite fixture.sqlite db "closed" 1 latest scope.call.request.descriptor
    (scope.members.map (·, scope.call)) (some scope.history)
  let some stale ← group.prepare | throw (IO.userError "missing tentative claim")
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let starts ← IO.mkRef (0 : Nat)
  let executor : Executor Ended := { offline with
    start := fun attempt => do
      starts.modify (· + 1)
      expect (attempt == scope.attempt && (← owner.subscribers) == ([], paid) &&
        (← authority.held) == #[(latest, 0)]) "wrong attempt, demand or charge at start"
      throw (IO.userError "uncertain start") }
  let issuer ← {fixture with sqlite := wrapper}.openService scope executor
  let issued := SQLiteHistory.query fixture.sqlite db
    "SELECT json_extract(CAST(snapshot AS TEXT), '$.issued') FROM hydra_shared_groups;"
  let task ← IO.asTask (prio := .dedicated) issuer.advance
  try
    fixture.waitFor "paused" 600
    expect ((← issued) == (if issuedFirst then "1" else "0") && (← starts.get) == 0 &&
      (← authority.held) == #[(latest, 0)]) "wrong cut or early executor"
    expect (!(← owner.request ⟨scope, .left, .withdraw later⟩) &&
      (← owner.subscribers) == (live, paid)) "crossed generation withdrew demand"
    expect ((← owner.request ⟨scope, .right, .withdraw later⟩) &&
      (← owner.subscribers) == ([], paid) && (← owner.result) == .pending &&
      (← authority.held) == #[(latest, 0)] && (← starts.get) == 0)
      "last withdrawal settled or released the reservation"
  finally
    IO.FS.writeFile (fixture.directory / "resume") "resume"
  let outcome ← IO.wait task
  let edits ← IO.FS.readFile (fixture.directory / "edits")
  if issuedFirst then
    expect ((← owner.result) == .pending && (← authority.held) == #[(latest, 0)] &&
      (← authority.dispatch latest) == some scope.attempt.dispatch)
      "issued attempt changed before recovery"
  else
    expect ((← owner.result) == .terminal .cancelled && (← authority.held).isEmpty)
      "unused grant still charged before recovery"
  let replacement ← fixture.openService scope offline
  expect ((← replacement.request ⟨scope, .right, .withdraw later⟩) &&
    (← replacement.subscribers) == ([], paid) && (← stale.issue).isNone)
    "retry reopened demand or the old handle launched again"
  replacement.advance
  if issuedFirst then
    let .error (.userError "uncertain start") := outcome
      | throw (IO.userError "missing failed executor response")
    expect (edits == "applied\n" && (← starts.get) == 1 && (← issued) == "1" &&
      (← replacement.result) == .pending && (← authority.held) == #[(latest, 0)] &&
      !(← group.cancelUnused)) "uncertain issued attempt lost its charge"
    let confirm := fun stopped => fixture.openService scope {offline with
      inspect := fun _ => pure (some (scope.attempt, stopped, "done"))}
    expect (!(← (← confirm false).reconcile) && (← authority.held) == #[(latest, 0)])
      "unconfirmed use released the slot"
    expect ((← (← confirm true).reconcile) && (← authority.held).isEmpty &&
      (← replacement.result) == .terminal (.succeeded "done".toUTF8))
      "confirmed use did not settle"
  else
    if let .error err := outcome then throw err
    expect (edits == "retry\napplied\n" && (← starts.get) == 0 && (← issued) == "0" &&
      (← replacement.result) == .terminal .cancelled && (← authority.held).isEmpty)
      "withdrawal did not prevent stale issuance and retire the unused grant"
  expect ((← replacement.subscribers) == ([], paid)) "settlement erased the receipt"
  IO.println (if issuedFirst then "subscriber issuance won" else "subscriber withdrawal won")

-- Capture the cancellation read, then interpose edits before the resolver
-- sees the grant. Rollback is confined to a separate disposable database.
private def Fixture.cancelRace (fixture : Fixture) (wrapper : System.FilePath)
    (rollback : Bool) : IO Unit := do
  let db := fixture.directory / "group.sqlite"
  let query := SQLiteHistory.query fixture.sqlite db
  IO.FS.writeFile (fixture.directory / "history") (← historySQLite fixture.sqlite db "closed" 1)
  let scope ← fixture.terms
  let owner ← fixture.openService scope offline
  let openGroup := fun sqlite => openGroupSQLite sqlite db "closed" 1 latest
    scope.call.request.descriptor (scope.members.map (·, scope.call)) (some scope.history)
  let group ← openGroup fixture.sqlite
  let blocked ← openGroup wrapper
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let some stale ← group.prepare | throw (IO.userError "missing tentative claim")
  let paid := [(second, "out")]
  let live := [(third, "out")]
  expect ((← owner.request ⟨scope, .receiver, .acknowledge second "out" second⟩) &&
    !(← owner.request ⟨scope, .left, .withdraw third⟩) &&
    (← owner.subscribers) == (live, paid) && !(← group.cancelUnused))
    "crossed owner or receipt removed live demand"
  let previous ← query "SELECT hex(snapshot) FROM hydra_shared_groups;"
  expect ((← owner.request ⟨scope, .right, .withdraw third⟩) &&
    (← owner.subscribers) == ([], paid)) "last withdrawal failed"
  let task ← IO.asTask (prio := .dedicated) blocked.cancelUnused
  try
    fixture.waitFor "paused" 600
    let added := {scope with members := scope.members ++ [⟨fourth, "Carol", "out"⟩]}
    let .error _ ← (openControllerSQLite fixture.sqlite db "closed" 1 (policy added) offline
        added .registrar).toBaseIO
      | throw (IO.userError "late subscriber changed a sealed roster")
    let replacement ← fixture.openService scope offline
    expect ((← replacement.request ⟨scope, .right, .withdraw third⟩) &&
      (← replacement.request ⟨scope, .receiver, .acknowledge third "out" third⟩) &&
      (← replacement.subscribers) == ([], (third, "out") :: paid) &&
      (← replacement.result) == .pending && (← authority.held) == #[(latest, 0)])
      "an intervening edit reopened demand or settled the grant"
    if rollback then
      discard <| query s!"UPDATE hydra_shared_groups SET snapshot = X'{previous}';"
      expect ((← replacement.subscribers) == (live, paid) && !(← group.cancelUnused) &&
        (← stale.issue).isSome && !(← group.cancelUnused))
        "rollback did not restore demand and allow the old handle to issue"
  finally
    IO.FS.writeFile (fixture.directory / "resume") "resume"
  let .ok true ← IO.wait task | throw (IO.userError "unused cancellation failed")
  let replacement ← fixture.openService scope offline
  expect ((← replacement.result) == .terminal .cancelled && (← authority.held).isEmpty &&
    (← stale.issue).isNone) "the cancellation did not retire its exact grant"
  expect ((← replacement.subscribers) ==
    (if rollback then (live, paid) else ([], (third, "out") :: paid)))
    "cancellation changed subscriber history"
  IO.println (if rollback then "subscriber rollback admitted stale cancellation"
    else "subscriber cancellation preserved sealed history")

private def later : Key := {second with generation := 1}

private def Fixture.lastScope (fixture : Fixture) : IO Scope := do
  return { (← fixture.terms) with members := [⟨second, "Alice", "out"⟩, ⟨later, "Bob", "out"⟩] }

-- Reopen with the execution already terminal, its slot still charged and only
-- the earlier subscriber generation paid. The executor reports independently.
private def Fixture.recoverLast (fixture : Fixture) : IO Unit := do
  let scope ← fixture.lastScope
  let db := fixture.directory / "group.sqlite"
  let path ← IO.FS.readFile (fixture.directory / "ended")
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let replacement ← fixture.openService scope offline
  let call := scope.attempt
  let success := Evidenced.Observation.terminal (.succeeded path.toUTF8)
  let held := #[(latest, 0)]
  replacement.advance
  expect ((← replacement.result) == success && (← authority.held) == held &&
    (← replacement.subscribers) == ([], [(second, "out")]) &&
    (← replacement.withdrawHeld scope .right later call).isNone)
    "restart confused a terminal hold with a pending dispatch or an independent receipt"
  let pay := fun proof => replacement.request ⟨scope, .receiver, .acknowledge later "out" proof⟩
  expect (!(← pay second) && (← replacement.subscribers) == ([], [(second, "out")]))
    "a receipt for the first generation discharged the second"
  expect ((← pay later) && (← pay later)) "lost late receipt or refused replay"
  let paid ← replacement.subscribers
  expect (paid.1.isEmpty && paid.2.length == 2 && paid.2.contains (second, "out") &&
    paid.2.contains (later, "out") && (← authority.held) == held)
    "subscriber replay changed the charge or lost a sibling"
  let recover := fun evidence => do
    let service ← fixture.openService scope {offline with inspect := fun _ => pure (some evidence)}
    service.reconcile
  for report in [({call with key := first}, true, path), (call, false, path),
      (call, true, path ++ "-different")] do
    expect (!(← recover report) && (← authority.held) == held && (← replacement.result) == success &&
      (← replacement.subscribers) == paid) "an inadmissible report changed settlement or subscribers"
  expect ((← recover (call, true, path)) && (← authority.held).isEmpty &&
    (← recover (call, true, path)) && (← authority.held).isEmpty && (← replacement.result) == success &&
    (← replacement.subscribers) == paid && (← IO.FS.readFile path) == "shared")
    "settlement replay changed independent subscriber evidence or the successful result"

-- Lose the start reply while the builder is still gated. Both subscriber
-- generations name the same request and occurrence.
private def Fixture.lastHeld (fixture : Fixture) : IO Unit := do
  let db := fixture.directory / "group.sqlite"
  IO.FS.writeFile (fixture.directory / "history") (← historySQLite fixture.sqlite db "closed" 1)
  let scope ← fixture.lastScope
  let call := scope.attempt
  let launched ← IO.mkRef none
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let service ← fixture.openService scope {offline with start := fun attempt => do
    expect (attempt == call) "wrong issued attempt"
    launched.set (some (← IO.asTask (prio := .dedicated) (fixture.build true)))
    throw (IO.userError "lost start reply")}
  expect (← service.withdrawHeld scope .left second call).isNone "withdrew against an unissued call"
  let .error (.userError "lost start reply") ← service.advance.toBaseIO
    | throw (IO.userError "expected an unconfirmed start")
  let some builder ← launched.get | throw (IO.userError "missing shared builder")
  try
    fixture.waitFor "started"
    expect ((← authority.dispatch latest) == some call.dispatch && (← authority.held) == #[(latest, 0)] &&
      (← service.withdrawHeld scope .left second call) == some [(later, "out")] &&
      (← service.withdrawHeld scope .right later call) == some []) "lost the final withdrawal"
    let replacement ← fixture.openService scope offline
    replacement.advance
    expect ((← replacement.subscribers) == ([], []) && (← replacement.result) == .pending &&
      (← authority.held) == #[(latest, 0)] && !(← IO.hasFinished builder))
      "last withdrawal settled an uncertain start"
  finally
    IO.FS.writeFile (fixture.directory / "continue") "continue"
  let path ← IO.ofExcept (← IO.wait builder)
  IO.FS.writeFile (fixture.directory / "ended") path
  let replacement ← fixture.openService scope {offline with inspect := fun _ => pure (some (call, false, path))}
  expect (!(← replacement.reconcile)) "an unconfirmed end settled the build"
  -- The fixture receiver supplies synthetic delivery evidence, independently
  -- of the executor. The same token on a different generation cannot pay.
  let accept := fun k => replacement.request ⟨scope, .receiver, .acknowledge second "out" k⟩
  expect (!(← accept later) && (← accept second)) "accepted crossed evidence or refused a late receipt"
  let resumed ← fixture.openService scope offline
  resumed.advance
  expect ((← resumed.subscribers) == ([], [(second, "out")]) && (← resumed.result) == .pending &&
    (← authority.held) == #[(latest, 0)]) "receipt paid another generation or settled the attempt"
  -- Suppress only the slot release. Resolution commits in its own transaction.
  discard <| SQLiteHistory.query fixture.sqlite db "
    CREATE TRIGGER suppress BEFORE UPDATE OF slot_held ON hydra_reserved_evidenced_grants
    WHEN OLD.slot_held = 1 AND NEW.slot_held = 0 BEGIN SELECT RAISE(IGNORE); END;"
  let finished ← fixture.openService scope {offline with inspect := fun _ => pure (some (call, true, path))}
  let .error _ ← finished.reconcile.toBaseIO | throw (IO.userError "suppressed release was acknowledged")
  expect ((← finished.result) == .terminal (.succeeded path.toUTF8) &&
    (← authority.held) == #[(latest, 0)]) "missed terminal but charged cut"
  discard <| SQLiteHistory.query fixture.sqlite db "DROP TRIGGER suppress;"
  fixture.check "recover-last"

-- Supply two possible closed groups for one real lease. The pool knows
-- the execution grant, but cannot identify the subscriber's owner.
open Hydra.WorkerExecution in
private def withdrawal (lease : Hydra.Web.Jobsets.SharedResult.Lease) (descriptor : String) :
    IO Unit := do
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨first, 0, ⟨0, none, descriptor⟩⟩
  let observed := (lease.key, lease.dispatch)
  let earlier : Hydra.SharedAdmission.Subscriber Bool Nat := ⟨second, false, 7⟩
  let later : Key := ⟨second.request, second.generation + 1⟩
  for owner in [false, true] do
    let member : Hydra.SharedAdmission.Subscriber Bool Nat := ⟨later, owner, 7⟩
    let some group := Hydra.SharedAdmission.Ledger.register call [(earlier, call), (member, call)]
      | throw (IO.userError "failed to register the closed group")
    expect (observed == group.binding) "the lease did not match the original grant"
    let retry := (group.withdraw second false).withdraw second false
    let receipts := [(second, 7), (later, 8)]
    expect (retry.interrupt receipts observed true .active == .active)
      "a retry or a receipt for another generation removed a live sibling"
    let current := retry.withdraw later false
    let test := current.interrupt receipts observed true
    -- Compare both orders on the same lease. Neither start reply arrives.
    let early := (test .pending).observeStart false
    let started := Phase.pending.observeStart false
    let late := test started.2
    let quiet : Event Unit := .confirmQuiescence
    expect (early.1.isNone && started.1.isNone && late.advance quiet == .quiescent &&
      test (Phase.active.advance quiet) == .quiescent) "natural finish depended on interruption"
    if owner then
      expect (early.2 == .active && late == .active) "racing test ignored a surviving generation"
      expect (test .pending == .pending && test .active == .active)
        "another owner or occurrence withdrew the live reason"
      expect (current.interrupt [(later, 7)] observed true .active == .stopping)
        "the accepted occurrence did not discharge its own reason"
    else
      expect (early.2 == .quiescent && late == .stopping)
        "withdrawal confused a pending permission with active use"
      let retries : List (Event Unit) := [.completion (.terminal (.succeeded ())), .start, .revoke, .settle]
      let still := retries.foldl Phase.advance late
      expect (still == .stopping && (still.advance quiet).advance (.settle : Event Unit) == .settled)
        "completion or settlement supplied missing quiescence"
      expect (current.interrupt [] observed false .active == .active)
        "withdrawal supplied interruption permission"
      let other := (lease.key, {lease.dispatch with assignment := lease.dispatch.assignment + 1})
      expect (current.interrupt [] other true .active == .active)
        "a different assignment borrowed the original interruption"

private def Fixture.exactHistory (fixture : Fixture) : IO Unit := do
  let database := fixture.directory / "evidence.sqlite"
  let drv := "/nix/store/selected.drv"
  let path := "/nix/store/actual"
  let tools : Hydra.Web.Jobsets.Tools := ⟨"unused", "/unused", "/unused", "evaluator", "/nix/store"⟩
  let work : Hydra.Web.Jobsets.Admission := ⟨⟨1, "jobs.nix", #[]⟩, ⟨["job"], "out"⟩,
    ⟨drv, #[("out", none)]⟩⟩
  let graph : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[("selected.drv", ⟨"fixture", #[("out", .deferred)], #[], #[]⟩)]⟩
  let built ← IO.ofExcept <| Hydra.Store.Realization.observeBuild
    ⟨tools.nixStore, "actual worker store"⟩ tools.storeDir graph drv
    r#"[{"drvPath":"/nix/store/selected.drv","outputs":{"out":"/nix/store/actual"}}]"#
  let runtime := { tools.runtime with dispatch := fun _ _ => pure (.ok built), workerName := fun _ => some "original worker" }
  let .ok observed ← runtime.observeBundle work | throw (IO.userError "fixture output was not checked")
  let description := Hydra.Web.Jobsets.Publication.describe tools.store 7 work
  let config : Hydra.Web.Jobsets.Config := {
    tools := { tools with iets := "/unused", nix := fixture.directory / "missing-tool" }
    jobsets := #[]
    workers := some #[⟨"worker", "daemon", #["x86_64-linux", "aarch64-linux"], 1⟩] }
  let unavailable ← config.runtime
  let .error (.unconfirmed _) ← unavailable.observeBundle work
    | throw (IO.userError "missing requirement transport decided the request")
  let policy := fun c => IO.ofExcept (Hydra.Web.Jobsets.SharedResult.binding c)
  let current ← policy config
  let bind := fun (file : System.FilePath) => do
    discard <| Hydra.Controller.SQLiteJobsetRunRegistry.openRegistry fixture.sqlite file
    discard <| Hydra.Controller.SQLiteRealizationRegistration.openRegistration fixture.sqlite file 0 20
    discard <| Hydra.Completion.SQLite.openGuardedStore fixture.sqlite file
    pure (Hydra.Web.Jobsets.SQLiteMode.bind fixture.sqlite file)
  let checked ← bind (fixture.directory / "checked.sqlite")
  checked (.sharedResult current)
  checked (.sharedResult (← policy { config with
    workers := some #[⟨"other", "local", #["aarch64-linux", "x86_64-linux", "aarch64-linux"], 2⟩] }))
  for changed in #[{ config with workers := some #[⟨"worker", "daemon", #["aarch64-linux"], 1⟩] },
      { config with workers := none }, { config with tools := { config.tools with store := "other" } }] do
    let .error _ ← (checked (.sharedResult (← policy changed))).toBaseIO
      | throw (IO.userError "shared admission accepted a changed policy")
  checked (.sharedResult current)
  let historical ← bind database
  let old := (Lean.Json.mkObj [("directSharedEvidence", Lean.toJson (1 : Nat)),
    ("originStore", Lean.toJson tools.store), ("storeDir", Lean.toJson tools.storeDir)]).compress.toUTF8
  historical (.sharedResult old)
  let pool ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let .acquired lease ← pool.acquire first description.encode | throw (IO.userError "could not acquire observed grant")
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite database "direct evidence" 1
  let held := #[(first, lease.dispatch.assignment)]
  expect ((← authority.held) == held) "the original reservation was missing"
  withdrawal lease description.encode
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover pool first description) &&
    (← authority.held) == held) "withdrawal supplied terminal evidence or released the hold"
  let admin := fun (statement : String) => discard <| IO.Process.run {
    cmd := fixture.sqlite.toString
    args := #["-batch", "-bail", "-init", "/dev/null", "--", database.toString, statement] }
  -- The call finished. Its terminal write commits before the release transaction.
  admin "CREATE TRIGGER suppress BEFORE UPDATE OF slot_held ON hydra_reserved_evidenced_grants
         WHEN OLD.slot_held = 1 AND NEW.slot_held = 0 BEGIN SELECT RAISE(IGNORE); END;"
  let .error _ ← (Hydra.Web.Jobsets.SharedResult.complete lease tools.store 7 work observed).toBaseIO
    | throw (IO.userError "a suppressed release acknowledged completion")
  let interrupted ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let (.terminal .succeeded, some _) ← Hydra.Web.Jobsets.SharedResult.observe interrupted first description
    | throw (IO.userError "suppression erased the historical result")
  let .error _ ← (Hydra.Web.Jobsets.SharedResult.recover interrupted first description).toBaseIO
    | throw (IO.userError "a suppressed release acknowledged recovery")
  expect ((← authority.held) == held) "the failed release changed the exact charge"
  let .full ← interrupted.acquire fourth "unrelated"
    | throw (IO.userError "another operation consumed the unreleased slot")
  admin "DROP TRIGGER suppress;"
  let .error _ ← (historical (.sharedResult current)).toBaseIO
    | throw (IO.userError "an inventory-free binding authorized a new policy")
  historical (.sharedResult old)
  let reopened ← openEvidenceSQLite fixture.sqlite database "direct evidence" 1
  let (.terminal .succeeded, some result) ← Hydra.Web.Jobsets.SharedResult.observe reopened first description
    | throw (IO.userError "the exact historical result was not observed")
  expect (result.path == path && result.worker == some "original worker") "the recovered result lost historical identity"
  expect (← Hydra.Web.Jobsets.SharedResult.recover reopened first description) "the terminal receipt could not settle replay"
  expect ((← authority.held).isEmpty && !(← authority.release first lease.dispatch.assignment))
    "a recovered release left a charge or repeated a fresh change"
  expect (← Hydra.Web.Jobsets.SharedResult.recover reopened first description)
    "an already released dispatch could not replay"
  for other in #[{ description with ordinal := 8 }, { description with output := "dev" },
      { description with origin := "other" }, { description with derivationPath := "/nix/store/other.drv" }] do
    let (.terminal .succeeded, none) ← Hydra.Web.Jobsets.SharedResult.observe reopened first other
      | throw (IO.userError "crossed work lost raw status or recovered the original result")
    let .error _ ← (Hydra.Web.Jobsets.SharedResult.recover reopened first other).toBaseIO
      | throw (IO.userError "crossed work passed the replay descriptor check")
  let .terminal (.succeeded bytes) ← reopened.read first | throw (IO.userError "missing original evidence")
  -- A replacement has the same pool name, grant and assignment. The old
  -- handle must recheck its lineage inside the settlement transaction.
  let rivalFile := fixture.directory / "rival.sqlite"
  let rival ← openEvidenceSQLite fixture.sqlite rivalFile "direct evidence" 1
  let .acquired rivalLease ← rival.acquire first description.encode
    | throw (IO.userError "the independent ledger did not issue a grant")
  expect (rivalLease.dispatch == lease.dispatch) "the rival dispatch must match exactly"
  let original := fixture.directory / "original.sqlite"
  IO.FS.rename database original
  IO.FS.rename rivalFile database
  try
    let .error _ ← (authority.release first lease.dispatch.assignment).toBaseIO
      | throw (IO.userError "a stale handle released the replacement ledger's charge")
  finally
    IO.FS.rename database rivalFile
    IO.FS.rename original database
  let otherStore ← ReservedSQLite.openEvidenceStore fixture.sqlite rivalFile "direct evidence" 1
  expect ((← otherStore.held) == held) "the replacement ledger lost its independent hold"
  let (.pending, none) ← Hydra.Web.Jobsets.SharedResult.observe rival first description
    | throw (IO.userError "a matching dispatch inherited the original receipt")
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover rival first description))
    "a competing history recovered without its own terminal decision"
  -- The low-level decision writer can copy bytes under a coincident grant.
  -- The receipt itself does not authenticate the ledger that produced it.
  let .committed ← otherStore.resolve first 0 rivalLease.dispatch.assignment (.succeeded bytes)
    | throw (IO.userError "could not inject the copied receipt through the low-level port")
  let (.terminal .succeeded, some copied) ← Hydra.Web.Jobsets.SharedResult.observe rival first description
    | throw (IO.userError "expected the same binding under the independent history")
  expect (copied.path == result.path && copied.worker == result.worker)
    "a coincident binding failed to reproduce the historical display"
  let next : Key := ⟨first.request, first.generation + 1⟩
  let .acquired other ← reopened.acquire next description.encode | throw (IO.userError "could not acquire next generation")
  expect (!(← authority.release first lease.dispatch.assignment) &&
    (← authority.held) == #[(next, other.dispatch.assignment)])
    "replaying the prior settlement changed the new generation"
  expect (← other.complete (.succeeded bytes)) "fixture could not substitute an original receipt using the low-level port"
  let (status, foreign) ← Hydra.Web.Jobsets.SharedResult.observe reopened next description
  expect (status == .terminal .succeeded && foreign.isNone) "another generation acquired the original path and worker"
  expect (!(← Hydra.Web.Jobsets.SharedResult.recover reopened next description)) "a foreign receipt justified release"

  let legacy := fixture.directory / "legacy-shared.sqlite"
  let mode ← bind legacy
  mode .shared
  let .error _ ← (mode (.sharedResult current)).toBaseIO
    | throw (IO.userError "an old status-only registry accepted reinterpretation")
  mode .shared

-- The SQLite wrapper replaces the database after pool setup and before
-- launch activation. Both histories have the same pool name and quota.
private def replaced (sqlite wrapper directory : System.FilePath) (evidence : Bool) : IO Unit := do
  let live := directory / "live"
  let other := directory / "replacement"
  if evidence then
    discard <| ReservedSQLite.openEvidenceStore sqlite other "fixture" 1
    let .error _ ← (openEvidenceSQLite wrapper live "fixture" 1).toBaseIO
      | throw (IO.userError "the evidence pool accepted a different launch ledger")
  else
    discard <| ReservedSQLite.openStore sqlite other "fixture" 1
    let .error _ ← (openSQLite wrapper live "fixture" 1).toBaseIO
      | throw (IO.userError "the status pool accepted a different launch ledger")
  expect ((← (directory / "original").pathExists) && !(← other.pathExists))
    "the SQLite fixture missed the database replacement"
  let enabled := if evidence then Hydra.Agent.Recovery.isEvidenceEnabledSQLite
    else Hydra.Agent.Recovery.isEnabledSQLite
  expect (!(← enabled sqlite live)) "the replacement ledger activated launch tracking"

-- The original held claim and both generations survive every reopen.
-- Run each order of Begin and prevention, including a lost producer reply.
private def Fixture.offered (fixture : Fixture) (producer : Bool)
    (wrapper? : Option System.FilePath := none) : IO Unit := do
  IO.FS.createDir fixture.directory
  let db := fixture.directory / "group.sqlite"
  IO.FS.writeFile (fixture.directory / "history") (← historySQLite fixture.sqlite db "closed" 1)
  let scope ← fixture.terms
  let attempt := scope.attempt
  let authority ← ReservedSQLite.openEvidenceStore fixture.sqlite db "closed" 1
  let starts ← IO.mkRef (0 : Nat)
  let openGuarded := fun (executor : Executor Ended) => do
    let permit := {policy scope with preventOffered := fun requested => decide (requested = scope)}
    let some service ← openControllerSQLite fixture.sqlite db "closed" 1 permit executor scope .registrar
      | throw (IO.userError "guarded admission refused")
    return service
  let gate ← openGuarded offline
  let ordinary ← fixture.openService scope offline
  let group ← openGroupSQLite fixture.sqlite db "closed" 1 latest scope.call.request.descriptor
    (scope.members.map (·, scope.call)) (some scope.history)
  let some stale ← group.prepare | throw (IO.userError "missing tentative grant")
  let held := do return (← authority.held) == #[(latest, 0)]
  expect (!(← gate.prevent attempt) && (← gate.offer) && !(← gate.offer) &&
    (← ordinary.handoff) == some .offered && (← stale.issue).isNone)
    "offer lost exclusivity or the tentative grant was preventable"
  let trap ← fixture.openService scope {offline with
    inspect := fun _ => throw (IO.userError "inspected a never-started attempt")}
  trap.advance
  expect (!(← group.recoverCompleted fun _ _ => pure (some .failed)) &&
    (← gate.withdrawHeld scope .left second attempt) == some [(third, "out")] &&
    !(← gate.prevent attempt) && (← held)) "sibling lost its hold"
  let receipt := (second, "out")
  expect ((← gate.request ⟨scope, .receiver, .acknowledge second "out" second⟩) &&
    (← ordinary.subscribers) == ([(third, "out")], [receipt]))
    "a receipt discharged a sibling with the same occurrence"
  for other in [{attempt with history := "different"}, {attempt with key := second},
      {attempt with dispatch := {attempt.dispatch with assignment := 1}}] do
    expect (!(← gate.prevent other) && !(← gate.beginOffered other)) "another attempt won"
  let withdrawLast := do
    expect ((← ordinary.withdrawHeld scope .right third attempt) == some [])
      "last withdrawal failed"
  let issuer ← openGuarded {offline with start := fun actual => do
    -- The winner can delay physical execution past the last withdrawal.
    if wrapper?.isNone then withdrawLast
    expect (actual == attempt && (← ordinary.handoff) == some .begun &&
      !(← gate.prevent attempt) && !(← gate.recoverPrevented) && (← held))
      "prevented an admitted producer"
    starts.modify (· + 1)
    throw (IO.userError "lost producer reply")}
  let compete := do
    if producer then
      let .error (.userError "lost producer reply") ← (issuer.beginOffered attempt).toBaseIO
        | throw (IO.userError "missing lost producer reply")
    else if wrapper?.isSome then
      withdrawLast
    else
      expect (← gate.request ⟨scope, .receiver, .acknowledge third "out" third⟩)
        "last receipt failed"
  if let some wrapper := wrapper? then
    -- Pause Begin with a live reason. Change only the withdrawal list or
    -- only the handoff. Either edit must invalidate the old comparison.
    let some staleBegin ← openControllerSQLite wrapper db "closed" 1 (policy scope) offline scope .registrar
      | throw (IO.userError "stale controller refused")
    let task ← IO.asTask (prio := .dedicated) (staleBegin.beginOffered attempt)
    let some parent := fixture.directory.parent | throw (IO.userError "missing race directory")
    try
      ({fixture with directory := parent} : Fixture).waitFor "paused" 600
      compete
    finally
      IO.FS.writeFile (parent / "resume") "resume"
    let .ok false ← IO.wait task | throw (IO.userError "a delayed Begin used a stale snapshot")
    if producer then withdrawLast
  else
    compete
  let paid := if !producer && wrapper?.isNone then (third, "out") :: [receipt] else [receipt]
  expect ((← ordinary.subscribers) == ([], paid)) "unexpected reasons or receipts"
  unless producer do
    expect (!(← ordinary.beginOffered attempt) && !(← issuer.beginOffered attempt) &&
      !(← ordinary.prevent attempt) && !(← gate.recoverPrevented) &&
      (← gate.handoff) == some .offered && (← ordinary.result) == .pending && (← held))
      "empty demand launched, prevented or settled the offer without authority"
    -- Lose the successful prevention response. The winner remains observable.
    discard <| gate.prevent attempt
  let replacement ← openGuarded offline
  expect (!(← issuer.beginOffered attempt) && !(← replacement.prevent attempt) &&
    (← replacement.handoff) == some (if producer then .begun else .prevented) &&
    (← replacement.result) == .pending && (← held) &&
    (← starts.get) == (if producer then 1 else 0)) "winner lost on reopen or premature settlement"
  ordinary.advance
  if producer then
    let observe := fun quiet => fixture.openService scope {offline with
      inspect := fun _ => pure (some (attempt, quiet, "done"))}
    expect (!(← replacement.recoverPrevented) && !(← (← observe false).reconcile) && (← held) &&
      (← (← observe true).reconcile) && (← ordinary.result) == .terminal (.succeeded "done".toUTF8))
      "producer settlement lacked evidence or was overwritten"
  else
    trap.advance
    discard <| SQLiteHistory.query fixture.sqlite db "
      CREATE TRIGGER suppress BEFORE UPDATE OF slot_held ON hydra_reserved_evidenced_grants
      WHEN OLD.slot_held = 1 AND NEW.slot_held = 0 BEGIN SELECT RAISE(IGNORE); END;"
    let .error _ ← replacement.recoverPrevented.toBaseIO
      | throw (IO.userError "suppressed release acknowledged")
    expect ((← ordinary.result) == .terminal .cancelled && (← held)) "missed terminal hold"
    discard <| SQLiteHistory.query fixture.sqlite db "DROP TRIGGER suppress;"
    expect (← (← fixture.openService scope offline).recoverPrevented) "release replay failed"
  let finished ← openGuarded offline
  expect ((← finished.handoff) == some (if producer then .begun else .prevented) &&
    !(← finished.beginOffered attempt) && !(← finished.prevent attempt) &&
    (← finished.subscribers) == ([], paid) && (← authority.held).isEmpty)
    "terminal reopen lost provenance, receipt or release"

def main (args : List String) : IO Unit := do
  if let ["issue-race", order, sqlite, wrapper, directory] := args then
    let fixture : Fixture := ⟨"", "", sqlite, directory⟩
    if order == "sealed" || order == "rollback" then
      fixture.cancelRace wrapper (order == "rollback")
      if order == "sealed" then
        for producer in [false, true] do
          IO.FS.removeFile (fixture.directory / "paused")
          IO.FS.removeFile (fixture.directory / "resume")
          let sub := if producer then "duplicate" else "delayed"
          {fixture with directory := fixture.directory / sub}.offered producer (some wrapper)
      return
    unless order == "withdrawn" || order == "issued" do throw (IO.userError "invalid race order")
    return ← fixture.issueRace wrapper (order == "issued")
  if let ["replace", kind, sqlite, wrapper, directory] := args then
    match kind with
    | "status" => return ← replaced sqlite wrapper directory false
    | "evidence" => return ← replaced sqlite wrapper directory true
    | _ => throw (IO.userError "expected status or evidence")
  let [mode, lean, file, sqlite, directory] := args
    | throw (IO.userError "expected mode, pinned Lean, this file, pinned SQLite, and a scratch directory")
  let fixture : Fixture := ⟨lean, file, sqlite, directory⟩
  if mode == "exercise" || mode == "offered" then
    for producer in [false, true] do
      let sub := if producer then "begun" else "prevented"
      {fixture with directory := fixture.directory / sub}.offered producer
    if mode == "offered" then return
  if mode == "exercise" then
    fixture.exercise
    fixture.cancelBuild
    fixture.sharedBuild false
    let last := {fixture with directory := fixture.directory / "last"}
    IO.FS.createDir last.directory
    last.lastHeld
    let active := {fixture with directory := fixture.directory / "active"}
    IO.FS.createDir active.directory
    return ← active.sharedBuild true
  if mode == "recover-last" then return ← fixture.recoverLast
  if mode == "active-withdraw" then return ← fixture.activeWithdrawal
  if ["withdraw", "first-receipt", "second-receipt", "receipts"].contains mode then
    return ← fixture.subscriberStep mode
  if mode == "exact-history" then return ← fixture.exactHistory
  let pool ← fixture.pool
  match mode with
  | "hold" =>
    let .acquired lease ← pool.acquire first "first admitted realization"
      | throw (IO.userError "first worker did not get the slot")
    IO.FS.writeFile (fixture.directory / "acquired") "acquired"
    fixture.waitFor "finish"
    expect (← lease.complete .succeeded) "first worker did not settle"
  | "compete" =>
    let .alreadyAccounted ← pool.acquire first "first admitted realization"
      | throw (IO.userError "replaying a granted operation returned a second launch permit")
    let .error _ ← (pool.acquire first "different retained work").toBaseIO
      | throw (IO.userError "the same operation accepted a different grant description")
    let .full ← pool.acquire second "second admitted realization"
      | throw (IO.userError "two independent controllers acquired the one quota slot")
    let .error _ ← (openSQLite fixture.sqlite (fixture.directory / "gateway.sqlite") "realization" 2).toBaseIO
      | throw (IO.userError "another controller increased the configured quota")
  | "after-release" =>
    expect ((← pool.read first) == .terminal .succeeded) "cold read lost the guarded decision"
    let .alreadyAccounted ← pool.acquire first "first admitted realization"
      | throw (IO.userError "completed work acquired another launch permission")
    let .acquired lease ← pool.acquire second "second admitted realization"
      | throw (IO.userError "a settled call did not release capacity to another controller")
    expect (← lease.complete .succeeded) "second worker did not settle"
  | "lose-observation" =>
    let .acquired _ ← pool.acquire third "unconfirmed realization request"
      | throw (IO.userError "the simulated uncertain request did not obtain capacity")
  | "after-restart" =>
    let .alreadyAccounted ← pool.acquire third "unconfirmed realization request"
      | throw (IO.userError "restarting repeated the uncertain realization's launch permit")
    expect ((← pool.read third) == .pending) "no terminal decision was observed"
    let .full ← pool.acquire fourth "other realization"
      | throw (IO.userError "restarting released the uncertain realization's capacity")
  | _ => throw (IO.userError "unknown shared realization fixture mode")
