import HydraNixExecution.NativeResult
import HydraQueueSQLite.BuildIngress
import Std.Sync.Mutex
import HydraQueueSQLite.DurableQueue
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraQueueSQLite.NamedRealizationConsumer
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraQueueSQLiteLaws.NamedRealizationConsumer

/-! Two reservation histories grant the identical proposal. Neither a
worker command nor local settlement may cross histories. A second consumer
can recover an obsolete unused hold without the original worker. -/

open Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Controller.NamedRealizationConsumer
open Lean (Json toJson)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String

private def expect (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def refuse (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "mixed worker authority accepted")

private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]

private def prepare (sqlite db : System.FilePath) (call : Call) :
    IO (ResourceReservation.Store × Recovery.Journal UInt64 UInt64 String × Identity) := do
  discard <| SQLiteHistory.query sqlite db "
    CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
    INSERT INTO hydra_queue_registration_binding VALUES(1);
    CREATE TABLE hydra_queue_capacity_mode(mode TEXT);
    INSERT INTO hydra_queue_capacity_mode VALUES('named');" (create := true)
  let store ← ResourceReservedSQLite.openStore sqlite db "fixture" limits
  let launches ← Recovery.openNamedSQLite sqlite db store.authority.lineage
  ReservationScope.openNamedSQLite sqlite db
  let (history, some scope) ← ReservationScope.observeSQLite sqlite db .named
    | throw (IO.userError "missing worker scope")
  store.authority.reserve call.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
    | throw (IO.userError "missing fixture grant")
  return (store, launches, ⟨"hydra_resource_reserved", history, scope⟩)

private def run (cmd : String) (args : Array String) : IO Unit := do
  let result ← IO.Process.output { cmd, args }
  unless result.exitCode == 0 do throw (IO.userError result.stderr)

private def enrollment (inner : String) : ByteArray :=
  let offer := Json.mkObj [("id", toJson "one"), ("worker", toJson "builder"),
    ("operation", toJson "8"), ("claimant", toJson "4"), ("descriptor", toJson inner),
    ("demand", toJson (#[⟨"cpu", 1⟩] : Array ResourceReservation.Charge))]
  (Json.mkObj [("placements", toJson #[offer])]).compress.toUTF8

-- The two scopes register identical selected work on different attempts.
-- Named admission has no subscriber withdrawal. Inject a terminal decision
-- on one key at the authority and observe a real held sweep over both.
private def scopedCancellation (sql dir : System.FilePath) (inner outer : String) : IO Unit := do
  let source := dir / "registrations"
  let db := dir / "scoped"
  let config := dir / "scoped.json"
  let routes := #[Json.mkObj [("claimant", toJson "4"), ("host", toJson "127.0.0.1"), ("port", toJson 1)]]
  let fields := Json.mkObj [("sqlite", toJson sql), ("registrations", toJson source),
    ("ledger", toJson db), ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
    ("evaluationScopes", .arr #[]), ("realizationWorkers", toJson routes)]
  let registry ← SQLiteJobsetRunRegistry.openRegistry sql source
  let jobs ← SQLiteRealizationRegistration.openRegistration sql source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let register := fun (scope : String) => do
    let submit := registry.ensure scope.toUTF8 "same".toUTF8 ByteArray.empty ByteArray.empty
    let .accepted run ← submit | throw (IO.userError "missing scoped trigger")
    let .replayed retry ← submit | throw (IO.userError "same trigger was not replayed")
    expect (retry.attempt == run.attempt) "trigger retry changed attempt"
    let .registered key ← jobs.ensure ⟨⟨run.attempt, ["job"], "out"⟩, 0, enrollment inner⟩
      | throw (IO.userError "missing scoped realization")
    return (run.attempt, key)
  let (first, stale) ← register "left"
  let (second, live) ← register "right"
  expect (first != second && stale != live) "independent scopes aliased"
  IO.FS.writeFile config fields.compress
  discard <| DurableQueue.runFile config true
  let store ← ResourceReservedSQLite.openStore sql db "fixture" limits
  let authority := store.authority
  let some d ← authority.dispatch live | throw (IO.userError "missing sibling grant")
  let checkPair := do
    let held ← authority.held
    expect (d.operation == 8 && d.claimant == 4 && d.assignment == 0 && d.descriptor == outer &&
      (← authority.dispatch stale) == some d && (← authority.dispatch live) == some d &&
      held.size == 2 && held.contains (stale, 0) && held.contains (live, 0) &&
      (← store.capacity).map (·.held) == #[2]) "expected two identical, separately charged grants"
  checkPair
  let row := Json.mkObj [("request", toJson (toString stale.request)),
    ("generation", toJson (toString stale.generation)), ("operation", toJson "8"),
    ("claimant", toJson "4"), ("descriptor", toJson outer)]
  IO.FS.writeFile config (fields.setObjVal! "withdrawals" (toJson #[row])).compress
  let .error cause ← (DurableQueue.runFile config true).toBaseIO
    | throw (IO.userError "named queue consumed a unit-mode withdrawal")
  expect (cause.toString.contains "without unit slots or retirement policy") "wrong policy refusal"
  checkPair
  IO.FS.writeFile config fields.compress
  let scope ← ReservationScope.readNamedSQLite sql db
  let journal ← Recovery.openNamedSQLite sql db authority.lineage (some scope)
  let .acquired ← journal.claim live d | throw (IO.userError "missing sibling claim")
  let .committed ← authority.resolve stale 4 0 .cancelled | throw (IO.userError "missing cancellation")
  expect ((← store.capacity).map (·.held) == #[2]) "logical cancellation freed a charge"
  let commands ← Std.Mutex.new (#[] : Array (String × Control.DispatchHandle × Control.Command))
  let worker : WorkerDispatch.ScopedTransport := ⟨fun pin handle command => do
    commands.atomically (modify (·.push (pin, handle, command)))
    unless pin == scope && handle == ⟨live, d⟩ do return .error .scopeRejected
    match command with
    | .bind => return .ok (.binding .bound)
    | .observe => return .ok (.observation (some ⟨.active, some (.error ())⟩))
    | _ => return .error .scopeRejected⟩
  let sweep := runFile config DurableQueue.firstRealization DurableQueue.lastRealization true (fun _ => worker)
  let .error failure ← sweep.toBaseIO | throw (IO.userError "local failure yielded a clean sweep")
  expect (failure.toString.contains "realization pass had unavailable observations" &&
    (← commands.atomically get) == #[(scope, ⟨live, d⟩, .bind), (scope, ⟨live, d⟩, .observe)]) "unexpected worker command or sweep result"
  let .retiredUnused ← journal.read stale d | throw (IO.userError "missing unused tombstone")
  let .refused ← journal.claim stale d | throw (IO.userError "cancelled launch claimed")
  let .claimed ← journal.read live d | throw (IO.userError "sibling launch changed")
  let .pending ← authority.read live | throw (IO.userError "local failure resolved sibling")
  let some pin := authority.lineage | throw (IO.userError "missing lineage")
  let again ← Recovery.settleUnusedNamedSQLite sql db pin scope stale d
  expect (!again && (← authority.read stale) == .terminal .cancelled &&
    (← authority.dispatch live) == some d && (← authority.held) == #[(live, 0)] &&
    (← store.capacity).map (·.held) == #[1]) "unused settlement or local failure crossed keys"

-- Two approved policy labels authorize the same placement. A replacement
-- removes both approvals. The registry remembers which label was selected,
-- while the named consumer only compares the retained output restriction.
private def policyReplay (sql dir : System.FilePath) (known : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let source := dir / "registrations"
  let db := dir / "ledger"
  let config := dir / "queue.json"
  let route := Json.mkObj [("claimant", toJson "4"), ("host", toJson "127.0.0.1"), ("port", toJson 1)]
  let queue := Json.mkObj [("sqlite", toJson sql), ("registrations", toJson source),
    ("ledger", toJson db), ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
    ("evaluationScopes", .arr #[]), ("realizationWorkers", toJson #[route])]
  IO.FS.writeFile config queue.compress
  discard <| SQLiteJobsetRunRegistry.openRegistry sql source
  discard <| SQLiteRealizationRegistration.openRegistration sql source
    DurableQueue.firstRealization DurableQueue.lastRealization
  discard <| DurableQueue.runFile config true
  let (history, some scope) ← ReservationScope.observeSQLite sql db .named
    | throw (IO.userError "missing caller scope")
  let digest := String.ofList (List.replicate 64 'a')
  let basePath := "/nix/store/" ++ String.ofList (List.replicate 32 '0')
  let output := basePath ++ "-demo"
  let normal : BuildIngress.Build := ⟨"source", digest, "/nix/store", output ++ ".drv", "out",
    if known then some output else none, "normal", none⟩
  let alternate := {normal with policy := "alternate"}
  let first : BuildIngress.Identity := ⟨⟨"ci", history, scope⟩, "first"⟩
  let second := {first with token := "second"}
  let target := fun (build : BuildIngress.Build) =>
    let offer := Json.mkObj [("id", toJson "one"), ("worker", toJson "builder"),
      ("operation", toJson "8"), ("claimant", toJson "4"), ("profile", toJson "profile"),
      ("targetStore", toJson "local"),
      ("demand", toJson (#[⟨"cpu", 1⟩] : Array ResourceReservation.Charge))]
    let spec := Json.mkObj [("source", toJson build.source), ("inputManifestSha256", toJson digest),
      ("storeDir", toJson build.storeDir), ("derivationPath", toJson build.derivationPath),
      ("outputName", toJson build.outputName), ("policy", toJson build.policy)]
    let spec := build.expectedPath.elim spec fun path => spec.setObjVal! "expectedPath" (toJson path)
    Json.mkObj [("build", spec), ("originStore", toJson "local"), ("placements", toJson #[offer])]
  let openAt := fun (allowed : Array Json) => BuildIngress.SQLite.openService <| Json.mkObj [
    ("authority", toJson "ci"), ("history", toJson history), ("scope", toJson scope),
    ("queue", queue), ("targets", toJson allowed)]
  let (_, service) ← openAt #[target normal, target alternate]
  let .registered a ← service.submit first normal | throw (IO.userError "first policy refused")
  let .registered b ← service.submit second alternate | throw (IO.userError "second policy refused")
  expect (a != b) "distinct requests aliased"
  let (_, retry) ← openAt #[]
  expect ((← retry.submit first normal) == .registered a && (← retry.submit second alternate) == .registered b &&
    (← retry.submit first alternate) == .conflict && (← retry.submit second normal) == .conflict &&
    (← retry.submit {first with token := "fresh"} normal) == .rejected)
    "policy changed or missing target was admitted"
  discard <| DurableQueue.runFile config true
  let store ← ResourceReservedSQLite.openStore sql db "fixture" limits
  let some dispatch ← store.authority.dispatch a | throw (IO.userError "missing grant")
  expect ((← store.authority.dispatch b) == some dispatch) "policy altered the launch descriptor"
  let (_, selected) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret dispatch.descriptor)
  expect (selected.derivationPath == normal.derivationPath && selected.outputName == normal.outputName &&
    selected.outputPath == normal.expectedPath) "grant changed the selected work"
  let check := do
    for (id, key, build) in [(first, a, normal), (second, b, alternate)] do
      let .registered found saved .pending (some grant) ← retry.observe id (some key)
        | throw (IO.userError "missing original pending work")
      expect (found == key && saved == build && grant.operation == dispatch.operation &&
        grant.assignment == dispatch.assignment && grant.chargeHeld) "changed policy, grant or charge"
  check
  let test := fun (localReply : Option (Except Unit Control.Evidence)) (proposed : Option Control.Evidence) => do
    let commands ← Std.Mutex.new (#[] : Array (Control.DispatchHandle × Control.Command))
    let worker : WorkerDispatch.ScopedTransport := ⟨fun pin handle command => do
      unless pin == scope && handle.dispatch == dispatch && (handle.key == a || handle.key == b) do
        return .error .scopeRejected
      commands.atomically (modify (·.push (handle, command)))
      match command with
      | .bind => return .ok (.binding .bound)
      | .observe => return .ok (.observation (some ⟨.active, localReply⟩))
      | .complete _ => return .ok (.completion .abstained)
      | _ => return .error .scopeRejected⟩
    let result ← (runFile config DurableQueue.firstRealization DurableQueue.lastRealization true
      (fun _ => worker)).toBaseIO
    match result with
    | .ok _ => expect localReply.isNone "nonterminal local reply reported as settled"
    | .error err =>
      expect (localReply.isSome && err.toString.contains "unavailable observations")
        s!"unexpected named sweep failure: {err}"
    let sent ← commands.atomically get
    for key in [a, b] do
      let expected : Array Control.Command := #[.bind, .observe] ++
        (proposed.map fun e => #[(.complete e : Control.Command)]).getD #[]
      expect ((sent.filter (·.1.key == key)).map Prod.snd == expected)
        "wrong completion command, evidence or replayed start"
    check
  -- Parse synthetic native reports separately from the scripted route.
  -- A deferred declaration still requires a reported binding for out.
  let some base := (System.FilePath.mk normal.derivationPath).fileName
    | throw (IO.userError "missing derivation name")
  let doc : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[(base, ⟨"x86_64-linux", #[("out", .deferred), ("dev", .deferred)], #[], #[]⟩)]⟩
  let parse := fun (name path : String) => Hydra.Store.Realization.observeBuild
    ⟨"nix-store", "local"⟩ normal.storeDir doc normal.derivationPath
    (Json.arr #[Json.mkObj [("drvPath", toJson normal.derivationPath),
      ("outputs", Json.mkObj [(name, toJson path)])]]).compress
  let .error _ := parse "undeclared" output | throw (IO.userError "accepted an undeclared output")
  let sibling ← IO.ofExcept (parse "dev" output)
  expect (sibling.selectOutput? "out").isNone "missing output was treated as deferred"
  let read := fun (path : String) => do
    let reported ← IO.ofExcept (parse "out" path)
    let some (_, chosen) := reported.selectOutput? "out" | throw (IO.userError "missing selection")
    let some evidence := NativeResult.evidenceOf chosen | throw (IO.userError "missing native evidence")
    return evidence
  let e ← read output
  let other ← read (output ++ "-other")
  test none none
  test (some (.error ())) none
  test (some (.ok {e with outputName := "dev"})) none
  test (some (.ok {e with derivationPath := basePath ++ "-other.drv"})) none
  test (some (.ok other)) (if known then none else some other)
  test (some (.ok e)) (some e)

-- Add a new accepted trigger and its realization during every round.
-- The transport answers every other pass, including on the stuck cursor.
private def passage (sql dir : System.FilePath) (inner outer : String) (stuck : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let source := dir / "registrations"
  let db := dir / "ledger"
  let config := dir / "queue.json"
  let capacity : Array ResourceReservation.Limit := #[⟨"cpu", 7⟩]
  let route := Json.mkObj [("claimant", toJson "4"), ("host", toJson "127.0.0.1"), ("port", toJson 1)]
  IO.FS.writeFile config (Json.mkObj [("sqlite", toJson sql), ("registrations", toJson source),
    ("ledger", toJson db), ("pool", toJson "fixture"), ("resourceLimits", toJson capacity),
    ("evaluationScopes", .arr #[]), ("realizationBatch", toJson 1),
    ("realizationWorkers", toJson #[route])]).compress
  let registry ← SQLiteJobsetRunRegistry.openRegistry sql source
  let jobs ← SQLiteRealizationRegistration.openRegistration sql source
    DurableQueue.firstRealization DurableQueue.lastRealization
  let append := fun (name : String) => do
    let submit := registry.ensure "ci".toUTF8 name.toUTF8 ByteArray.empty ByteArray.empty
    let .accepted run ← submit | throw (IO.userError "missing fresh trigger")
    let .registered key ← jobs.ensure ⟨⟨run.attempt, ["job"], "out"⟩, 0, enrollment inner⟩
      | throw (IO.userError "missing fresh realization")
    discard <| DurableQueue.runFile config true
    return key
  let a ← append "a"
  let b ← append "b"
  let store ← ResourceReservedSQLite.openStore sql db "fixture" capacity
  let some lineage := store.authority.lineage | throw (IO.userError "missing lineage")
  let scope ← ReservationScope.readNamedSQLite sql db
  let cursor ← DurableQueue.SQLiteCursor.openRealizationSweep sql db #[4] lineage
  let initial ← cursor
  expect initial.after.isNone "unexpected initial marker"
  let dispatch : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨8, 4, 0, outer⟩
  let journal ← Recovery.openNamedSQLite sql db (some lineage) (some scope)
  let .acquired ← journal.claim a dispatch | throw (IO.userError "missing claim for A")
  let evidence : Control.Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/demo"⟩
  let report ← IO.mkRef (none : Option Control.Evidence)
  let commands ← Std.Mutex.new (#[] : Array (String × Control.DispatchHandle × Control.Command))
  let marker := fun (row cut : Key) => (Json.mkObj [
    ("after", toJson s!"{row.request}:{row.generation}:8"), ("through", toJson cut.request)]).compress
  let passes ← IO.mkRef 0
  let contacts ← IO.mkRef (#[] : Array Key)
  let visit := fun (row cut : Key) => do
    let ready := (← passes.get) % 2 == 1
    passes.modify (· + 1)
    commands.atomically (modify fun _ => #[])
    let expected : Control.DispatchHandle := ⟨row, dispatch⟩
    let available ← report.get
    let worker : WorkerDispatch.ScopedTransport := ⟨fun pin handle command => do
      commands.atomically (modify (·.push (pin, handle, command)))
      unless pin == scope && handle == expected do return .error .scopeRejected
      match command with
      | .bind => return .ok (.binding .bound)
      | .observe =>
        if !ready then return .error (.unobserved (IO.userError "fixture unavailable"))
        let result := if handle.key == a then available.map Except.ok else none
        return .ok (.observation (some ⟨.active, result⟩))
      | .complete proof =>
        unless handle.key == a && available == some proof do return .error .scopeRejected
        let .ok .committed ← (store.authority.resolve handle.key handle.dispatch.claimant
            handle.dispatch.assignment .succeeded).toBaseIO | return .error .scopeRejected
        return .ok (.completion (.decided .committed))
      | .revoke | .confirmQuiescence => return .ok (.phase (some .active))
      | _ => return .error .scopeRejected⟩
    let result ← (runFile config DurableQueue.firstRealization DurableQueue.lastRealization true
      (fun _ => worker)).toBaseIO
    match result with
    | .ok () =>
      expect ready "missing simulated observation failure"
      contacts.modify (·.push row)
    | .error cause =>
      expect (!ready && cause.toString.contains "realization pass had unavailable observations")
        s!"unexpected pass failure: {cause}"
    let sequence : Array Control.Command :=
      if row == a && ready && available.isSome then
        #[.bind, .observe, .complete evidence, .bind, .revoke, .confirmQuiescence]
      else #[.bind, .observe]
    expect ((← commands.atomically get) == sequence.map fun command => (scope, expected, command))
      s!"wrong held visit at {row.request}"
    let saved := if stuck then marker a b else marker row cut
    expect ((← cursor).after == some saved) "unexpected cursor anchor or cut"
  visit a b
  expect (!(← initial.advance (marker b b)) && (← cursor).after == some (marker a b))
    "stale cursor revision moved the marker"
  if stuck then
    -- Inject a missing winner. The update reports a lost comparison but
    -- no other consumer advances the saved revision.
    discard <| SQLiteHistory.query sql db s!"
      CREATE TRIGGER suppress BEFORE UPDATE ON hydra_queue_window_cursor
      WHEN CAST(OLD.anchor AS TEXT) = '{marker a b}'
      BEGIN SELECT RAISE(IGNORE); END;"
  let c ← append "c"
  visit b b
  let turn := fun row cut => visit (if stuck then b else row) cut
  turn a c
  let d ← append "d"
  turn b c
  turn c c
  turn a d
  let e ← append "e"
  turn b d
  turn c d
  turn d d
  expect ((← contacts.get) == (if stuck then #[b, b, b, b] else #[b, b, a, c]))
    "unexpected successful observations"
  let held ← store.authority.held
  expect (a.request < b.request && b.request < c.request && c.request < d.request &&
    d.request < e.request && held.size == 5 && (← store.capacity).map (·.held) == #[5])
    "lost arrival or capacity"
  for key in [a, b, c, d, e] do
    expect (held.contains (key, 0) && (← store.authority.dispatch key) == some dispatch)
      "a poll changed a grant or its hold"

  -- The fourth round freezes at F. After the active observation at
  -- turn ten, A's result stays available and G joins the next round.
  let f ← append "f"
  turn a f
  report.set (some evidence)
  let g ← append "g"
  for key in [b, c, d, e, f] do turn key f
  expect ((← store.authority.dispatch a) == some dispatch)
    "a report without a visit resolved A"
  turn a g
  let checkDecision := do
    let expected := if stuck then some dispatch else none
    expect ((← store.authority.dispatch a) == expected && (← store.authority.read a) ==
      (if stuck then .pending else .terminal .succeeded) &&
      (← journal.read a dispatch) == .claimed) "unexpected decision or retirement on A"
  checkDecision
  let h ← append "h"
  turn b g
  turn c g
  checkDecision
  let finalHolds ← store.authority.held
  expect (e.request < f.request && f.request < g.request && g.request < h.request &&
    (← store.authority.dispatch h).isNone && finalHolds.size == 7 &&
    finalHolds.contains (a, 0) && (← store.capacity).map (·.held) == #[7])
    "the active worker did not retain its charge"
  for key in [b, c, d, e, f, g] do
    expect (finalHolds.contains (key, 0) && (← store.authority.dispatch key) == some dispatch)
      "A's report changed a sibling or later grant"

-- A real SQLite sweep with a controlled worker. Both false acknowledgements
-- are deliberate. The consumer rereads dispatch after completion, but a
-- positive retirement answer alone cannot establish the physical release.
private inductive Response where
  | lostStart | lostComplete | falseCommit | active | absent | falseSettlement | release
  deriving BEq, Repr

private def retirement (sql dir : System.FilePath) (outer : String) (interrupted : Bool) : IO Unit := do
  let db := dir / (if interrupted then "interrupted" else "retirement")
  let cfg := dir / "retirement.json"
  let call : Call := ⟨⟨1, 1⟩, 8, ⟨4, none, outer⟩⟩
  let (_, _, id) ← prepare sql db call
  let handle : Control.DispatchHandle := ⟨call.key, ⟨8, 4, 0, outer⟩⟩
  IO.FS.writeFile cfg (Json.mkObj [("sqlite", toJson sql.toString), ("ledger", toJson db.toString),
    ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
    ("realizationWorkers", toJson #[Json.mkObj [("claimant", toJson "4"),
      ("host", toJson "127.0.0.1"), ("port", toJson 1)]])]).compress
  let evidence : Control.Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/demo"⟩
  let check := fun (mode : Response) (expected : Array Control.Command) => do
    let store ← ResourceReservedSQLite.openStore sql db "fixture" limits
    let journal ← Recovery.openNamedSQLite sql db store.authority.lineage (some id.scope)
    let some (.recorded (.granted 0)) ← store.authority.lookupGrantReceipt call.key call.operation call.request
      | throw (IO.userError "lost historical grant")
    if mode != .lostStart then
      let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
        | throw (IO.userError "changed grant on replay")
    expect (origin store.authority.lineage == some (id.domain, id.history) &&
      (← store.capacity).map (·.held) == #[1]) "grant replay changed reservation"
    if mode == .falseCommit then
      let .acquired ← journal.claim call.key handle.dispatch | throw (IO.userError "missing claim")
    let seen ← Std.Mutex.new (#[] : Array Control.Command)
    let worker : WorkerDispatch.ScopedTransport := ⟨fun scope h cmd => do
      unless scope == id.scope && h == handle do return .error .scopeRejected
      seen.atomically (modify (·.push cmd))
      match cmd with
      | .bind => return .ok (.binding .bound)
      | .observe =>
        match ← (journal.read h.key h.dispatch).toBaseIO with
        | .ok .unrecorded => return .ok (.observation (some ⟨.pending, none⟩))
        | .ok .claimed => return .ok (.observation (some ⟨.active, some (.ok evidence)⟩))
        | _ => return .error .scopeRejected
      | .start =>
        let .ok .acquired ← (journal.claim h.key h.dispatch).toBaseIO | return .error .scopeRejected
        return .error (.unobserved (IO.userError "lost Start reply"))
      | .complete _ =>
        unless mode == .falseCommit do
          let .ok .committed ← (store.authority.resolve h.key 4 0 .succeeded).toBaseIO
            | return .error .scopeRejected
        if mode == .lostComplete then return .error (.unobserved (IO.userError "lost Complete reply"))
        return .ok (.completion (.decided .committed))
      | .revoke => return .ok (.phase (some .active))
      | .confirmQuiescence => return .ok (.phase (match mode with
          | .active => some .active | .absent => none | _ => some .quiescent))
      | .settle =>
        if mode == .falseSettlement then return .ok (.settlement (.settled false))
        let .ok .claimed ← (journal.retire h.key h.dispatch).toBaseIO | return .error .scopeRejected
        let .ok true ← (store.authority.release h.key h.dispatch.assignment).toBaseIO
          | return .error .scopeRejected
        return .ok (.settlement (.settled true))⟩
    let outcome ← (runFile cfg 0 100 true (fun _ => worker)).toBaseIO
    let pending := mode == .falseCommit || mode == .lostStart
    expect (outcome.isOk == (!pending && mode != .absent && mode != .lostComplete) &&
      (← seen.atomically get) == expected &&
      (← store.authority.dispatch call.key) == (if pending then some handle.dispatch else none) &&
      (← store.authority.read call.key) == (if pending then .pending else .terminal .succeeded) &&
      (← journal.read call.key handle.dispatch) == (if mode == .release then .retiredClaimed else .claimed) &&
      (← store.authority.held) == (if mode == .release then #[] else #[(call.key, 0)]))
      s!"unexpected retirement observation for {repr mode}"
    if mode == .lostStart then
      let .alreadyClaimed ← journal.claim handle.key handle.dispatch
        | throw (IO.userError "second Start claim did not observe the original claim")
    if mode == .lostComplete then
      let .alreadyCommitted ← store.authority.resolve handle.key 4 0 .succeeded
        | throw (IO.userError "repeated resolution did not recover success")
  let complete : Array Control.Command := #[.bind, .observe, .complete evidence]
  let retire : Array Control.Command := #[.bind, .revoke, .confirmQuiescence]
  if interrupted then
    -- A slot bit alone cannot justify dispatch after charge corruption.
    discard <| SQLiteHistory.query sql db "UPDATE hydra_resource_reserved_charges SET units = 2;"
    let seen ← Std.Mutex.new false
    refuse (runFile cfg 0 100 true fun _ => ⟨fun _ _ _ => do
      seen.atomically (set true)
      return .error .scopeRejected⟩)
    expect (!(← seen.atomically get)) "a mismatched charge reached Bind"
    discard <| SQLiteHistory.query sql db "UPDATE hydra_resource_reserved_charges SET units = 1;"
    check .lostStart #[.bind, .observe, .start]
    check .lostComplete complete
    check .active retire
  else
    check .falseCommit complete
    check .active (complete ++ retire)
  check .absent retire
  check .falseSettlement (retire.push .settle)
  check .release (retire.push .settle)

def main (args : List String) : IO Unit := do
  let [sql, bash, link, root] := args | throw (IO.userError "expected SQLITE BASH LN DIRECTORY")
  let dir : System.FilePath := root
  IO.FS.createDirAll dir
  let db := dir / "a"
  let other := dir / "b"
  let aliasFile := dir / "alias"
  let inner ← IO.ofExcept (LaunchDescriptor.encode
    ⟨"test", "/nix/store/demo.drv", "out", some "/nix/store/demo", some "/nix/store", some "local", some "local"⟩)
  let outer ← IO.ofExcept (ResourceReservation.Binding.encode ⟨inner, #[⟨"cpu", 1⟩]⟩)
  retirement sql dir outer false
  retirement sql dir outer true
  scopedCancellation sql dir inner outer
  policyReplay sql (dir / "fixed") true
  policyReplay sql (dir / "floating") false
  passage sql (dir / "moving") inner outer false
  passage sql (dir / "stuck") inner outer true
  let call : Call := ⟨⟨1, 1⟩, 8, ⟨4, none, outer⟩⟩
  let (a, journalA, id) ← prepare sql db call
  let (b, journalB, second) ← prepare sql other call
  let some grant ← WorkerDispatch.current a.authority call.key | throw (IO.userError "missing dispatch")
  expect (id.history != second.history && id.scope != second.scope &&
    (← b.authority.dispatch call.key) == some grant.handle.dispatch) "fixture requires equal grants on different histories"
  let .committed ← b.authority.resolve call.key 4 0 .succeeded | throw (IO.userError "missing second decision")
  let inspect := ReservationScope.observeSQLite sql db .named
  refuse (attach id b journalA inspect)
  refuse (attach id a journalB inspect)
  refuse (attach second b journalB inspect)
  let guarded ← Recovery.openNamedSQLite sql db a.authority.lineage (some id.scope)
  let valid ← attach id a guarded inspect
  let requests ← IO.mkRef (#[] : Array String)
  let forHandle := fun (expected : Control.DispatchHandle) =>
    WorkerDispatch.ScopedTransport.mk fun scope handle command => do
      requests.modify (·.push scope)
      unless handle == expected do return .error .scopeRejected
      match command with
      | .bind => return .ok (.binding .bound)
      | .observe => return .ok (.observation (some ⟨.active, none⟩))
      | _ => return .error .scopeRejected
  let transport := forHandle grant.handle
  refuse (advance valid transport call 1)
  expect (← requests.get).isEmpty "wrong assignment reached worker"
  advance valid transport call 0
  expect ((← requests.get) == #[id.scope, id.scope]) "command did not use the pinned worker scope"
  requests.set #[]
  -- Change the route between bind and observe on the same reservation lineage.
  let swapped : WorkerDispatch.ScopedTransport := ⟨fun scope handle command => do
    let result ← transport.send scope handle command
    if let .error cause ← (SQLiteHistory.query sql db
        "UPDATE hydra_resource_worker_scope SET identity = randomblob(32);").toBaseIO then
      return .error (.unobserved cause)
    return result⟩
  refuse (advance valid swapped call 0)
  expect ((← requests.get) == #[id.scope]) "a later command escaped the original activation"
  let .unavailable ← guarded.retire call.key grant.handle.dispatch
    | throw (IO.userError "retired after a change of worker scope")
  requests.set #[]
  let cfg := dir / "config.json"
  let configure := fun (exe ledger : System.FilePath) (claimant : String) =>
    IO.FS.writeFile cfg (Json.mkObj [("sqlite", toJson exe.toString), ("ledger", toJson ledger.toString),
      ("pool", toJson "fixture"), ("resourceLimits", toJson limits),
      ("realizationWorkers", toJson #[Json.mkObj [("claimant", toJson claimant),
        ("host", toJson "127.0.0.1"), ("port", toJson 1)]])]).compress
  -- The SQLite consumer opens both handles together. Check that it observes
  -- a fresh activation between bind and observe even within one grant.
  configure sql db "4"
  let current ← ReservationScope.readNamedSQLite sql db
  runFile cfg 0 100 true (fun _ => transport)
  expect ((← requests.get) == #[current, current]) "SQLite consumer missed the active scope"
  -- Keep claimant order, grant, pin and activation fixed. The consumer
  -- selects the configured endpoint again when reopened after a swap.
  let base ← IO.ofExcept (Json.parse (← IO.FS.readFile cfg))
  let route := fun (owner host : String) (port : Nat) => Json.mkObj
    [("claimant", toJson owner), ("host", toJson host), ("port", toJson port)]
  for (host, port, otherHost, otherPort) in
      [("east", 1, "west", 65535), ("west", 65535, "east", 1)] do
    let rows := #[route "4" host port, route "5" otherHost otherPort]
    IO.FS.writeFile cfg (base.setObjVal! "realizationWorkers" (toJson rows)).compress
    requests.set #[]
    let commands ← IO.mkRef (#[] : Array Control.Command)
    runFile cfg 0 100 true fun target => ⟨fun scope handle command => do
      unless target.claimant == 4 && target.host == host && target.port.toUInt16.toNat == port do
        return .error .scopeRejected
      commands.modify (·.push command)
      transport.send scope handle command⟩
    expect ((← requests.get) == #[current, current] && (← commands.get) == #[.bind, .observe])
      "route swap changed the activation or command sequence"
  configure sql db "4"
  requests.set #[]
  refuse (runFile cfg 0 100 true (fun _ => swapped))
  expect ((← requests.get) == #[current] && (← ReservationScope.readNamedSQLite sql db) != current)
    "SQLite consumer failed to stop after the activation changed"
  requests.set #[]
  -- Swap the path immediately after reading the route and history together.
  run link #["-s", db.toString, aliasFile.toString]
  let swap := dir / "swap"
  let some bin := (System.FilePath.mk link).parent | throw (IO.userError "expected an absolute ln path")
  IO.FS.writeFile swap s!"#!{bash}\nset -eu\n'{sql}' \"$@\"\ncase \"$*\" in\n*hydra_resource_worker_scope*) '{link}' -sfn '{other}' '{aliasFile}' ;;\nesac\n"
  run (bin / "chmod").toString #["+x", swap.toString]
  configure swap aliasFile "4"
  refuse (runFile cfg 0 100 true (fun _ => transport))
  expect ((← ReservationScope.readNamedSQLite sql aliasFile) == second.scope) "startup swap did not occur"
  expect (← requests.get).isEmpty "the startup swap reached a worker"
  for (store, journal) in #[(a, journalA), (b, journalB)] do
    expect ((← store.authority.held) == #[(call.key, 0)]) "mixed ledger lost a hold"
    let .unrecorded ← journal.read call.key grant.handle.dispatch
      | throw (IO.userError "mixed ledger retired launch permission")
  -- An unchanged activation still allows the intended terminal retirement.
  let validB ← Recovery.openNamedSQLite sql other b.authority.lineage (some second.scope)
  let .unused ← validB.retire call.key grant.handle.dispatch
    | throw (IO.userError "the correct named scope could not retire a terminal hold")
  let .retiredUnused ← journalB.read call.key grant.handle.dispatch
    | throw (IO.userError "retirement was not durable")
  let .unrecorded ← journalA.read call.key grant.handle.dispatch
    | throw (IO.userError "terminal retirement crossed histories")
  -- Resume after retirement, with the original route offline. Every guard
  -- must still hold at the release, even with an existing unused marker.
  let d := grant.handle.dispatch
  let some pin := b.authority.lineage | throw (IO.userError "missing history")
  let release := Recovery.settleUnusedNamedSQLite sql other pin second.scope call.key
  refuse (Recovery.settleUnusedNamedSQLite sql db pin second.scope call.key d)
  refuse (Recovery.settleUnusedNamedSQLite sql other pin id.scope call.key d)
  refuse (release { d with claimant := 5 })
  refuse (release { d with descriptor := inner })
  refuse (release { d with operation := 9 })
  discard <| SQLiteHistory.query sql other "UPDATE hydra_resource_reserved_charges SET units = 2;"
  refuse (release d)
  discard <| SQLiteHistory.query sql other "UPDATE hydra_resource_reserved_charges SET units = 1;"
  expect ((← b.authority.held) == #[(call.key, 0)]) "invalid evidence released a hold"
  configure sql other "4"
  let offline : WorkerDispatch.ScopedTransport := ⟨fun scope _ _ => do
    requests.modify (·.push scope)
    return .error (.unobserved (IO.userError "offline"))⟩
  runFile cfg 0 100 true (fun _ => offline)
  expect ((← requests.get).isEmpty && (← b.authority.held).isEmpty)
    "terminal recovery failed to settle without the worker"
  let later : Key := ⟨call.key.request, 2⟩
  b.authority.reserve later
  let .grant (.recorded (.granted 0)) ← b.authority.grant later call.operation call.request
    | throw (IO.userError "missing later generation")
  expect (!(← release d) && (← b.authority.held) == #[(later, 0)])
    "settlement retry crossed generations"
  -- A superseding claimant occupies the last free unit. Remove the old
  -- claimant from the roster entirely and let the sweep retire and settle.
  let .grant (.recorded (.granted 1)) ← a.authority.grant call.key 9 ⟨5, some 0, outer⟩
    | throw (IO.userError "takeover failed")
  let fresh : Key := ⟨2, 1⟩
  a.authority.reserve fresh
  let admit := a.authority.grant fresh 10 ⟨5, none, outer⟩
  let .reservationRefused ← admit | throw (IO.userError "unreleased grant did not count")
  let some replacement ← a.authority.dispatch call.key | throw (IO.userError "missing replacement")
  let next := forHandle ⟨call.key, replacement⟩
  configure sql db "5"
  runFile cfg 0 100 true (fun _ => next)
  let .retiredUnused ← journalA.read call.key d | throw (IO.userError "missing unused tombstone")
  let .refused ← journalA.claim call.key d | throw (IO.userError "delayed claim succeeded")
  expect ((← a.authority.held) == #[(call.key, 1)]) "sweep failed to isolate the retired grant"
  let .grant (.recorded (.granted 0)) ← admit | throw (IO.userError "released capacity unavailable")
  -- A prior claim still requires worker evidence, even after retirement.
  let .acquired ← journalA.claim call.key replacement | throw (IO.userError "missing claim")
  let .committed ← a.authority.resolve call.key 5 1 .succeeded | throw (IO.userError "missing decision")
  let .claimed ← journalA.retire call.key replacement | throw (IO.userError "lost claim")
  let some pin := a.authority.lineage | throw (IO.userError "missing history")
  let scope ← ReservationScope.readNamedSQLite sql db
  let settle := Recovery.settleUnusedNamedSQLite sql db pin scope
  refuse (settle call.key replacement)
  let some pending ← a.authority.dispatch fresh | throw (IO.userError "missing current hold")
  let .unused ← journalA.retire fresh pending | throw (IO.userError "missing unused permission")
  refuse (settle fresh pending)
  expect ((← a.authority.held).size == 2) "claimed or current hold released"
