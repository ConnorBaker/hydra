import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerFilesystem.ExecutionBoundary
import HydraNixExecutionRecovery.Boundary
import HydraWorkerLaws.SupervisedExecution
import HydraCompletionSQLite.Reserved
import HydraWorker.LaunchDescriptor.Core

open Hydra.Agent Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary Hydra.Agent.Recovery
open Hydra.Completion
open Lean (Json toJson)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private structure Fixture where
  lean : String
  file : String
  sqlite : System.FilePath
  root : System.FilePath

private def Fixture.database (fixture : Fixture) : System.FilePath :=
  fixture.root / "execution.sqlite"

private def Fixture.boundary (fixture : Fixture) : System.FilePath :=
  fixture.root / "execution"

private def Fixture.launch (fixture : Fixture) (mode : String) :
    IO (IO.Process.Child {stdin := .null}) :=
  IO.Process.spawn {
    cmd := fixture.lean
    stdin := .null
    args := #["--run", fixture.file, mode, fixture.lean, fixture.file,
      fixture.sqlite.toString, fixture.root.toString]
  }

private def Fixture.waitFor (fixture : Fixture) (marker : String) : IO Unit := do
  for _ in [:1000] do
    if ← (fixture.root / marker).pathExists then return
    IO.sleep 20
  throw (IO.userError s!"timed out waiting for {marker}")

private def activeKey : Key := ⟨1, 1⟩

private def Fixture.store (fixture : Fixture) : IO ReservedStore :=
  ReservedSQLite.openStore fixture.sqlite fixture.database "physical-boundary" 2

private def Fixture.journal (fixture : Fixture) : IO (Recovery.Journal UInt64 UInt64 String) :=
  openSQLite fixture.sqlite fixture.database

private def activeHandle (store : ReservedStore) : IO (Handle UInt64 UInt64 String) := do
  let some dispatch ← store.dispatch activeKey
    | throw (IO.userError "expected the held fixture grant")
  return ⟨activeKey, dispatch⟩

private def Fixture.payload (fixture : Fixture) (name : String) : IO Unit := do
  IO.FS.writeFile (fixture.root / s!"{name}-started") ""
  fixture.waitFor s!"join-{name}"

private def Fixture.executor (fixture : Fixture) : IO Unit := do
  let handle ← activeHandle (← fixture.store)
  let boundary ← Boundary.reopen fixture.boundary
  let binding : Binding := ⟨handle.key, handle.dispatch⟩
  let some status ← boundary.runRetaining binding (do
    let payload ← fixture.launch "payload"
    let delegated ← fixture.launch "delegated"
    let status ← payload.wait
    IO.FS.writeFile (fixture.root / "payload-joined") ""
    let delegateStatus ← delegated.wait
    let status := if status == 0 then delegateStatus else status
    return (status, if status == 0 then some "payload-joined" else none))
    | throw (IO.userError "the fixture payload could not enter the boundary")
  require (status == 0) "the direct payload failed to join"
  IO.FS.writeFile (fixture.root / "executor-joined") ""

private def Fixture.controller (fixture : Fixture) : IO Unit := do
  let store ← fixture.store
  let handle ← activeHandle store
  let boundary ← Boundary.reopen fixture.boundary
  let direct := boundary.managed fun _ => pure (0 : UInt32)
  -- The out-of-process executor enters the boundary before launching the payload.
  -- Waiting here only receives its local reply.
  let adapter := { direct with execute := fun expected launch => do
    require (decide (expected = direct.identity launch)) "wrong launch identity"
    let executor ← fixture.launch "executor"
    executor.wait }
  let worker ← openManagedWorker store (← fixture.journal) adapter
  require (decide ((← worker.bind handle) = .bound)) "controller could not bind the fixture grant"
  require (decide ((← worker.start handle) = .started)) "controller failed to acquire its launch"
  fixture.waitFor "controller-return"

-- A shared decision name protects both aliases. Copying metadata or
-- removing the decision breaks that protection despite a matching ledger.
private inductive HandoffCase where
  | shared
  | copied
  | moved
  deriving BEq

private def Fixture.delayedHandoff (fixture : Fixture) (cut : HandoffCase) (afterRelease := false) : IO Unit := do
  let scenario := match cut with
    | .shared => "same-directory"
    | .copied => "copied-metadata"
    | .moved => "moved-decision"
  let check := fun condition (message : String) => require condition s!"{scenario}: {message}"
  let scenario := if afterRelease then scenario ++ "-settled" else scenario
  let base := fixture.root / scenario
  let sqlite := fixture.sqlite
  IO.FS.createDir base
  let ledger := base / "store.sqlite"
  let original := base / "original"
  let other := if cut == .copied then base / "copy" else base / "." / "original"
  let store ← ReservedSQLite.openStore sqlite ledger "held" 3
  let journal ← openSQLite sqlite ledger
  let some managed := journal.managed | throw (IO.userError "no managed journal")
  let boundary ← Boundary.openNew original
  let key : Key := ⟨1, 0⟩
  store.reserve key
  let actionDescriptor ← IO.ofExcept (Hydra.Agent.LaunchDescriptor.encode
    ⟨"action", "/nix/store/selected.drv", "out", some "/nix/store/expected",
      some "/nix/store", some "local", some "local"⟩)
  let .grant (.recorded (.granted assignment)) ← store.grant key 1 ⟨7, none, actionDescriptor⟩
    | throw (IO.userError "missing grant")
  let handle : Handle UInt64 UInt64 String := ⟨key, ⟨1, 7, assignment, actionDescriptor⟩⟩
  let grant : Binding := ⟨key, handle.dispatch⟩
  -- The real quiescence callback needs neither Nix nor systemd.
  let unused := base / "must-not-be-executed"
  let make := fun path => NixExecutionBoundary.openExecution
    ⟨path, unused, unused, unused, .sqlite sqlite ledger⟩
    (fun _ => throw (IO.userError "must not execute"))
  let primary ← make original
  let first ← openManagedWorker store journal primary
  boundary.pinLedger journal.lineage
  let origin ← boundary.ledger
  check origin.isSome "no ledger pin"
  check (decide ((← first.bind handle) = .bound)) "expected first bind"
  if cut == .copied then
    IO.FS.createDir other
    for file in ["boundary.json", "ledger.json"] do
      IO.FS.writeBinFile (other / file) (← IO.FS.readBinFile (original / file))
  let replica ← make other
  let second ← openManagedWorker store journal replica
  check (decide ((← second.bind handle) = .bound)) "expected replica bind"
  let identity := primary.identity handle
  check (decide (identity = replica.identity handle)) "workers resolved different occurrences"
  check (decide ((← managed.claim key handle.dispatch identity) = .acquired)) "expected fresh claim"
  check (decide ((← managed.claim key handle.dispatch identity) = .alreadyClaimed)) "retry did not report an already consumed permission"
  check ((← second.confirmQuiescence handle) == some .quiescent) "replica did not confirm"
  check ((← first.confirmQuiescence handle) == some .quiescent) "retained evidence rejected"
  let some prior ← managed.read key handle.dispatch | throw (IO.userError "no record")
  check (prior.quiescence == some "prevented-before-launch") "expected permanent prevention before launch"
  check ((← store.held).contains (handle.key, handle.dispatch.assignment)) "confirmation released the hold"
  if cut == .moved then
    let aliasGrant := {grant with dispatch.descriptor := "other work"}
    check ((← boundary.run aliasGrant (pure ())).isNone) "same slot, changed descriptor entered"
    check ((← boundary.retire aliasGrant).isNone) "wrong descriptor borrowed evidence"
    let otherOccurrence := {grant with key.generation := grant.key.generation + 1}
    check ((← boundary.run otherOccurrence (pure ())).isSome) "different occurrence was prevented"
    -- Controlled violation of permanence in the private test directory.
    let file := original / (grant.occurrence ++ ".decision")
    IO.FS.rename file (base / "moved-aside")
    let third ← openManagedWorker store journal (← make original)
    check (decide ((← third.bind handle) = .bound)) "replacement bind"
    check ((← third.confirmQuiescence handle) == some .quiescent) "replacement did not use stale receipt"
    check ((← first.confirmQuiescence handle) == some .quiescent) "old cache did not remain quiescent"
  let boundary ← Boundary.reopen original
  boundary.requireLedger origin
  check (boundary.identity grant == identity) "reopened occurrence changed"
  if afterRelease then
    let .settled true ← first.settle handle | throw (IO.userError "missing settlement")
    check (← store.held).isEmpty "the settled grant kept a hold"
    let launches := NixExecutionBoundary.LaunchLedger.sqlite sqlite ledger
    let some persisted ← launches.readClaim handle origin | throw (IO.userError "claim vanished")
    check (persisted.identity == identity && persisted.quiescence == prior.quiescence)
      "the detached lookup lost the prevention record"
    -- Invoke the detached entry with an inert path for all external commands.
    let config : NixExecutionBoundary.Configuration := ⟨original, unused, unused, unused, launches⟩
    let work := Json.mkObj [("originStore", .str "local"), ("targetStore", .str "local"),
      ("storeDir", .str "/nix/store"), ("derivationPath", .str "/nix/store/selected.drv"),
      ("output", .str "out"), ("expectedPath", .str "/nix/store/expected")]
    let request := Json.mkObj [("configuration", toJson config), ("scope", toJson identity.boundary),
      ("origin", toJson origin), ("request", toJson key.request), ("generation", toJson key.generation),
      ("operation", toJson handle.dispatch.operation), ("claimant", toJson handle.dispatch.claimant),
      ("assignment", toJson assignment), ("descriptor", toJson handle.dispatch.descriptor), ("work", work)]
    let crossed := request.setObjVal! "claimant" (toJson (handle.dispatch.claimant + 1))
    let .error (.userError "managed Nix launch permission missing or ineligible") ←
        (NixExecutionBoundary.execute crossed.compress).toBaseIO
      | throw (IO.userError "the detached entry accepted a different claimant")
    let .error error ← (NixExecutionBoundary.execute request.compress).toBaseIO
      | throw (IO.userError "an inert executable succeeded")
    let entered := cut != .shared
    check (error.toString == if entered then "managed Nix derivation could not be checked"
      else "the execution handoff was already reserved or retired") s!"unexpected failure {error}"
    let some observed ← primary.quiesce identity handle | throw (IO.userError "missing decision")
    check (observed.evidence == if entered then "whole-action-joined" else "prevented-before-launch")
      "wrong local decision after the detached attempt"
    let some retained ← launches.readClaim handle origin | throw (IO.userError "missing receipt")
    check (retained.quiescence == prior.quiescence && (← store.held).isEmpty)
      "the delayed executor changed the ledger"
    IO.println s!"{scenario}: reached derivation check after release = {entered}"
    return
  -- Resume directly at handoff, modeling an executor delayed after approval.
  let entered ← IO.mkRef false
  let accepted ← boundary.runRetaining grant (do
    entered.set true
    return (true, none))
  let fired ← entered.get
  let violated := cut != .shared
  check (fired == violated && accepted.isSome == violated)
    "unexpected handoff after the retirement observation"
  let some later ← primary.quiesce identity handle | throw (IO.userError "missing retirement evidence in the original directory")
  check (later.evidence == if violated then "whole-action-joined" else "prevented-before-launch")
    "original boundary reported the wrong retirement decision"
  let some earlier ← managed.read key handle.dispatch | throw (IO.userError "lost claim")
  check (earlier.quiescence == prior.quiescence) "journal lost its original prevention receipt"
  IO.println s!"{scenario}: delayed handoff entered = {fired}"

-- The detached SQLite reader can still find a consumed permission after
-- cancellation. Only the file decision arbitrates an already delayed action.
private def Fixture.cancelledHandoff (fixture : Fixture) : IO Unit := do
  let ledger := fixture.root / "cancelled.sqlite"
  let store ← ReservedSQLite.openStore fixture.sqlite ledger "held" 1
  let journal ← openSQLite fixture.sqlite ledger
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let boundary ← Boundary.openNew (fixture.root / "cancelled")
  let key : Key := ⟨1, 0⟩
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key 1 ⟨7, none, "action"⟩
    | throw (IO.userError "missing grant before cancellation")
  let h : Handle UInt64 UInt64 String := ⟨key, ⟨1, 7, assignment, "action"⟩⟩
  let grant : Binding := ⟨key, h.dispatch⟩
  let identity := boundary.identity grant
  boundary.pinLedger journal.lineage
  let origin ← boundary.ledger
  let .acquired ← managed.claim key h.dispatch identity
    | throw (IO.userError "missing claim before cancellation")
  let .stale ← store.resolve key 7 (assignment + 1) .cancelled
    | throw (IO.userError "wrong assignment cancelled the work")
  require ((← store.dispatch key) == some h.dispatch) "stale cancellation lost the dispatch"
  let .committed ← store.resolve key 7 assignment .cancelled
    | throw (IO.userError "cancellation did not commit")
  require (← store.dispatch key).isNone "cancellation left a pending dispatch"
  let lookup := NixExecutionBoundary.LaunchLedger.sqlite fixture.sqlite ledger
  let some claim ← lookup.readClaim h origin | throw (IO.userError "lost launch after cancellation")
  require (claim.identity == identity && claim.quiescence.isNone) "cancellation changed the execution"
  let adapter : ManagedExecution UInt64 UInt64 String String :=
    boundary.managed fun _ => throw (IO.userError "unexpected new start")
  let worker ← openManagedWorker store journal { adapter with recoverResult := some fun id handle =>
    if id = identity && handle = h then boundary.recoverResult grant else pure none }
  let some () ← boundary.runRetaining grant (do
    let #[(found, .ok .busy)] ← worker.recoverUnsettled
      | throw (IO.userError "recovery released a cancelled, unjoined action")
    require (found == h && (← store.held) == #[(key, assignment)]) "lost cancelled hold"
    require (← boundary.observesUnjoinedAdmission grant) "lost unjoined admission"
    let some busy ← managed.read key h.dispatch | throw (IO.userError "missing busy claim")
    require (busy.identity == identity && busy.quiescence.isNone) "premature quiescence receipt"
    return ((), some "late result"))
    | throw (IO.userError "delayed action was already fenced")
  let .proposed .succeeded (.ok .conflict) ← worker.complete h fun reply =>
      pure (if reply.toOption == some "late result" then some .succeeded else none)
    | throw (IO.userError "late report did not conflict with cancellation")
  let #[(found, .ok (.settled true))] ← worker.recoverUnsettled
    | throw (IO.userError "joined cancelled attempt kept its hold")
  require (found == h && (← store.held).isEmpty) "wrong cancelled settlement"
  let some saved ← managed.read key h.dispatch | throw (IO.userError "missing retirement")
  require (saved.identity == identity && saved.quiescence == some "whole-action-joined")
    "missing exact join on cancelled occurrence"
  let .terminal .cancelled ← store.read key | throw (IO.userError "late success replaced cancellation")

-- Suspend the actual start callback after the worker consumed its permission.
-- A replacement has no local task or handle inventory.
private def Fixture.beforeAdmission (fixture : Fixture) : IO Unit := do
  let db := fixture.root / "before-admission.sqlite"
  let directory := fixture.root / "before-admission"
  let store ← ReservedSQLite.openStore fixture.sqlite db "held" 1
  let journal ← openSQLite fixture.sqlite db
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let boundary ← Boundary.openNew directory
  let key : Key := ⟨1, 0⟩
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key 1 ⟨7, none, "action"⟩
    | throw (IO.userError "missing grant before admission")
  let h : Handle UInt64 UInt64 String := ⟨key, ⟨1, 7, assignment, "action"⟩⟩
  let entered ← IO.mkRef false
  let gate := boundary.managed fun _ => entered.set true
  let paused ← IO.Promise.new (α := Unit)
  let resume ← IO.Promise.new (α := Unit)
  let finished ← IO.Promise.new (α := Except IO.Error Unit)
  let first ← openManagedWorker store journal { gate with execute := fun id handle => do
    paused.resolve ()
    IO.wait resume.result!
    let reply ← (gate.execute id handle).toBaseIO
    finished.resolve reply
    IO.ofExcept reply }
  let .bound ← first.bind h | throw (IO.userError "missing first binding")
  let .started ← first.start h | throw (IO.userError "missing first launch")
  try
    IO.wait paused.result!
    let unused := fixture.root / "unused"
    let reopen := NixExecutionBoundary.openExecution
      ⟨directory, unused, unused, unused, .sqlite fixture.sqlite db⟩
      (fun _ => throw (IO.userError "unexpected resolution"))
    let worker ← openManagedWorker store journal (← reopen)
    let #[(current, .ok .busy)] ← worker.recoverUnsettled
      | throw (IO.userError "unrequested retirement of current permission")
    let .claimed ← journal.read key h.dispatch | throw (IO.userError "premature retirement")
    require (current == h) "wrong current occurrence"
    let .committed ← store.resolve key 7 assignment .cancelled
      | throw (IO.userError "missing guarded cancellation")
    let other : Key := ⟨2, 0⟩
    store.reserve other
    let compete := store.grant other 2 ⟨7, none, "other"⟩
    let checkHeld := do
      let .reservationRefused ← compete | throw (IO.userError "unconfirmed slot reused")
      let some p ← managed.read key h.dispatch | throw (IO.userError "missing consumed permission")
      require (p.identity == gate.identity h && p.quiescence.isNone &&
        (← store.held) == #[(key, assignment)]) "unconfirmed permission lost its charge"
    let offline ← openManagedWorker store journal { (← reopen) with quiesce := fun _ _ => pure none }
    let #[(waiting, .ok .busy)] ← offline.recoverUnsettled
      | throw (IO.userError "unresponsive boundary authorized release")
    require (waiting == h) "wrong waiting dispatch"
    let .unavailable ← offline.start h | throw (IO.userError "replacement relaunched")
    checkHeld
    let .retiredClaimed ← journal.read key h.dispatch | throw (IO.userError "missing retirement")
    let attempted ← IO.mkRef false
    let blocked := { managed with recordQuiet := fun k d q => do
      require (k == key && d == h.dispatch && q.identity == gate.identity h &&
        q.evidence == "prevented-before-launch") "wrong pre-admission receipt"
      attempted.set true
      return false }
    let interrupted ← openManagedWorker store { journal with managed := some blocked } (← reopen)
    let #[(pending, .ok .busy)] ← interrupted.recoverUnsettled
      | throw (IO.userError "failed journal write authorized release")
    require (pending == h && (← attempted.get)) "missing write for exact occurrence"
    checkHeld
    let file := directory / ((gate.identity h).occurrence ++ ".decision")
    let prevented ← IO.FS.readBinFile file
    let cold ← openManagedWorker (← ReservedSQLite.openStore fixture.sqlite db "held" 1)
      (← openSQLite fixture.sqlite db) (← reopen)
    let #[(found, .ok (.settled true))] ← cold.recoverUnsettled
      | throw (IO.userError "could not recover the stranded charge")
    let some saved ← managed.read key h.dispatch | throw (IO.userError "missing settled occurrence")
    require (found == h && saved.identity == gate.identity h && saved.quiescence == some "prevented-before-launch" &&
      (← IO.FS.readBinFile file) == prevented &&
      (← store.held).isEmpty && (← cold.recoverUnsettled).isEmpty) "wrong settlement or repeated release"
    let .grant (.recorded (.granted _)) ← compete
      | throw (IO.userError "recovered slot was not reusable")
  finally
    resume.resolve ()
  let .error (.userError "the execution handoff was already reserved or retired") ← IO.wait finished.result!
    | throw (IO.userError "original launch escaped prevention")
  require (!(← entered.get)) "delayed action entered after settlement"
  let .terminal .cancelled ← store.read key | throw (IO.userError "recovery changed cancellation")

-- Both aliases read the same pending claim before racing the publication.
-- Pause every winner before join. A copied authority admits two overlapping
-- actions even with identical scope, dispatch, ledger pins and occurrence.
private def Fixture.aliases (fixture : Fixture) (copied : Bool) : IO Unit := do
  let base := fixture.root / (if copied then "copied-race" else "shared-race")
  IO.FS.createDir base
  let ledger := base / "store.sqlite"
  let store ← ReservedSQLite.openStore fixture.sqlite ledger "held" 1
  let journal ← openSQLite fixture.sqlite ledger
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  let first ← Boundary.openNew (base / "original")
  first.pinLedger journal.lineage
  let origin ← first.ledger
  require origin.isSome "missing ledger pin"
  let other := if copied then base / "copy" else base / "." / "original"
  if copied then
    IO.FS.createDir other
    for name in ["boundary.json", "ledger.json"] do
      IO.FS.writeBinFile (other / name) (← IO.FS.readBinFile (base / "original" / name))
  let second ← Boundary.reopen other
  let key : Key := ⟨1, 0⟩
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key 1 ⟨7, none, "action"⟩
    | throw (IO.userError "missing race grant")
  let grant : Binding := ⟨key, ⟨1, 7, assignment, "action"⟩⟩
  let identity := first.identity grant
  require (decide (second.identity grant = identity)) "aliases changed the execution identity"
  let .acquired ← managed.claim key grant.dispatch identity | throw (IO.userError "missing claim")
  let begin ← IO.Promise.new (α := Unit)
  let release ← IO.Promise.new (α := Unit)
  let tasks ← [first, second].mapM fun boundary => do
    let ready ← IO.Promise.new (α := Unit)
    let entered ← IO.Promise.new (α := Bool)
    let task ← IO.asTask (prio := .dedicated) do
      boundary.requireLedger origin
      let some seen ← managed.read key grant.dispatch | throw (IO.userError "missing readback")
      require (decide (seen.identity = identity) && seen.quiescence.isNone) "wrong readback"
      ready.resolve ()
      IO.wait begin.result!
      let result ← boundary.runRetaining grant (do
        require (← boundary.observesUnjoinedAdmission grant) "action preceded publication"
        let crossed := {grant with dispatch.descriptor := "other"}
        require (crossed.occurrence == grant.occurrence &&
          !(← boundary.observesUnjoinedAdmission crossed)) "only the numeric occurrence matched"
        entered.resolve true
        IO.wait release.result!
        return ((), some "joined"))
      if result.isNone then entered.resolve false
      return result.isSome
    return (ready, entered, task)
  let awaitBoth := fun (ok : IO Bool) => do
    for _ in [:1000] do
      if ← ok then return
      IO.sleep 10
    throw (IO.userError "alias did not reach its gate")
  try
    awaitBoth (tasks.allM fun (ready, _, _) => ready.isResolved)
    begin.resolve ()
    awaitBoth (tasks.allM fun (_, entered, _) => entered.isResolved)
    let active ← tasks.mapM fun (_, entered, _) => IO.wait entered.result!
    require (active.count true == if copied then 2 else 1) "wrong concurrent admission count"
    require ((← store.held) == #[(key, assignment)]) "race changed the single charge"
  finally
    begin.resolve ()
    release.resolve ()
  for (_, entered, task) in tasks do
    require ((← IO.ofExcept (← IO.wait task)) == (← IO.wait entered.result!)) "wrong admission result"

private def Fixture.exercise (fixture : Fixture) : IO Unit := do
  let store ← fixture.store
  let journal ← fixture.journal
  let boundary ← Boundary.openNew fixture.boundary
  store.reserve activeKey
  let .grant (.recorded (.granted _)) ← store.grant activeKey 1 ⟨7, none, "joined payload"⟩
    | throw (IO.userError "could not grant the fixture assignment")
  let handle ← activeHandle store
  let binding : Binding := ⟨handle.key, handle.dispatch⟩
  let otherBinding : Binding :=
    { binding with dispatch := { binding.dispatch with descriptor := "different payload" } }

  let controller ← fixture.launch "controller"
  try
    fixture.waitFor "payload-started"
    fixture.waitFor "delegated-started"
    controller.kill
    require ((← controller.wait) != 0) "the first controller was expected to be killed"

    let reloaded ← Boundary.reopen fixture.boundary
    let managerAvailable ← IO.mkRef false
    let closes ← IO.mkRef 0
    let joins ← IO.mkRef 0
    let alterFence ← IO.mkRef (id : SupervisedExecution.Fence UInt64 UInt64 String → _)
    let alterJoin ← IO.mkRef (id : SupervisedExecution.Join UInt64 UInt64 String → _)
    let supplied ← IO.mkRef none
    let executor : SupervisedExecution.Executor UInt64 UInt64 String UInt32 := {
      scope := reloaded.name
      occurrence handle := (⟨handle.key, handle.dispatch⟩ : Binding).occurrence
      launch := fun _ => throw (IO.userError "unexpected local execution")
      close := fun received => do
        closes.modify (· + 1)
        require (received.identity == reloaded.identity binding && received.handle == handle)
          "the supervisor closed a different occurrence"
        require (← managerAvailable.get) "external manager reply was lost"
        let binding : Binding := ⟨received.handle.key, received.handle.dispatch⟩
        let terminal ← reloaded.retire binding
        unless terminal.isSome || (← reloaded.observesUnjoinedAdmission binding) do return none
        return some ((← alterFence.get) ⟨received, "launch-fenced"⟩)
      observeJoin := fun received fence => do
        joins.modify (· + 1)
        require (received.identity == reloaded.identity binding && received.handle == handle &&
          fence == "launch-fenced") "the join query changed the fenced occurrence"
        let some terminal ← reloaded.retire ⟨received.handle.key, received.handle.dispatch⟩
          | return none
        let reply := (← alterJoin.get) ⟨received, fence, terminal.evidence⟩
        supplied.set (some reply)
        return some reply }
    let direct := executor.managed
    let adapter := { direct with recoverResult := some fun expected handle => do
      unless expected = direct.identity handle do return none
      let result ← reloaded.recoverResult ⟨handle.key, handle.dispatch⟩
      return if result == some "payload-joined" then some 0 else none }
    let replacement ← openManagedWorker (← fixture.store) (← fixture.journal)
      (adapter : ManagedExecution UInt64 UInt64 String UInt32)
    require (decide ((← replacement.bind handle) = .bound)) "the replacement could not bind"
    require (decide ((← replacement.start handle) = .unavailable)) "the replacement started a retry"
    let some ⟨.active, none⟩ ← replacement.observe handle
      | throw (IO.userError "the replacement observed a terminal result while the payload lived")
    let reconnect ← fixture.journal
    let some live := reconnect.managed | throw (IO.userError "missing second managed journal")
    let crossed ← IO.mkRef false
    let reads ← IO.mkRef 0
    let monitored := { live with read := fun key dispatch => do
      reads.modify (· + 1)
      let row ← live.read key dispatch
      if ← crossed.get then
        return row.map fun p => { p with identity.occurrence := "different occurrence" }
      return row }
    let stale ← openManagedWorker (← fixture.store) { reconnect with managed := some monitored } adapter
    let .bound ← stale.bind handle | throw (IO.userError "could not bind second active cache")
    let some ⟨.active, none⟩ ← stale.observe handle
      | throw (IO.userError "second cache did not recover the live occurrence")
    require (!(← (replacement.confirmQuiescence handle).toBaseIO).isOk)
      "a lost manager reply confirmed quiescence"
    require (decide ((← replacement.settle handle) = .busy)) "manager loss released the held slot"
    managerAvailable.set true
    IO.FS.writeFile (fixture.root / "join-payload") ""
    fixture.waitFor "payload-joined"
    require (decide ((← replacement.confirmQuiescence handle) = some .active))
      "joining the main action omitted its live delegated work"
    require (decide ((← replacement.settle handle) = .busy)) "live delegated capacity was released"
    require ((← store.held).contains (handle.key, handle.dispatch.assignment))
      "the interrupted controller lost the capacity hold"

    -- The old delegated process still runs after listener loss. Start
    -- identical work in a second generation and keep its own child alive.
    let alternate := { handle with key.generation := handle.key.generation + 1 }
    store.reserve alternate.key
    let .grant (.recorded (.granted _)) ← store.grant alternate.key handle.dispatch.operation
        ⟨handle.dispatch.claimant, none, handle.dispatch.descriptor⟩
      | throw (IO.userError "missing rival generation")
    require ((← store.dispatch alternate.key) == some handle.dispatch)
      "the alternate dispatch differed beyond generation"
    let peer : Binding := ⟨alternate.key, alternate.dispatch⟩
    let gate := reloaded.managed fun received => do
      require (received == alternate) "wrong second launch"
      let child ← fixture.launch "second"
      let status ← child.wait
      require (status == 0) "second child failed"
      return status
    let finished ← IO.Promise.new (α := Except IO.Error UInt32)
    let second ← openManagedWorker (← fixture.store) (← fixture.journal)
      { gate with execute := fun id h => do
          let result ← (gate.execute id h).toBaseIO
          finished.resolve result
          IO.ofExcept result }
    let .bound ← second.bind alternate | throw (IO.userError "second bind")
    let .started ← second.start alternate | throw (IO.userError "second launch")
    fixture.waitFor "second-started"
    let checkOverlap := do
      let held ← store.held
      require (held.size == 2 && held.contains (handle.key, handle.dispatch.assignment) &&
        held.contains (alternate.key, alternate.dispatch.assignment)) "lost one of two charges"
      let some saved ← live.read alternate.key alternate.dispatch
        | throw (IO.userError "second launch not journaled")
      require (saved.identity == reloaded.identity peer && saved.identity != reloaded.identity binding &&
        saved.quiescence.isNone && (← reloaded.observesUnjoinedAdmission peer))
        "wrong second identity or premature join"
    checkOverlap
    require (← reloaded.observesUnjoinedAdmission binding) "first generation already joined"

    IO.FS.writeFile (fixture.root / "join-delegated") ""
    fixture.waitFor "executor-joined"
    require ((← reloaded.retire otherBinding).isNone) "a different grant borrowed terminal evidence"
    let beforeFence ← joins.get
    alterFence.set fun receipt => { receipt with binding.identity.boundary := "different executor scope" }
    require (decide ((← replacement.confirmQuiescence handle) = some .active))
      "a foreign executor's fence authorized capacity release"
    require ((← joins.get) == beforeFence) "queried join despite a foreign fence"
    alterFence.set id
    alterJoin.set fun receipt => { receipt with binding.handle.dispatch.descriptor := "different payload" }
    require (decide ((← replacement.confirmQuiescence handle) = some .active))
      "a joined receipt for different work matched the retained occurrence"
    alterJoin.set fun receipt => { receipt with fence := "different fence" }
    require (decide ((← replacement.confirmQuiescence handle) = some .active))
      "a drain observed under a different fence authorized release"
    alterJoin.set id
    let some ⟨.active, some (.ok 0)⟩ ← replacement.observe handle
      | throw (IO.userError "the replacement lost the retained result or advanced its physical phase")
    let .proposed .succeeded (.ok .committed) ← replacement.complete handle (fun reply =>
        pure (if reply.toOption == some 0 then some .succeeded else none))
      | throw (IO.userError "the replacement could not commit the recovered result")
    require (decide ((← replacement.settle handle) = .busy))
      "recovering a successful result released before confirming quiescence"
    let some managed := journal.managed | throw (IO.userError "missing execution journal")
    let some prior ← managed.read handle.key handle.dispatch | throw (IO.userError "missing claim")
    require (prior.identity == reloaded.identity binding && prior.quiescence.isNone)
      "a rejected supervisor reply recorded quiescence"
    let beforeClose ← closes.get
    let beforeJoin ← joins.get
    require (decide ((← replacement.confirmQuiescence handle) = some .quiescent))
      "the replacement did not observe the joined payload"
    require ((← closes.get) == beforeClose + 1 && (← joins.get) == beforeJoin + 1)
      "fresh confirmation did not close and join exactly once"
    let saved ← managed.read handle.key handle.dispatch
    let expected : Quiescence := ⟨reloaded.identity binding, "whole-action-joined"⟩
    require (decide ((saved.map (·.identity)) = some expected.identity))
      "the terminal observation was saved under a different identity"
    require (decide ((saved.bind (·.quiescence)) = some expected.evidence))
      "the terminal observation was discarded before releasing capacity"
    -- Offer the first supervisor's real join under the second fence.
    -- Even the fence reference and the entire dispatch agree.
    let some borrowed ← supplied.get
      | throw (IO.userError "missing first join")
    require (borrowed.reference == expected.evidence && borrowed.binding.identity == expected.identity &&
      borrowed.binding.handle == handle && borrowed.fence == "launch-fenced") "wrong source join"
    let queried ← IO.mkRef false
    let mixed := { executor with
      close := fun received => do
        require (received.handle == alternate && received.identity == reloaded.identity peer &&
          (← reloaded.observesUnjoinedAdmission peer)) "wrong second fence"
        return some ⟨received, "launch-fenced"⟩
      observeJoin := fun _ _ => do queried.set true; return some borrowed }
    let recovering ← openManagedWorker (← fixture.store) (← fixture.journal) mixed.managed
    let .bound ← recovering.bind alternate | throw (IO.userError "second reattachment")
    let some .active ← recovering.confirmQuiescence alternate
      | throw (IO.userError "borrowed a join from the older generation")
    require (← queried.get) "second worker skipped the join query"
    let .busy ← recovering.settle alternate | throw (IO.userError "crossed join released a charge")
    checkOverlap
    managerAvailable.set false
    let some ⟨.active, _⟩ ← stale.observe handle
      | throw (IO.userError "another worker's confirmation changed the stale cache")
    let .busy ← stale.settle handle | throw (IO.userError "stale active cache released the hold")
    crossed.set true
    let some .active ← stale.confirmQuiescence handle
      | throw (IO.userError "borrowed retained evidence for another occurrence")
    crossed.set false
    let beforeRead ← reads.get
    let some .quiescent ← stale.confirmQuiescence handle
      | throw (IO.userError "stale cache failed to recover the journaled evidence")
    let some .quiescent ← stale.confirmQuiescence handle
      | throw (IO.userError "cached confirmation depended on a live supervisor")
    require ((← reads.get) == beforeRead + 1)
      "expected a single retained evidence read across two confirmations"
    require ((← closes.get) == beforeClose + 1 && (← joins.get) == beforeJoin + 1)
      "replaying retained or cached confirmation called the supervisor"
    require ((← store.held).contains (handle.key, handle.dispatch.assignment))
      "confirmation alone released the recovered occurrence"
    let releases ← IO.mkRef 0
    let reconnect := fun (authority : ManagedExecution UInt64 UInt64 String UInt32) => do
      let ledger ← fixture.store
      let measured := { ledger with release := fun k assignment => do
        require (k == handle.key && assignment == handle.dispatch.assignment)
          "settlement crossed the request generation"
        releases.modify (· + 1)
        ledger.release k assignment }
      openManagedWorker measured (← fixture.journal) authority
    let wrong := { adapter with occurrence := fun _ => "other occurrence" }
    let rival ← reconnect wrong
    let .unavailable ← rival.bind handle | throw (IO.userError "borrowed another occurrence")
    let later ← reconnect adapter
    let .bound ← later.bind alternate | throw (IO.userError "alternate bind")
    let .busy ← later.settle alternate | throw (IO.userError "borrowed terminal evidence across generations")
    let .bound ← later.bind handle | throw (IO.userError "could not recover durable evidence")
    require ((← releases.get) == 0) "release before settling the recovered grant"
    let .settled true ← later.settle handle | throw (IO.userError "the joined payload's hold stayed live")
    require ((← releases.get) == 1) "missing initial ledger callback"
    let again ← reconnect adapter
    let .bound ← again.bind handle | throw (IO.userError "could not bind after release")
    let .settled false ← again.settle handle | throw (IO.userError "reattachment repeated the release")
    require ((← releases.get) == 2) "cold negative settlement skipped the ledger"
    let .bound ← again.bind handle | throw (IO.userError "cached binding lost")
    let .settled false ← again.settle handle | throw (IO.userError "cached settlement repeated release")
    require ((← releases.get) == 2) "cached negative settlement called the ledger again"
    require ((← store.held) == #[(alternate.key, alternate.dispatch.assignment)])
      "wrong generation's hold after replay"
    let revived ← Boundary.reopen fixture.boundary
    let cleanup ← openManagedWorker (← fixture.store) (← fixture.journal)
      (revived.managed fun _ => throw (IO.userError "unexpected relaunch") : ManagedExecution UInt64 UInt64 String UInt32)
    let .bound ← cleanup.bind alternate | throw (IO.userError "child reattachment")
    let .unavailable ← cleanup.start alternate | throw (IO.userError "second claim reused")
    let some .active ← cleanup.confirmQuiescence alternate | throw (IO.userError "premature join")
    let .busy ← cleanup.settle alternate | throw (IO.userError "second child lost its charge")
    require ((← revived.recoverResult peer).isNone && (← store.held) ==
      #[(alternate.key, alternate.dispatch.assignment)]) "crossed result or charge"
    IO.FS.writeFile (fixture.root / "join-second") ""
    let .ok 0 ← IO.wait finished.result! | throw (IO.userError "second child did not join")
    let some .quiescent ← cleanup.confirmQuiescence alternate
      | throw (IO.userError "second join not recovered")
    let .settled true ← cleanup.settle alternate | throw (IO.userError "second settlement")
    let unused := { alternate with key.generation := alternate.key.generation + 1 }
    store.reserve unused.key
    let .grant (.recorded (.granted _)) ← store.grant unused.key unused.dispatch.operation
        ⟨unused.dispatch.claimant, none, unused.dispatch.descriptor⟩
      | throw (IO.userError "missing unused grant")
    let .bound ← later.bind unused | throw (IO.userError "unused generation")
    let some .quiescent ← later.revoke unused | throw (IO.userError "unused revoke")
    let unusedWorker ← openManagedWorker store (← fixture.journal) wrong
    let .bound ← unusedWorker.bind unused | throw (IO.userError "unused bind")
    let .settled true ← unusedWorker.settle unused | throw (IO.userError "unused release")
    require (← store.held).isEmpty "settled capacity remained reserved"
    require (decide ((← boundary.retire binding) = some expected)) "terminal evidence changed"
    require ((← boundary.run binding (throw (IO.userError "fenced launch ran") : IO Unit)).isNone)
      "a delayed executor passed an already consumed handoff"
  finally
    IO.FS.writeFile (fixture.root / "join-payload") ""
    IO.FS.writeFile (fixture.root / "join-delegated") ""
    IO.FS.writeFile (fixture.root / "join-second") ""
    IO.FS.writeFile (fixture.root / "controller-return") ""

  let delayedKey : Key := ⟨2, 1⟩
  store.reserve delayedKey
  let .grant (.recorded (.granted _)) ← store.grant delayedKey 2 ⟨7, none, "never launched"⟩
    | throw (IO.userError "could not grant the delayed assignment")
  let some delayedDispatch ← store.dispatch delayedKey
    | throw (IO.userError "expected the delayed fixture grant")
  let delayed : Binding := ⟨delayedKey, delayedDispatch⟩
  let delayedHandle : Handle UInt64 UInt64 String := ⟨delayedKey, delayedDispatch⟩
  let delayedWorker ← openManagedWorker store journal (boundary.managed fun _ => pure ())
  let some managed := journal.managed | throw (IO.userError "expected the execution journal")
  require (decide ((← managed.claim delayedKey delayedDispatch (boundary.identity delayed)) = .acquired))
    "could not commit the permission with a delayed handoff"
  require (decide ((← delayedWorker.bind delayedHandle) = .bound))
    "could not recover the consumed permission before handoff"
  require (decide ((← delayedWorker.confirmQuiescence delayedHandle) = some .quiescent))
    "a consumed permission delayed before handoff could not retire"
  let prevented : Quiescence := ⟨boundary.identity delayed, "prevented-before-launch"⟩
  require (decide ((← boundary.retire delayed) = some prevented)) "the prevention decision was not stable"
  require ((← boundary.run delayed (throw (IO.userError "fenced launch ran") : IO Unit)).isNone)
    "the previous claimant passed a handoff permanently closed before launch"
  require (decide ((← delayedWorker.settle delayedHandle) = .settled true))
    "a permanently prevented launch kept its capacity hold"

  let interrupted : Binding := { binding with key := ⟨3, 1⟩ }
  let result ← (boundary.run interrupted (throw (IO.userError "interrupted") : IO Unit)).toBaseIO
  require (!result.isOk) "the boundary swallowed an uncertain executor failure"
  require ((← boundary.retire interrupted).isNone) "a failed executor certified physical quiescence"
  require ((← boundary.run interrupted (pure ())).isNone) "an uncertain executor could launch twice"
  -- Copy an actual successful terminal record to a different admitted occurrence.
  let terminal ← IO.FS.readBinFile (fixture.boundary / s!"{binding.occurrence}.quiescence")
  IO.FS.writeBinFile (fixture.boundary / s!"{interrupted.occurrence}.quiescence") terminal
  require ((← boundary.recoverResult interrupted).isNone)
    "a copied result authorized success for a different occurrence"
  require ((← boundary.retire interrupted).isNone)
    "a copied receipt authorized settlement for a different occurrence"

  let statusOnly : Binding := { binding with key := ⟨5, 1⟩ }
  require ((← boundary.run statusOnly (pure ())).isSome) "status-only execution did not enter"
  require ((← boundary.retire statusOnly).isSome) "an exact status-only join was not retained"
  require ((← boundary.recoverResult statusOnly).isNone) "a join alone recovered a result"
  let marker ← IO.FS.readBinFile (fixture.boundary / s!"{statusOnly.occurrence}.quiescence")
  let invalidJoin := fixture.boundary / s!"{interrupted.occurrence}.quiescence"
  IO.FS.writeBinFile invalidJoin marker
  require ((← boundary.retire interrupted).isNone)
    "a different occurrence borrowed a status-only receipt"
  IO.FS.writeFile invalidJoin "whole-action-joined"
  require ((← boundary.retire interrupted).isNone)
    "a legacy marker supplied evidence for a new admission"

  let legacy : Binding := { binding with key := ⟨6, 1⟩ }
  let admission := (Json.mkObj [
    ("request", toJson (toString legacy.key.request)),
    ("generation", toJson (toString legacy.key.generation)),
    ("assignment", toJson (toString legacy.dispatch.assignment)),
    ("operation", toJson (toString legacy.dispatch.operation)),
    ("claimant", toJson (toString legacy.dispatch.claimant)),
    ("descriptor", toJson legacy.dispatch.descriptor),
    ("decision", toJson "admitted")
  ]).compress
  let oldMarker := fixture.boundary / s!"{legacy.occurrence}.quiescence"
  IO.FS.writeFile (fixture.boundary / s!"{legacy.occurrence}.decision") admission
  IO.FS.writeFile oldMarker "whole-action-joined"
  require ((← boundary.retire legacy).isNone) "a legacy bare join supplied evidence"
  require ((← boundary.recoverResult legacy).isNone) "a legacy bare join recovered a result"
  IO.FS.writeFile oldMarker (Json.mkObj [
    ("version", toJson (1 : Nat)),
    ("scope", toJson boundary.name),
    ("admission", toJson admission),
    ("result", toJson "previously retained result")
  ]).compress
  require ((← boundary.retire legacy).isNone) "a legacy versioned join supplied evidence"
  require ((← boundary.recoverResult legacy).isNone)
    "a legacy versioned occurrence recovered a result"

  let competing : Binding := { binding with key := ⟨4, 1⟩ }
  let start ← IO.asTask (boundary.run competing (pure ())) (prio := .dedicated)
  let close ← IO.asTask (boundary.retire competing) (prio := .dedicated)
  let entered ← IO.ofExcept (← IO.wait start)
  let observed ← IO.ofExcept (← IO.wait close)
  let expected := if entered.isSome then "whole-action-joined" else "prevented-before-launch"
  let evidence : Quiescence := ⟨boundary.identity competing, expected⟩
  require (decide (observed = none ∨ observed = some evidence))
    "competing callers returned incompatible decisions"
  require (decide ((← boundary.retire competing) = some evidence))
    "the competing handoff did not retain its winning decision"
  IO.println "Recovered and settled a consumed permit after an independent executor joined its work"

  fixture.aliases false
  fixture.aliases true
  fixture.delayedHandoff .shared
  fixture.delayedHandoff .copied
  fixture.delayedHandoff .moved
  for cut in [HandoffCase.shared, .copied, .moved] do
    fixture.delayedHandoff cut true
  fixture.cancelledHandoff
  fixture.beforeAdmission

def main : List String → IO Unit
  | [mode, lean, file, sqlite, root] =>
    let fixture : Fixture := ⟨lean, file, sqlite, root⟩
    match mode with
    | "exercise" => fixture.exercise
    | "controller" => fixture.controller
    | "executor" => fixture.executor
    | "payload" | "delegated" | "second" => fixture.payload mode
    | _ => throw (IO.userError "expected exercise, controller, executor, payload, delegated, or second mode")
  | _ => throw (IO.userError "expected MODE LEAN FIXTURE SQLITE ROOT")
