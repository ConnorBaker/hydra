import Grpc
import Batteries.Tactic.OpenPrivate
import Grpc.Health
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraWorkerServer.Grpc
import HydraCompletionSQLite.Reserved
import HydraAdmissionSQLite.GrantProposalJournal
import HydraWorkerRpc.WorkerDispatch.Grpc
import HydraWorkerRpcLaws.WorkerDispatch.Grpc
import HydraWorkerServerLaws.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Controller.WorkerDispatch
open Hydra.Agent.Control (Command Evidence Reply)
open Std.Async Std.Net

-- A private structure constructor once let callers turn a raw handle into
-- a grant without observing a dispatch or recovering a winning receipt.
example (grant : Grant) : Grant := by
  fail_if_success constructor
  exact grant

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def proposal : Hydra.GrantProposal.Call UInt64 UInt64 String :=
  ⟨⟨1, 1⟩, 8, ⟨4, none, "controller profile"⟩⟩

private def evidence : Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/demo"⟩

-- An alternate client can bypass the wire decoder. Neither Observe in
-- advance may pass a pending local result to the evidence policy.
private def checkPendingReply (grant : Grant) : IO Unit := do
  for afterStart in [false, true] do
    let calls ← IO.mkRef (#[] : Array Command)
    let client : Client := { send := fun _ command => do
      calls.modify (·.push command)
      match command with
      | .bind => return .ok (.binding .bound)
      | .observe =>
        let fresh := afterStart && (← calls.get).size == 2
        return .ok (.observation (some ⟨.pending, if fresh then none else some (.ok evidence)⟩))
      | .start => return .ok (.start .unavailable)
      | _ => return .ok (.completion .abstained) }
    let accepted ← IO.mkRef false
    let .error (.unexpectedReply .observe _) ← client.advance grant (fun _ => do
        accepted.set true
        return true)
      | throw (IO.userError "advanced an inconsistent pending reply")
    let expected : Array Command :=
      if afterStart then #[.bind, .observe, .start, .observe] else #[.bind, .observe]
    require (!(← accepted.get) && (← calls.get) == expected)
      "invalid observation reached policy or a later command"

private def testBundle : IO Hydra.Store.Realization.Bundle := do
  let document : Hydra.Evaluator.DerivationJson.Document := ⟨#[
    ("demo.drv", ⟨"fixture-system", #[("out", .inputAddressed "demo")], #[], #[]⟩)
  ]⟩
  IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"/fixture", "local"⟩ "/nix/store"
    document evidence.derivationPath
    "[{\"drvPath\":\"/nix/store/demo.drv\",\"outputs\":{\"out\":\"/nix/store/demo\"}}]")

private def withServer (server : _root_.Grpc.Server) (exercise : UInt16 → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a loopback fixture socket")
    -- Register each accept before the corresponding client can connect.
    let first ← listener.accept.asTask
    let peer ← IO.asTask (prio := .dedicated) (do
      let mut next := first
      repeat
        let socket ← Async.ofAsyncTask next
        next ← listener.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
          finally
            socket.close : Async Unit).block
    try exercise address.port finally IO.cancel peer
  finally
    listener.close

private def withChannel (port : UInt16) (exercise : Hydra.Transport.Grpc.UnaryChannel → IO α) : IO α := do
  let channel ← _root_.Grpc.Channel.connectH2c "127.0.0.1" port
  try exercise ⟨← channel.get, channel.host⟩ finally _root_.Grpc.Channel.close channel

private def withClient (port : UInt16) (exercise : Client → IO α) : IO α :=
  withChannel port fun channel => exercise (.onChannel channel)

private def cutAfter (client : Client) (operation : Command)
    (delivered : Reply → Bool) (onDrop : BaseIO Unit := pure ()) : Client where
  send handle command := do
    let result ← client.send handle command
    if command == operation && result.toOption.any delivered then
      onDrop
      return .error (.unobserved (IO.userError "fixture discarded the exact native reply"))
    return result

private def waitingReport (client : Client) (grant : Grant) : IO Unit := do
  for _ in [:400] do
    match ← client.advance grant (fun _ => pure false) with
    | .ok (.observed (some ⟨.active, some (.ok actual)⟩) none none) =>
      require (actual == evidence) "observed a different named output"
      return
    | .ok (.observed (some ⟨.active, none⟩) none none) => IO.sleep 10
    | _ => throw (IO.userError "advance lost the active attempt or started it twice")
  throw (IO.userError "worker did not finish its local fixture result")

private def reopen (sqlite database : System.FilePath) : IO (ReservedStore × Grant) := do
  let store ← ReservedSQLite.openStore sqlite database "worker-controller" 1
  let journal ← Hydra.Controller.SQLiteGrantProposalJournal.openJournal sqlite database "controller"
  let .pending prepared ← journal.lookup proposal.key proposal.operation
    | throw (IO.userError "expected the durable original proposal with its lost grant reply")
  let .granted grant ← recover store prepared | throw (IO.userError "could not recover the exact grant")
  require (decide (grant.handle.dispatch.descriptor = proposal.request.descriptor ∧
    grant.handle.dispatch.operation = proposal.operation ∧
    grant.handle.dispatch.claimant = proposal.request.claimant)) "recovery changed the exact proposal"
  return (store, grant)

private def exercise (sqlite database : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openStore sqlite database "worker-controller" 1
  let launches ← Hydra.Agent.Recovery.openSQLite sqlite database
  let journal ← Hydra.Controller.SQLiteGrantProposalJournal.openJournal sqlite database "controller"
  let .pending ← journal.prepare proposal | throw (IO.userError "could not durably prepare the fixture grant")
  store.reserve proposal.key
  let .unobserved ← recover store proposal
    | throw (IO.userError "an unsubmitted proposal became a grant")
  let .grant (.recorded (.granted _)) ← store.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "could not grant the fixture proposal")
  let .refused _ ← recover store { proposal with request := { proposal.request with descriptor := "other" } }
    | throw (IO.userError "recovery accepted a conflicting proposal")

  let release ← IO.Promise.new (α := Unit)
  let launchesObserved ← IO.mkRef (0 : Nat)
  let trustedDrain ← IO.mkRef false
  let worker ← openWorker store (fun _ => do
    launchesObserved.modify (· + 1)
    IO.wait release.result!
    testBundle) (fun _ => trustedDrain.get) (some launches)
  let eligible ← IO.mkRef false
  let checks ← IO.mkRef (0 : Nat)
  let worker := worker.withLaunchCheck fun _ => do
    checks.modify (· + 1)
    eligible.get
  let server := Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
    (· == proposal.request.descriptor)
  try
    withServer server fun port => do
      let some initial ← current store proposal.key | throw (IO.userError "expected current held grant")
      checkPendingReply initial
      withChannel port fun channel => do
        let wrongScope := String.ofList (List.replicate 64 'a')
        let wrongScopeClient := Client.viaGrpc channel.call wrongScope
        let .error .scopeRejected ← wrongScopeClient.send initial.handle .bind
          | throw (IO.userError "scope refusal lost its logical outcome")
      withClient port fun client => do
        let mismatched := { initial.handle with dispatch := { initial.handle.dispatch with descriptor := "different" } }
        let .error .launchRejected ← client.send mismatched .bind
          | throw (IO.userError "launch refusal lost its logical outcome")
        let .ok (.observed (some ⟨.pending, none⟩) (some .unavailable) none) ←
            client.advance initial (fun _ => pure true)
          | throw (IO.userError "failed launch preflight advanced a pending permission")
        let handle := initial.handle
        let other := { handle with dispatch := { handle.dispatch with claimant := handle.dispatch.claimant + 1 } }
        let .ok (.binding .conflict) ← client.send other .bind
          | throw (IO.userError "a different claimant recovered the live binding")
        let .ok (.start .unavailable) ← client.send other .start
          | throw (IO.userError "a different claimant could exercise the pending permission")
        require ((← checks.get) == 1 && (← launchesObserved.get) == 0)
          "refusal or mismatched binding performed unexpected work"
        require ((← store.held).contains (handle.key, handle.dispatch.assignment))
          "preflight refusal discharged the reservation"
        let .unrecorded ← launches.read handle.key handle.dispatch
          | throw (IO.userError "preflight refusal consumed or retired the durable launch permission")
      let (_, retry) ← reopen sqlite database
      eligible.set true
      withClient port fun client => do
        let interrupted := cutAfter client .start (· == .start .started)
        let .error (.command .start (.unobserved _)) ← interrupted.advance retry (fun _ => pure false)
          | throw (IO.userError "start did not expose a lost reply")

      let (_, replacement) ← reopen sqlite database
      require (decide (replacement.handle = initial.handle)) "replacement changed the grant handle"
      withClient port fun client => do
        let .ok (.observed (some ⟨.active, none⟩) none none) ←
            client.advance replacement (fun _ => pure true)
          | throw (IO.userError "replacement did not observe the already accepted launch")
        let .ok (.start .existing) ← client.send replacement.handle .start
          | throw (IO.userError "exact replay did not observe the active launch")
        let .claimed ← launches.read replacement.handle.key replacement.handle.dispatch
          | throw (IO.userError "lost start reply did not leave a consumed permission")
        release.resolve ()
        waitingReport client replacement
        let interrupted := cutAfter client (.complete evidence) (· == .completion (.decided .committed))
        let .error (.command (.complete _) (.unobserved _)) ←
            interrupted.advance replacement (fun actual => pure (actual == evidence))
          | throw (IO.userError "completion did not expose a lost reply")

      let (reopened, terminal) ← reopen sqlite database
      require ((← current reopened proposal.key).isNone) "a terminal grant remained runnable"
      require ((← reopened.read proposal.key) == .terminal .succeeded) "the first completion did not commit"
      withClient port fun client => do
        let .ok (.observed _ none (some (.decided .alreadyCommitted))) ←
            client.advance terminal (fun actual => pure (actual == evidence))
          | throw (IO.userError "exact completion replay did not recover the winning decision")
        let commands ← IO.mkRef (#[] : Array Command)
        let observed : Client := { send := fun handle command => do
          commands.modify (·.push command)
          client.send handle command }
        let .ok (.unconfirmed (some .stopping)) ← observed.retire terminal
          | throw (IO.userError "logical completion was treated as physical quiescence")
        require (!(← commands.get).contains .settle) "controller sent settlement without positive evidence"
        require ((← reopened.held).contains (terminal.handle.key, terminal.handle.dispatch.assignment))
          "the unconfirmed grant released its hold"
        trustedDrain.set true
        let interrupted := cutAfter client .settle (· == .settlement (.settled true))
        let .error (.command .settle (.unobserved _)) ← interrupted.retire terminal
          | throw (IO.userError "settlement did not expose a lost reply")
      let (reopened, settled) ← reopen sqlite database
      withClient port fun client => do
        let .ok (.settlement (.settled false)) ← client.retire settled
          | throw (IO.userError "settlement replay did not confirm the release")
        let .ok (.binding .bound) ← client.send settled.handle .bind
          | throw (IO.userError "the settled binding could not be recovered")
        let .ok (.start .unavailable) ← client.send settled.handle .start
          | throw (IO.userError "rebinding a settled dispatch rearmed its launch")
      require ((← checks.get) == 2) "launch checks ran outside fresh attempts"
      require ((← reopened.held).isEmpty) "the confirmed retirement kept the exact hold charged"
      require ((← launchesObserved.get) == 1) "more than one physical action started"
  finally
    release.resolve ()
  IO.println "Native worker dispatch recovered lost start, completion, and settlement replies"

private def scopedLedger (sqlite database : System.FilePath) :
    IO (ReservedStore × Hydra.Agent.Recovery.Journal UInt64 UInt64 String) := do
  let store ← ReservedSQLite.openStore sqlite database "worker-controller" 1
  let some lineage := store.lineage | throw (IO.userError "missing SQLite ledger identity")
  Hydra.Agent.ReservationScope.prepareSQLite sqlite database .scalar lineage
  let launches ← Hydra.Agent.Recovery.openSQLite sqlite database (some lineage)
  store.reserve proposal.key
  let .grant (.recorded (.granted 0)) ← store.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "could not grant the scoped test dispatch")
  return (store, launches)

private def activate (sqlite database : System.FilePath) : IO String := do
  discard <| SQLiteHistory.query sqlite database
    "INSERT INTO hydra_native_worker_scope VALUES (1, randomblob(32));"
  let some scope ← Hydra.Agent.ReservationScope.readSQLite sqlite database
    | throw (IO.userError "missing activated worker scope")
  return scope

-- Two ledgers have identical dispatches. A revoked an unused permission,
-- while B is still running. Switch A's path during the actual release, then
-- issue commands under both wire identities against A's live cache.
private def switchedLedger (sqlite root : System.FilePath) : IO Unit := do
  let a := root / "a"
  let b := root / "b"
  let db := a / "ledger"
  IO.FS.createDirAll a
  IO.FS.createDirAll b
  let (store, journal) ← scopedLedger sqlite db
  let (other, otherJournal) ← scopedLedger sqlite (b / "ledger")
  let scopeB ← activate sqlite (b / "ledger")
  let some grant ← current store proposal.key | throw (IO.userError "missing scoped dispatch")
  let handle := grant.handle
  require ((← other.dispatch proposal.key) == some handle.dispatch) "fixture dispatches differ"
  let some lineage := store.lineage | throw (IO.userError "missing first ledger identity")
  let wrongMode ← (Hydra.Agent.Recovery.isEnabledSQLite sqlite (b / "ledger") (some lineage)).toBaseIO
  require (!wrongMode.isOk) "another ledger supplied the durable launch mode"
  let mixed ← (openWorker store (fun _ => testBundle) (fun _ => pure false) (some otherJournal)).toBaseIO
  require (!mixed.isOk) "worker opened with another ledger's journal"
  let switched ← IO.mkRef false
  let switching := { store with release := fun key assignment => do
    unless ← switched.get do
      IO.FS.rename a (root / "saved")
      IO.FS.rename b a
      switched.set true
    store.release key assignment }
  let worker ← openWorker switching (fun _ => testBundle) (fun _ => pure false) (some journal)
  let server := Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
    (· == proposal.request.descriptor)
    (some ⟨Hydra.Agent.ReservationScope.observeSQLite sqlite db .scalar, proposal.request.claimant⟩)
  let release ← IO.Promise.new (α := Unit)
  let started ← IO.Promise.new (α := Unit)
  let running ← openWorker other (fun _ => do
    started.resolve ()
    IO.wait release.result!
    testBundle) (fun _ => pure false) (some otherJournal)
  try
    withServer server fun port => withChannel port fun channel => do
      let .ok (.binding .bound) ← (Client.onChannel channel).send handle .bind
        | throw (IO.userError "legacy worker did not bind before route activation")
      let scopeA ← activate sqlite db
      require (scopeA != scopeB) "fixture route tokens unexpectedly identical"
      let routeA := Client.viaGrpc channel.call scopeA
      let routeB := Client.viaGrpc channel.call scopeB
      let .error .scopeRejected ← routeB.send handle .bind
        | throw (IO.userError "worker accepted a foreign scope before substitution")
      let .ok (.phase (some .quiescent)) ← routeA.send handle .revoke
        | throw (IO.userError "same-ledger activation lost the original binding")
      let .bound ← running.bind handle | throw (IO.userError "B bind failed")
      let .started ← running.start handle | throw (IO.userError "B start failed")
      IO.wait started.result!
      let .error (.unobserved _) ← routeA.send handle .settle
        | throw (IO.userError "release followed a path change after authorization")
      require (← switched.get) "the settlement request never reached the release operation"
      let commands : List Command := [.bind, .start, .observe, .revoke, .confirmQuiescence, .complete evidence, .settle]
      for route in [routeA, routeB] do
        for command in commands do
          let .error .scopeRejected ← route.send handle command
            | throw (IO.userError "worker served a substituted reservation ledger")
      require (!(← (worker.observe handle).toBaseIO).isOk) "local cache followed a ledger change"
      let reached ← ReservedSQLite.openStore sqlite db "worker-controller" 1
      let reachedJournal ← Hydra.Agent.Recovery.openSQLite sqlite db
      require ((← reached.held).contains (handle.key, handle.dispatch.assignment))
        "a live action lost its hold to another worker's quiescence"
      let .claimed ← reachedJournal.read handle.key handle.dispatch
        | throw (IO.userError "a live claim was retired on the substituted ledger")
      IO.FS.rename a b
      IO.FS.rename (root / "saved") a
      let .ok (.observation (some ⟨.quiescent, none⟩)) ← routeA.send handle .observe
        | throw (IO.userError "original ledger did not recover after restoration")
      let .ok (.settlement (.settled true)) ← routeA.send handle .settle
        | throw (IO.userError "settlement did not recover on the restored ledger")
      let .ok (.settlement (.settled false)) ← routeA.send handle .settle
        | throw (IO.userError "settlement replay released another hold")
      require (← store.held).isEmpty "the original hold remained charged"
      let some ⟨.active, none⟩ ← running.observe handle | throw (IO.userError "B no longer active")
      require ((← other.held) == #[(handle.key, handle.dispatch.assignment)])
        "settlement of the original ledger released the live dispatch on the other ledger"
  finally release.resolve ()
  IO.println "Worker refused scope substitution before observation and during release"

-- Three workers share a launch journal. B and C bind before A consumes
-- the permission. Their caches can still report pending after that start.
-- Recover the exact grant through B after losing A's positive Start reply.
private def overlappingCaches (sqlite database : System.FilePath) (managed : Bool) : IO Unit := do
  let (store, journal) ← scopedLedger sqlite database
  let scope ← activate sqlite database
  let some grant ← current store proposal.key | throw (IO.userError "missing overlapping grant")
  let count ← IO.mkRef (0 : Nat)
  let execute := fun (_ : Hydra.Agent.Control.DispatchHandle) => do
    count.modify (· + 1)
    testBundle
  let reportDrain ← IO.mkRef false
  let boundary : ManagedExecution UInt64 UInt64 String Hydra.Store.Realization.Bundle := {
    scope := "managed-dispatch-fixture"
    occurrence := fun h => s!"{h.key.request}:{h.key.generation}:{h.dispatch.assignment}"
    execute := fun _ => execute
    quiesce := fun id _ => do
      return if ← reportDrain.get then some ⟨id, "fixture joined"⟩ else none }
  let make := if managed then openManagedWorker store journal boundary
    else openWorker store execute (fun _ => pure false) (some journal)
  let a ← make
  let b ← make
  let c ← make
  let .bound ← c.bind grant.handle | throw (IO.userError "C did not bind the pending grant")
  require (a.ledgerIdentity.isSome && a.ledgerIdentity == b.ledgerIdentity) "different worker pins"
  let serve := fun worker => Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
    (· == proposal.request.descriptor)
    (some ⟨Hydra.Agent.ReservationScope.observeSQLite sqlite database .scalar, proposal.request.claimant⟩)
  withServer (serve a) fun portA => withServer (serve b) fun portB =>
    withChannel portA fun channelA => withChannel portB fun channelB => do
      let first := Client.viaGrpc channelA.call scope
      let second := Client.viaGrpc channelB.call scope
      let .ok (.binding .bound) ← second.send grant.handle .bind
        | throw (IO.userError "B did not bind the pending grant")
      let cut := cutAfter first .start (· == .start .started)
      let .error (.command .start (.unobserved _)) ← cut.advance grant (fun _ => pure false)
        | throw (IO.userError "did not interrupt the first start")
      waitingReport first grant
      let .granted retry ← recover store proposal | throw (IO.userError "no grant after start")
      require (retry.handle == grant.handle) "recovery changed dispatch"
      let .ok (.observed (some ⟨.pending, none⟩) (some .unavailable) none) ←
          second.advance retry (fun _ => pure false)
        | throw (IO.userError "B did not retain its pending cache and refuse the consumed start")
      let .ok (.observed (some ⟨.active, some (.ok _)⟩) none (some (.decided .committed))) ←
          first.advance retry (fun result => pure (result == evidence))
        | throw (IO.userError "A did not commit its exact result")
      require ((← store.read proposal.key) == .terminal .succeeded) "missing logical resolution"
      let .ok (.observation (some ⟨.pending, none⟩)) ← second.send retry.handle .observe
        | throw (IO.userError "expected B's earlier cache even after A committed")
      let .claimed ← journal.read retry.handle.key retry.handle.dispatch
        | throw (IO.userError "the original consumed permission changed")
      if managed then
        let .ok (.phase (some .pending)) ← second.send retry.handle .revoke
          | throw (IO.userError "managed retirement changed B's stale pending phase")
        let .retiredClaimed ← journal.read retry.handle.key retry.handle.dispatch
          | throw (IO.userError "B's pending reply concealed a missing retirement")
        let .ok (.unconfirmed (some .pending)) ← second.retire retry
          | throw (IO.userError "B confirmed A's managed execution without boundary evidence")
      else
        let .ok (.unconfirmed none) ← second.retire retry
          | throw (IO.userError "B treated the consumed permission as unused")
      let .ok (.settlement .busy) ← second.send retry.handle .settle
        | throw (IO.userError "B could settle A's attempt without quiescence")
      require ((← count.get) == 1) "overlapping bindings executed more than once"
      require ((← store.held) == #[(retry.handle.key, retry.handle.dispatch.assignment)])
        "the charge was lost without independent quiescence"
      if managed then
        -- The only fixture action has returned. Supply its boundary observation
        -- separately from the logical completion and inspect the retained proof.
        reportDrain.set true
        let h := retry.handle
        let .ok (.phase (some .quiescent)) ← second.send h .confirmQuiescence
          | throw (IO.userError "B could not confirm the exact claim from pending")
        let some claims := journal.managed | throw (IO.userError "missing managed journal")
        let some claim ← claims.read h.key h.dispatch | throw (IO.userError "missing managed claim")
        require (claim.identity == boundary.identity h && claim.quiescence == some "fixture joined" &&
          (← store.held) == #[(h.key, h.dispatch.assignment)]) "confirmation lost evidence or charge"
        let .ok (.settlement (.settled true)) ← second.send h .settle
          | throw (IO.userError "B did not release the confirmed hold")
        require (← store.held).isEmpty "B reported a release without dropping the charge"
        let some ⟨.pending, none⟩ ← c.observe h | throw (IO.userError "C's cache changed phase")
        let .unavailable ← c.start h | throw (IO.userError "C rearmed the retired dispatch")
        reportDrain.set false
        let some .quiescent ← c.confirmQuiescence h | throw (IO.userError "lost retained evidence")
        let .settled false ← c.settle h | throw (IO.userError "duplicate settlement")
        require ((← store.held).isEmpty && (← count.get) == 1) "unexpected charge or duplicate action"
  if managed then IO.println "Stale managed workers recovered one confirmed settlement without relaunching"
  else IO.println "Overlapping worker caches reported active and pending under one consumed grant"

-- Seed a checked historical receipt without relying on a live Nix store.
-- Withhold a decoded historical reply above the transport. A second
-- worker with an empty cache must read the receipt on a new connection.
open Hydra.Agent Lean in
private def replayCompletion (sqlite database : System.FilePath) : IO Unit := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database "replay" 1
  let some pin := store.lineage | throw (IO.userError "missing evidenced ledger pin")
  ReservationScope.prepareSQLite sqlite database .evidenced pin
  discard <| SQLiteHistory.query sqlite database
    "INSERT INTO hydra_native_worker_evidenced_scope VALUES (1, randomblob(32));"
  let launches ← Recovery.openEvidenceSQLite sqlite database (some pin)
  let authority : Hydra.Agent.Grpc.RouteAuthority :=
    ⟨ReservationScope.observeSQLite sqlite database .evidenced, proposal.request.claimant⟩
  let (_, some scope) ← authority.read | throw (IO.userError "missing evidenced activation")
  let descriptor ← IO.ofExcept (LaunchDescriptor.encode ⟨"demo", evidence.derivationPath,
    evidence.outputName, some evidence.outputPath, some "/nix/store", some "local", some "local"⟩)
  let job := { proposal with request := { proposal.request with descriptor } }
  store.reserve job.key
  let .grant (.recorded (.granted 0)) ← store.grant job.key job.operation job.request
    | throw (IO.userError "missing evidenced grant")
  let .granted grant ← recover store job | throw (IO.userError "could not recover evidenced grant")
  let h := grant.handle
  let binding := Json.mkObj [("request", toJson h.key.request), ("generation", toJson h.key.generation),
    ("operation", toJson h.dispatch.operation), ("claimant", toJson h.dispatch.claimant),
    ("assignment", toJson h.dispatch.assignment), ("descriptor", toJson descriptor)]
  let result : NativeResult.Result := ⟨evidence.derivationPath, evidence.outputName, "local",
    "/nix/store", evidence.outputPath, "sha256-fixture", 1⟩
  let bytes := (Json.mkObj [("version", toJson 2), ("binding", binding),
    ("result", toJson result),
    ("closureSha256", toJson (String.ofList (List.replicate 64 '0')))]).compress.toUTF8
  let some receipt := NativeResult.read h bytes | throw (IO.userError "invalid fixture receipt")
  -- Only the controller changes. Drop a checked Start reply, then recover
  -- the original proposal and use a new connection to the same live cache.
  let runs ← IO.mkRef (0 : Nat)
  let live ← openWorker store (fun handle => do
    require (handle == h) "launched a different dispatch"
    runs.modify (· + 1)
    testBundle) (fun _ => pure false) (some launches)
  let reads ← IO.mkRef (#[] : Array (Key × Evidenced.Observation ByteArray))
  let installed := Hydra.Agent.Grpc.registerEvidenced (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
    live (fun key => do
      let value ← store.read key
      reads.modify (·.push (key, value))
      return value) "/unused" (· == descriptor) (some authority)
  withServer installed fun port => do
    withChannel port fun channel => do
      let client := Client.viaGrpc channel.call scope
      let dropped ← IO.mkRef false
      let .error (.command .start (.unobserved _)) ←
          (cutAfter client .start (· == .start .started) (dropped.set true)).advance grant (fun _ => pure false)
        | throw (IO.userError "lost Start reply was not exposed")
      require (← dropped.get) "missing checked Start emission"
    let replacement ← ReservedSQLite.openEvidenceStore sqlite database "replay" 1
    let .granted retry ← recover replacement job | throw (IO.userError "lost the winning receipt")
    require (retry.handle == h) "replacement selected another dispatch"
    let .refused _ ← recover replacement { job with request.descriptor := "other" }
      | throw (IO.userError "changed work recovered the original grant")
    withChannel port fun channel => do
      let probes ← IO.mkRef (#[] : Array ByteArray)
      let client := Client.viaGrpc (fun service method body => do
        probes.modify (·.push body)
        channel.call service method body) scope
      -- Lose one active observation after the listener has answered it.
      let dropped ← IO.mkRef false
      let cut := cutAfter client .observe (fun
        | .observation (some ⟨.active, _⟩) => true
        | _ => false) (dropped.set true)
      let .error (.command .observe (.unobserved _)) ← cut.advance retry (fun _ => pure false)
        | throw (IO.userError "lost intermediate observation was not exposed")
      require (← dropped.get) "missing checked Observe emission"
      waitingReport client retry
      let attempts ← probes.get
      require (attempts.size >= 4 && attempts.size % 2 == 0) "missing repeated probes"
      for i in [:attempts.size] do
        let cmd : Hydra.Agent.Control.Command := if i % 2 == 0 then .bind else .observe
        require (attempts[i]! == Hydra.Agent.Grpc.encodeRequest ⟨h, cmd⟩ scope)
          "unexpected invocation between launch and replacement replay"
      -- Seed a terminal success at this cut, independently of the process cache.
      let .committed ← store.resolve h.key h.dispatch.claimant h.dispatch.assignment (.succeeded receipt.encode)
        | throw (IO.userError "missing first commit")
    withChannel port fun channel => do
      let sent ← IO.mkRef (#[] : Array ByteArray)
      let client := Client.viaGrpc (fun service method body => do
        sent.modify (·.push body)
        channel.call service method body) scope
      let .granted recovered ← recover replacement job
        | throw (IO.userError "terminal success erased its original grant")
      let .ok (.observed (some ⟨.active, some (.ok output)⟩) none (some (.decided .alreadyCommitted))) ←
          client.advance recovered (fun e => pure (e == evidence))
        | throw (IO.userError "missing positive replacement observation")
      let commands : Array Hydra.Agent.Control.Command := #[.bind, .observe, .complete evidence]
      let encoded := commands.map fun cmd => Hydra.Agent.Grpc.encodeRequest ⟨h, cmd⟩ scope
      require (recovered.handle == h && output == evidence && (← sent.get) == encoded &&
        (← runs.get) == 1 && (← reads.get) == #[(h.key, .terminal (.succeeded bytes))] &&
        (← replacement.held) == #[(h.key, h.dispatch.assignment)])
        "replay changed the launch, report, receipt or hold"
  let seen ← IO.mkRef (#[] : Array (Key × Evidenced.Observation ByteArray))
  let expected : Key × Evidenced.Observation ByteArray := (h.key, .terminal (.succeeded bytes))
  for lost in [true, false] do
    let reopened ← ReservedSQLite.openEvidenceStore sqlite database "replay" 1
    let worker ← openWorker reopened (fun _ => throw (IO.userError "unexpected launch"))
      (fun _ => pure false) (some launches)
    let server := Hydra.Agent.Grpc.registerEvidenced (_root_.Grpc.Health.register _root_.Grpc.Server.empty)
      worker (fun key => do
        let value ← reopened.read key
        seen.modify (·.push (key, value))
        return value) "/unused"
      (· == descriptor) (some authority)
    withServer server fun port => withChannel port fun channel => do
      let client := Client.viaGrpc channel.call scope
      let .ok (.observation none) ← client.send h .observe
        | throw (IO.userError "test needs an empty cache")
      let .ok (.unbound .unavailable) ← client.advance grant (fun _ => pure true)
        | throw (IO.userError "cold cache reproduced a live advance")
      let cmd : Hydra.Agent.Control.Command := .complete evidence
      if lost then
        let observed ← IO.mkRef (none : Option Reply)
        let counted : Client := ⟨fun handle command => do
          let reply ← client.send handle command
          observed.set reply.toOption
          return reply⟩
        let interrupted := cutAfter counted cmd (· == .completion (.decided .alreadyCommitted))
        let .error (.unobserved _) ← interrupted.send h cmd
          | throw (IO.userError "unexpected first completion response")
        require ((← observed.get) == some (.completion (.decided .alreadyCommitted)) &&
          (← seen.get) == #[expected]) "missing historical answer before the cut"
      else
        let foreign := Client.viaGrpc channel.call (if scope.front == 'a' then
          String.ofList (List.replicate 64 'b') else String.ofList (List.replicate 64 'a'))
        let .error .scopeRejected ← foreign.send h cmd | throw (IO.userError "foreign activation accepted")
        let wrong := { h with dispatch := { h.dispatch with claimant := h.dispatch.claimant + 1 } }
        let .error .scopeRejected ← client.send wrong cmd | throw (IO.userError "foreign claimant accepted")
        require ((← seen.get) == #[expected]) "denied command reached historical lookup"
        let stale := { h with dispatch := { h.dispatch with assignment := h.dispatch.assignment + 1 } }
        let .ok (.completion .unknown) ← client.send stale cmd
          | throw (IO.userError "another assignment recovered the result")
        let .ok (.completion (.decided .conflict)) ← client.send h
            (.complete { evidence with outputPath := "/nix/store/other" })
          | throw (IO.userError "changed echo recovered the result")
        let .ok (.completion (.decided .alreadyCommitted)) ← client.send h cmd
          | throw (IO.userError "missing retry on the replacement worker")
        require ((← seen.get) == Array.replicate 4 expected) "unexpected historical reads"
  require ((← store.read h.key) == .terminal (.succeeded bytes) &&
    (← store.held) == #[(h.key, h.dispatch.assignment)]) "replay changed the record or settled the hold"

-- Lose a settlement reply after the server returned or interrupt the
-- release callback just after SQLite committed. Only the latter leaves
-- the cache without a settled tombstone.
private def settlementCut (sqlite database : System.FilePath) (interrupt : Bool) : IO Unit := do
  let store ← ReservedSQLite.openEvidenceStore sqlite database "retirement" 1
  store.reserve proposal.key
  let .grant (.recorded (.granted _)) ← store.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "missing settlement grant")
  let .granted grant ← recover store proposal | throw (IO.userError "missing recovered settlement grant")
  let calls ← IO.mkRef (#[] : Array Bool)
  let counted := { store with release := fun key assignment => do
    let released ← store.release key assignment
    calls.modify (·.push released)
    if interrupt && released then throw (IO.userError "lost ledger reply")
    return released }
  let worker ← openWorker counted (fun _ => throw (IO.userError "unexpected launch")) (fun _ => pure false)
  let server := Hydra.Agent.Grpc.registerEvidenced _root_.Grpc.Server.empty worker store.read "/unused"
    (· == proposal.request.descriptor)
  withServer server fun port => do
    let remembered ← IO.mkRef (none : Option Reply)
    withClient port fun client => do
      let first : Client := ⟨fun h command => do
        let reply ← client.send h command
        if command == .settle then
          remembered.set reply.toOption
          return .error (.unobserved (IO.userError "lost settlement reply"))
        return reply⟩
      let .error (.command .settle (.unobserved _)) ← first.retire grant
        | throw (IO.userError "lost reply reported a retirement")
    require ((← remembered.get).isNone == interrupt) "release interruption returned a settlement reply"
    require ((← store.held).isEmpty && (← calls.get) == #[true])
      "the lost reply did not follow a successful release"
    let .granted retry ← recover store proposal | throw (IO.userError "lost the exact dispatch")
    withClient port fun client => do
      unless interrupt do
        let some prior ← remembered.get | throw (IO.userError "missing native settlement receipt")
        -- Returning the old reply hides the absence of a second server invocation.
        let stale : Client := ⟨fun h command => do
          if command == .settle then return .ok prior
          client.send h command⟩
        let .ok (.settlement (.settled true)) ← stale.retire retry
          | throw (IO.userError "expected the old positive reply to fit the same grant")
      for _ in [:2] do
        let .ok (.settlement (.settled false)) ← client.retire retry
          | throw (IO.userError "a retry reported a second release")
      let expected := if interrupt then #[true, false] else #[true]
      require ((← calls.get) == expected && (← store.held).isEmpty)
        "cache hit and callback retry were confused"

-- Keep both the request and the reply payload of each real unary call.
private def withPendingWorker (sqlite db : System.FilePath) (scope : String)
    (exercise : String → Grant → Client → IO.Ref (Array (ByteArray × ByteArray)) → IO Unit) :
    IO Unit := do
  let (store, journal) ← scopedLedger sqlite db
  let some pin := store.lineage | throw (IO.userError "missing worker lineage")
  discard <| SQLiteHistory.query sqlite db
    s!"INSERT INTO hydra_native_worker_scope VALUES (1, X'{scope}');"
  let some grant ← current store proposal.key | throw (IO.userError "missing worker grant")
  let worker ← openWorker store (fun _ => throw (IO.userError "unexpected launch"))
    (fun _ => pure false) (some journal)
  let server := Hydra.Agent.Grpc.register _root_.Grpc.Server.empty worker
    (· == proposal.request.descriptor)
    (some ⟨Hydra.Agent.ReservationScope.observeSQLite sqlite db .scalar, proposal.request.claimant⟩)
  let seen ← IO.mkRef (#[] : Array (ByteArray × ByteArray))
  withServer server fun port => withChannel port fun channel => do
    let rpc := Client.viaGrpc (fun srv method bytes => do
      let reply ← channel.call srv method bytes
      seen.modify (·.push (bytes, reply.message))
      return reply) scope
    let .none ← worker.observe grant.handle | throw (IO.userError "pre-existing binding")
    let .ok (.binding .bound) ← rpc.send grant.handle .bind | throw (IO.userError "initial bind failed")
    let pending : IO Unit := do
      let .ok (.observation (some ⟨.pending, none⟩)) ← rpc.send grant.handle .observe
        | throw (IO.userError "expected a pending binding")
    pending
    exercise pin.identity grant rpc seen
    pending
  require ((← store.held).size == 1) "a refused Start changed the charge"

-- Deliberately reuse the activation token on independent histories.
-- Only the local client refuses Start. Neither server receives it.
private def crossedRebind (sqlite root : System.FilePath) : IO Unit := do
  IO.FS.createDirAll root
  let scope := String.ofList (List.replicate 64 'c')
  withPendingWorker sqlite (root / "first") scope fun x grant left first =>
    withPendingWorker sqlite (root / "second") scope fun y other right second => do
      require (x != y && grant.handle == other.handle) "expected equal dispatches on distinct histories"
      let baseline ← first.get
      require (baseline.size == 2 && baseline == (← second.get)) "initial payloads differed"
      for cross in [false, true] do
        first.set #[]
        second.set #[]
        let guarded : Client := ⟨fun h op => do
          if op == .start then return .error (.unobserved (IO.userError "route withheld"))
          if cross && op == .observe then return ← right.send h op
          left.send h op⟩
        let .error (.command .start (.unobserved _)) ← guarded.advance grant (fun _ => pure false)
          | throw (IO.userError "expected a local Start refusal")
        require (((← first.get) ++ (← second.get)) == baseline &&
          (← second.get).size == (if cross then 1 else 0)) "unexpected Bind and Observe exchange"

def main : List String → IO Unit
  | [sqlite, database] => do
    replayCompletion sqlite (database ++ ".worker-replay")
    exercise sqlite database
    settlementCut sqlite (database ++ ".worker-lost") false
    settlementCut sqlite (database ++ ".worker-interrupted") true
    crossedRebind sqlite (database ++ ".worker-rebind")
    switchedLedger sqlite (database ++ ".worker-swap")
    overlappingCaches sqlite (database ++ ".worker-overlap") false
    overlappingCaches sqlite (database ++ ".worker-managed") true
  | _ => throw (IO.userError "expected SQLITE DATABASE")
