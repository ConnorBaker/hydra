import HydraCompletionSQLite.History
import HydraCompletionSQLite.ResourceReserved
import HydraQueue.NamedRealizationConsumer
import HydraSystemLaws.Queue.NamedRealizationConsumer.CompletionCut
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope

/-! Exercise both sides of the guarded comparison through the scoped
client, installed worker handler, and named SQLite authority. Invoke the
registered unary callback directly to choose where delivery fails. -/

open Hydra.Agent Hydra.Agent.Control Hydra.Agent.ExecutionAuthority Hydra.Completion
open Hydra.Controller.WorkerDispatch
open Hydra.Controller.NamedRealizationConsumer

private def require (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

private def evidence : Evidence := ⟨"/nix/store/demo.drv", "out", "/nix/store/demo"⟩

private def bundle : IO Hydra.Store.Realization.Bundle := do
  let document : Hydra.Evaluator.DerivationJson.Document := ⟨#[
    ("demo.drv", ⟨"fixture-system", #[("out", .inputAddressed "demo")], #[], #[]⟩)
  ]⟩
  IO.ofExcept (Hydra.Store.Realization.observeBuild ⟨"/fixture", "local"⟩ "/nix/store"
    document evidence.derivationPath
    "[{\"drvPath\":\"/nix/store/demo.drv\",\"outputs\":{\"out\":\"/nix/store/demo\"}}]")

private def waitForResult (client : Client) (grant : Grant) : IO Unit := do
  let .ok (.observed (some ⟨.active, _⟩) (some .started) none) ← client.advance grant (fun _ => pure false)
    | throw (IO.userError "the exact grant did not start")
  for _ in [:200] do
    match ← client.advance grant (fun _ => pure false) with
    | .ok (.observed (some ⟨.active, some (.ok result)⟩) none none) =>
      require (result == evidence) "the worker observed different evidence"
      return
    | .ok (.observed (some ⟨.active, none⟩) none none) => IO.sleep 10
    | _ => throw (IO.userError "lost the active attempt while waiting for its result")
  throw (IO.userError "the worker never observed its local result")

private def retireTerminal (sqlite database : System.FilePath) (id : Identity)
    (store : ResourceReservation.Store) (transport : ScopedTransport) (quiet : IO.Ref Bool)
    (proposal : Hydra.GrantProposal.Call UInt64 UInt64 String) (grant : Grant) : IO Unit := do
  let route := ReservationScope.observeSQLite sqlite database .named
  let journal ← Recovery.openNamedSQLite sqlite database store.authority.lineage (some id.scope)
  let ledger ← attach id store journal route
  let h := grant.handle
  let sibling := { proposal with key := { proposal.key with request := proposal.key.request + 1 } }
  store.authority.reserve sibling.key
  let .grant (.recorded (.granted siblingAssignment)) ←
      store.authority.grant sibling.key sibling.operation sibling.request
    | throw (IO.userError "could not reserve a sibling charge")
  let siblingHold := (sibling.key, siblingAssignment)
  let run := fun worker => advance ledger worker proposal h.dispatch.assignment
  let restore := SQLiteHistory.query sqlite database
    s!"UPDATE hydra_resource_worker_scope SET identity = X'{id.scope}' WHERE singleton = 1;"
  let log ← IO.mkRef (#[] : Array (String × DispatchHandle × Command × Option Reply))
  let traced : ScopedTransport := ⟨fun scope handle command => do
    let reply ← transport.send scope handle command
    log.modify (·.push (scope, handle, command, reply.toOption))
    return reply⟩
  let event := fun command reply => (id.scope, h, command, some reply)
  let bindEvent := event .bind (.binding .bound)
  let revokeEvent := event .revoke (.phase (some .stopping))
  let assertHeld := do
    let held ← store.authority.held
    require (held.size == 2 && held.contains (h.key, h.dispatch.assignment) && held.contains siblingHold &&
      (← store.authority.read h.key) == .terminal .succeeded) "retirement changed the protected holds or result"
  -- Change only the active scope after the confirmed Bind. The next
  -- command's controller check must fail before forwarding Revoke.
  let different := if id.scope == String.ofList (List.replicate 64 '0') then "ff" else "00"
  let replacement := String.join (List.replicate 32 different)
  let rotated : ScopedTransport := ⟨fun scope handle command => do
    let reply ← traced.send scope handle command
    if command == .bind then
      let changed ← (SQLiteHistory.query sqlite database
        s!"UPDATE hydra_resource_worker_scope SET identity = X'{replacement}' WHERE singleton = 1;").toBaseIO
      if let .error cause := changed then return .error (.unobserved cause)
    return reply⟩
  try
    let .error error ← (run rotated).toBaseIO
      | throw (IO.userError "a changed activation did not refuse retirement")
    require (error.toString.contains "unconfirmed realization retirement" &&
      (← route) == (id.history, some replacement) && (← log.get) == #[bindEvent])
      "an active-scope change forwarded another retirement command"
    assertHeld
  finally
    discard restore
  log.set #[]
  run traced
  require ((← log.get) == #[bindEvent, revokeEvent, event .confirmQuiescence (.phase (some .stopping))])
    "unconfirmed retirement did not stop at the exact confirmation"
  assertHeld
  let .retiredClaimed ← journal.read h.key h.dispatch
    | throw (IO.userError "a claimed launch did not retain its retirement record")
  log.set #[]
  quiet.set true
  run traced
  require ((← log.get) == #[bindEvent, revokeEvent, event .confirmQuiescence (.phase (some .quiescent)),
        event .settle (.settlement (.settled true))] &&
      (← store.authority.held) == #[siblingHold] && (← store.authority.read h.key) == .terminal .succeeded &&
      (← store.authority.read sibling.key) == .pending)
    "confirmed retirement did not release only the exact terminal hold"
  log.set #[]
  let .error error ← (run traced).toBaseIO
    | throw (IO.userError "a released grant entered another held visit")
  require (error.toString.contains "no longer holds its exact resource charges" && (← log.get).isEmpty)
    "a released grant dispatched commands again"

private def exercise (sqlite database : System.FilePath) (afterCommit : Bool) : IO Unit := do
  discard <| SQLiteHistory.query sqlite database "
    CREATE TABLE hydra_queue_registration_binding(singleton INTEGER PRIMARY KEY);
    INSERT INTO hydra_queue_registration_binding VALUES(1);
    CREATE TABLE hydra_queue_capacity_mode(mode TEXT);
    INSERT INTO hydra_queue_capacity_mode VALUES('named');" (create := true)
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let openAuthority := ResourceReservedSQLite.openStore sqlite database "completion-cut" limits
  let store ← openAuthority
  ReservationScope.openNamedSQLite sqlite database
  let route := ReservationScope.observeSQLite sqlite database .named
  let (history, some scope) ← route | throw (IO.userError "missing named scope")
  let verify := do
    unless (← route) == (history, some scope) do
      throw (IO.userError "named scope changed")
  let launches ← Recovery.openNamedSQLite sqlite database store.authority.lineage (some scope)
  let launch ← IO.ofExcept (LaunchDescriptor.encode ⟨"demo", evidence.derivationPath,
    evidence.outputName, some evidence.outputPath, some "/nix/store", some "local", some "local"⟩)
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨launch, #[⟨"cpu", 1⟩]⟩)
  let (_, work) ← IO.ofExcept (LaunchDescriptor.NamedCapacity.interpret descriptor)
  let accept := fun value => pure (Replay.matchesOutput work value)
  let proposal : Hydra.GrantProposal.Call UInt64 UInt64 String := ⟨⟨1, 1⟩, 8, ⟨4, none, descriptor⟩⟩
  store.authority.reserve proposal.key
  let .grant (.recorded (.granted 0)) ← store.authority.grant proposal.key proposal.operation proposal.request
    | throw (IO.userError "could not grant the exact proposal")
  let .granted grant ← recover store.authority proposal
    | throw (IO.userError "could not recover the original grant")
  let runs ← IO.mkRef (0 : Nat)
  let quiet ← IO.mkRef false
  let worker ← openWorker store.authority (fun handle => do
    require (handle == grant.handle) "executed a different grant"
    runs.modify (· + 1)
    bundle) (fun _ => quiet.get) (some launches)
  let authority : Hydra.Agent.Grpc.RouteAuthority := ⟨route, proposal.request.claimant⟩
  let listener : Client.NamedControl.Listener := ⟨worker, authority, (· == descriptor), none⟩
  let server := listener.register _root_.Grpc.Server.empty
  let calls ← IO.mkRef (0 : Nat)
  let invoke := fun (service method : String) (bytes : ByteArray) => do
    require (service == "hydra.worker.v1.RealizationWorker" && method == "Control")
      "unexpected realization callback"
    calls.modify (· + 1)
    let (reply, status) ← Client.NamedControl.atControl server bytes
    return (⟨status, reply, #[], _root_.Grpc.Metadata.trailersOnly status⟩ : _root_.Grpc.CallResult)
  let delivered := Client.viaGrpc invoke scope
  waitForResult delivered grant
  calls.set 0
  let cause := IO.userError "fixture suppressed Complete reply"
  let transport := ScopedTransport.viaGrpc invoke
  let interrupted : ScopedTransport := ⟨fun wireScope handle command =>
    if command == .complete evidence then
      if afterCommit then CompletionCut.hideCommit verify.toBaseIO invoke wireScope handle evidence cause
      else pure (.error (.unobserved cause))
    else transport.send wireScope handle command⟩
  let id : Identity := ⟨"hydra_resource_reserved", history, scope⟩
  if afterCommit then
    let original ← attach id store launches route
    let .error unexpected ← (advance original interrupted proposal grant.handle.dispatch.assignment).toBaseIO
      | throw (IO.userError "the held visit returned after losing Complete")
    require (unexpected.toString.contains "unconfirmed realization worker command")
      "the held visit failed outside its complete branch"
  else
    let .error (.command (.complete echo) (.unobserved _)) ← (Client.mk (interrupted.send scope)).advance grant accept
      | throw (IO.userError "advance did not lose its Complete reply")
    require (echo == evidence) "the hidden completion had different evidence"
  let expectedRead : Hydra.Completion.Observation := if afterCommit then .terminal .succeeded else .pending
  require ((← calls.get) == (if afterCommit then 3 else 2) &&
    (← store.authority.read proposal.key) == expectedRead) "the injected cut landed on the wrong side of the guard"

  let reopened ← openAuthority
  let .granted recovered ← recover reopened.authority proposal
    | throw (IO.userError "a replacement could not recover the exact grant receipt")
  require (recovered.handle == grant.handle) "a replacement changed the handle"
  let receipt := if afterCommit then Authorized.ResolveResult.alreadyCommitted else .committed
  let .ok (.observed (some ⟨.active, some (.ok seen)⟩) none (some (.decided result))) ←
      delivered.advance recovered accept
    | throw (IO.userError "the replacement did not observe exact completion")
  require (seen == evidence && result == receipt) "the replacement observed the wrong completion receipt"
  require ((← reopened.authority.read proposal.key) == .terminal .succeeded &&
    (← reopened.authority.held) == #[(proposal.key, grant.handle.dispatch.assignment)] &&
    (← runs.get) == 1) "completion changed the hold or launched again"
  if afterCommit then
    retireTerminal sqlite database id reopened transport quiet proposal recovered
    require ((← runs.get) == 1) "retirement launched the original action again"

def main : List String → IO Unit
  | [sqlite, directory] => do
    let root := System.FilePath.mk directory
    IO.FS.createDirAll root
    exercise sqlite (root / "before") false
    exercise sqlite (root / "after") true
    IO.println "A replacement made a fresh protected commit only when the interrupted Complete had no effect"
    IO.println "The terminal held visit released only after an observed quiescence reply"
  | _ => throw (IO.userError "expected SQLite binary and a fresh fixture directory")
