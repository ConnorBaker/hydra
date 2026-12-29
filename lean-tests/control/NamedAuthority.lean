import HydraWorkerRpc.NamedAuthority.Grpc
import HydraWorker.NamedAuthority.Worker
import HydraElasticitySQLite.WarmPool
import HydraWorkerRecoverySQLite.Recovery
import HydraWorkerRecoverySQLite.ReservationScope
import HydraCompletionSQLite.ResourceReserved
import HydraTestSupport.Assertions

/-! Test both orders of direct retirement and a conflicting managed claim
in one real named ledger. Cut launch and release replies after commit. -/

open Hydra.Agent Hydra.Completion
open Hydra.Agent.Control (DispatchHandle)
open Hydra.TestSupport (require)

example (journal : Recovery.DirectJournal) : Recovery.DirectJournal := by
  fail_if_success constructor
  exact journal

private def uncertain (action : IO α) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError "unexpected successful call")

-- The first callback checks a real claim but substitutes a store that
-- reports a commit without making the transition.
open Std.Async Std.Net in
private def checkNative (route : NamedAuthority.Route) (inspect : IO (String × Option String))
    (ledger peer : ReservedStore) (direct : Recovery.DirectJournal) (h : DispatchHandle) : IO Unit := do
  let reports ← IO.mkRef (#[] : Array (Outcome × Authorized.ResolveResult))
  let omitted := { ledger with resolve := fun _ _ _ _ => pure .committed }
  let callback : NamedAuthority.Call := fun pin command => do
    let store := if command == .resolve h .failed && (← reports.get).isEmpty then omitted else ledger
    let reply ← NamedAuthority.serve route inspect store direct pin command
    match (dependent := true) command, reply with
    | .resolve handle decision, result =>
      require (handle == h && pin == route) "crossed dispatch or pin"
      reports.modify (·.push (decision, result))
      return result
    | _, result => return result
  let server := NamedAuthority.Grpc.register { _root_.Grpc.Server.empty with maxMsgSize := 32768 } callback
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 addr ← listener.getSockName | throw (IO.userError "missing listener address")
    let service ← IO.asTask (prio := .dedicated) (do
      repeat
        if ← IO.checkCanceled then return
        let socket ← listener.accept
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
        finally
          socket.close : Async Unit).block
    try
      let call := NamedAuthority.Grpc.client ⟨"127.0.0.1", addr.port, 5000⟩
      let worker ← NamedAuthority.openWorker route call (fun handle =>
        require (handle == h) "changed native launch") true
      let .bound ← worker.bind h | throw (IO.userError "native binding")
      let .started ← worker.start h | throw (IO.userError "native launch")
      for _ in [:200] do
        if let some ⟨_, some (.ok ())⟩ ← worker.observe h then break
        IO.sleep 5
      let propose := fun d => worker.complete h (fun reply => pure (if reply.isOk then some d else none))
      let .proposed .failed (.ok .committed) ← propose .failed
        | throw (IO.userError "missing substituted receipt")
      let .pending ← peer.read h.key | throw (IO.userError "substituted store changed SQLite")
      let .proposed .succeeded (.ok .committed) ← propose .succeeded
        | throw (IO.userError "fresh native resolution")
      let .proposed .succeeded (.ok .alreadyCommitted) ← propose .succeeded
        | throw (IO.userError "agreeing native retry")
      let .proposed .failed (.ok .conflict) ← propose .failed
        | throw (IO.userError "conflicting native retry")
      require ((← reports.get) == #[(.failed, .committed), (.succeeded, .committed),
        (.succeeded, .alreadyCommitted), (.failed, .conflict)]) "different callback results"
      let some (.recorded (.granted 0)) ← peer.lookupGrantReceipt h.key h.dispatch.operation
          ⟨h.dispatch.claimant, none, h.dispatch.descriptor⟩ | throw (IO.userError "lost original grant")
      let .terminal .succeeded ← peer.read h.key | throw (IO.userError "wrong retained decision")
      let some .quiescent ← worker.confirmQuiescence h | throw (IO.userError "native quiescence")
      let .settled true ← worker.settle h | throw (IO.userError "native settlement")
    finally
      IO.cancel service
  finally
    listener.close

private def exercise (sqlite db : System.FilePath) : IO Unit := do
  let store ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 4⟩]
  let ledger := store.authority
  let some lineage := ledger.lineage | throw (IO.userError "missing lineage")
  let journal ← Recovery.openNamedSQLite sqlite db (some lineage)
  let some managed := journal.managed | throw (IO.userError "missing managed journal")
  ReservationScope.prepareSQLite sqlite db .named lineage
  let inspect := ReservationScope.observePinnedSQLite sqlite db .named lineage
  let (history, some scope) ← inspect | throw (IO.userError "missing worker scope")
  let route : NamedAuthority.Route := ⟨history, scope, 4⟩
  let direct ← Recovery.openDirectNamedSQLite sqlite db lineage scope
  let run := NamedAuthority.serve route inspect ledger direct
  let call := run route
  let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"job", #[⟨"cpu", 1⟩]⟩)
  let grant := fun (generation : UInt64) => do
    let key : Key := ⟨1, generation⟩
    ledger.reserve key
    let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨4, none, descriptor⟩
      | throw (IO.userError "missing grant")
    let some d ← ledger.dispatch key | throw (IO.userError "missing dispatch")
    pure (⟨key, d⟩ : DispatchHandle)
  uncertain (run { route with claimant := 3 } .verify)
  let h ← grant 1
  let old ← IO.ofExcept (WorkerInstance.parse "pod-5")
  let fresh ← IO.ofExcept (WorkerInstance.parse "pod-6")
  let unenrolled ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 4)
  let .refused ← unenrolled.claimAt old h
    | throw (IO.userError "bound claim before enrollment")
  let .refused ← unenrolled.journal.claim h
    | throw (IO.userError "bare warm claim before enrollment")
  let .refused ← direct.claimAt old h
    | throw (IO.userError "bound claim on ordinary listener")
  let worker ← NamedAuthority.openWorker route run (fun _ => pure ()) true
  let .bound ← worker.bind h | throw (IO.userError "missing binding")
  -- The direct worker already cached this dispatch when the managed claim won.
  let .acquired ← managed.claim h ⟨"unit", "attempt"⟩ | throw (IO.userError "managed")
  let .unavailable ← worker.start h | throw (IO.userError "duplicate start")
  let .none ← worker.revoke h | throw (IO.userError "retired managed claim")
  let .claimed ← journal.read h | throw (IO.userError "managed state changed")
  let .unknown ← call (.permission h) | throw (IO.userError "visible managed permission")
  uncertain (call (.resolve h .succeeded))
  uncertain (call (.release h))
  let unused ← grant 2
  let .unused ← call (.retire unused) | throw (IO.userError "unused permission")
  let .refused ← managed.claim unused ⟨"unit", "next"⟩
    | throw (IO.userError "resurrected unused permission")
  let .true ← call (.release unused) | throw (IO.userError "unused release")
  let lost ← grant 3
  let first ← IO.mkRef true
  let interrupted : NamedAuthority.Call := fun pin command => do
    if let .release _ := command then
      if ← first.swap false then throw (IO.userError "release never submitted")
    let reply ← run pin command
    match (dependent := true) command, reply with
    | .claim h .direct, .acquired =>
      if h = lost then throw (IO.userError "lost claim reply")
      return .acquired
    | .release _, true => throw (IO.userError "lost committed release reply")
    | _, result => return result
  let actions ← IO.mkRef (#[] : Array DispatchHandle)
  let cut ← NamedAuthority.openWorker route interrupted (fun handle => actions.modify (·.push handle)) true
  let .bound ← cut.bind lost | throw (IO.userError "lost binding")
  uncertain (cut.start lost)
  let .unavailable ← cut.start lost | throw (IO.userError "reissued claim")
  let .alreadyClaimed ← call (.claim lost .direct) | throw (IO.userError "missing launch claim")
  let some ⟨.pending, none⟩ ← cut.observe lost
    | throw (IO.userError "lost inner claim reply posted an action")
  let .busy ← cut.settle lost | throw (IO.userError "uncertain claim released the hold")
  let live ← grant 4
  let .bound ← cut.bind live | throw (IO.userError "direct binding")
  let .started ← cut.start live | throw (IO.userError "direct start")
  for _ in [:100] do
    if let some ⟨_, some (.ok _)⟩ ← cut.observe live then break
    IO.sleep 5
  require ((← actions.get) == #[live]) "a lost inner claim reply authorized work"
  let wrong := { live with dispatch := { live.dispatch with operation := 8 } }
  uncertain (call (.resolve wrong .succeeded))
  uncertain (call (.release wrong))
  let other ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"other", #[⟨"cpu", 1⟩]⟩)
  let crossed := { live with dispatch := { live.dispatch with descriptor := other } }
  uncertain (call (.resolve crossed .succeeded))
  uncertain (call (.release crossed))
  let decideSuccess := fun (_ : Except IO.Error Unit) => pure (some Outcome.succeeded)
  let .proposed .succeeded (.ok .committed) ← cut.complete live decideSuccess
    | throw (IO.userError "direct completion")
  let .proposed .succeeded (.ok .alreadyCommitted) ← cut.complete live decideSuccess
    | throw (IO.userError "direct retry")
  let some .quiescent ← cut.confirmQuiescence live | throw (IO.userError "direct quiescence")
  uncertain (cut.settle live)
  require ((← ledger.held).contains (live.key, 0)) "lost hold before release"
  uncertain (cut.settle live)
  let .settled false ← cut.settle live | throw (IO.userError "release after lost reply")
  let held ← ledger.held
  require (held.size == 2 && held.contains (h.key, 0) && held.contains (lost.key, 0))
    "changed unrelated or uncertain holds"

  -- The same error can precede submission or follow commit. Another
  -- connection supersedes the assignment before either worker retries.
  let original ← grant 5
  require (original.dispatch == ⟨7, 4, 0, descriptor⟩) "wrong original dispatch"
  let second ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 4⟩]
  let peerLedger := second.authority
  let newPin := { route with claimant := 6 }
  let peerDirect ← Recovery.openDirectNamedSQLite sqlite db lineage scope
  let serveNew := NamedAuthority.serve newPin inspect peerLedger peerDirect
  let dropped ← IO.mkRef false
  let mismatched ← IO.mkRef false
  let startAt := fun (r : NamedAuthority.Route) (service : NamedAuthority.Call) (handle : DispatchHandle) => do
    let lose ← IO.mkRef true
    let w ← NamedAuthority.openWorker r (fun pin cmd => do
      if cmd = .resolve original .failed then
        mismatched.set true
        let request := NamedAuthority.Grpc.encodeRequest (ByteArray.mk (Array.replicate 32 1)) pin cmd
        let wrong := NamedAuthority.Grpc.encodeReply request .verify ()
        return ← IO.ofExcept (NamedAuthority.Grpc.decodeReplyFor cmd request wrong)
      if cmd = .resolve handle .succeeded then
        if ← lose.swap false then
          if handle != original then
            let .committed ← service pin (.resolve handle .succeeded) | throw (IO.userError "expected commit")
            dropped.set true
          throw (IO.userError "uncertain resolution")
      service pin cmd) (fun _ => pure ()) true
    let .bound ← w.bind handle | throw (IO.userError "missing replacement test binding")
    let .started ← w.start handle | throw (IO.userError "missing replacement test launch")
    for _ in [:1000] do
      if let some ⟨_, some (.ok _)⟩ ← w.observe handle then break
      IO.sleep 5
    let .proposed .succeeded (.error _) ← w.complete handle decideSuccess
      | throw (IO.userError "expected uncertain resolution")
    require (!(← lose.get)) "wrong dispatch sent for resolution"
    return w
  let originalWorker ← startAt route run original
  let .proposed .failed (.error _) ← originalWorker.complete original (fun _ => pure (some .failed))
    | throw (IO.userError "accepted a verification reply for a resolution")
  require (← mismatched.get) "missing wrong reply constructor"
  let .pending ← peerLedger.read original.key
    | throw (IO.userError "unsubmitted proposal took effect")
  let .grant (.recorded (.granted 1)) ← peerLedger.grant original.key 8 ⟨6, some 0, other⟩
    | throw (IO.userError "missing replacement grant")
  let some replacement ← ledger.dispatch original.key
    | throw (IO.userError "missing replacement dispatch")
  require (replacement == ⟨8, 6, 1, other⟩) "wrong replacement dispatch"
  let successor : DispatchHandle := ⟨original.key, replacement⟩
  let replacementWorker ← startAt newPin serveNew successor
  require (← dropped.get) "missing hidden commit"
  let .terminal .succeeded ← ledger.read original.key
    | throw (IO.userError "lost hidden decision")
  let .proposed .succeeded (.ok .stale) ← originalWorker.complete original decideSuccess
    | throw (IO.userError "credited old assignment for identical decision")
  let .proposed .succeeded (.ok .alreadyCommitted) ← replacementWorker.complete successor decideSuccess
    | throw (IO.userError "replacement retry did not confirm")
  let .proposed .failed (.ok .conflict) ← replacementWorker.complete successor (fun _ => pure (some .failed))
    | throw (IO.userError "missing replacement conflict")
  let some (.recorded (.granted 0)) ← peerLedger.lookupGrantReceipt original.key 7 ⟨4, none, descriptor⟩
    | throw (IO.userError "lost original grant")
  let some (.recorded (.granted 1)) ← ledger.lookupGrantReceipt original.key 8 ⟨6, some 0, other⟩
    | throw (IO.userError "lost replacement grant")
  let some .conflict ← ledger.lookupGrantReceipt original.key 8 ⟨6, some 0, descriptor⟩
    | throw (IO.userError "substituted replacement descriptor")
  for (w, handle) in [(originalWorker, original), (replacementWorker, successor)] do
    let some .quiescent ← w.confirmQuiescence handle | throw (IO.userError "missing quiescence")
    let .settled true ← w.settle handle | throw (IO.userError "missing settlement")
  require ((← ledger.held) == held) "replacement changed unrelated holds"

  checkNative route inspect ledger peerLedger direct (← grant 6)
  require ((← ledger.held) == held) "native settlement changed unrelated holds"

  -- Two workers cache the same dispatch. Rebinding fences fresh starts
  -- but does not invalidate a worker's earlier launch receipt.
  let gate ← Hydra.Controller.WarmPool.SQLite.openLedger sqlite db lineage scope #[5]
  let warm ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 5)
  let pin := { route with claimant := 5 }
  let service := NamedAuthority.serve pin inspect ledger warm
  let entered ← IO.mkRef (#[] : Array (WorkerInstance × DispatchHandle))
  let resume ← IO.mkRef false
  let executions ← IO.mkRef (#[] : Array (WorkerInstance × DispatchHandle))
  let resumeLater ← IO.mkRef false
  let openAt := fun (call : NamedAuthority.Call) i => NamedAuthority.openWorker pin call
    (fun handle => do
      entered.modify (·.push (i, handle))
      for _ in [:12000] do
        if ← (if handle.key.generation == 0 then resume else resumeLater).get then
          executions.modify (·.push (i, handle))
          return
        IO.sleep 5
      throw (IO.userError "timed out waiting for execution")) true (.bound i)
  let openBound := openAt service
  gate.reopen 5 old
  let prior ← openBound old
  let next ← openBound fresh
  let key : Key := ⟨2, 0⟩
  ledger.reserve key
  let .grant (.recorded (.granted 0)) ← ledger.grant key 7 ⟨5, none, descriptor⟩
    | throw (IO.userError "missing warm grant")
  let some dispatch ← ledger.dispatch key | throw (IO.userError "missing warm dispatch")
  let job : DispatchHandle := ⟨key, dispatch⟩
  let .bound ← prior.bind job | throw (IO.userError "first worker binding")
  let .bound ← next.bind job | throw (IO.userError "second worker binding")
  -- An independent cache and SQLite connection at the same worker instance.
  let peer ← ResourceReservedSQLite.openStore sqlite db "pool" #[⟨"cpu", 4⟩]
  let peerJournal ← Recovery.openDirectNamedSQLite sqlite db lineage scope (some 5)
  let servePeer := NamedAuthority.serve pin inspect peer.authority peerJournal
  let aliasWorker ← openAt servePeer fresh
  let .bound ← aliasWorker.bind job | throw (IO.userError "alias did not bind")
  gate.reopen 5 fresh
  let .unavailable ← prior.start job | throw (IO.userError "stale worker started")
  let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "stale contact consumed permission")
  let rival := { job with dispatch.operation := 8 }
  let .refused ← service pin (.claim rival (.bound fresh))
    | throw (IO.userError "same assignment with a crossed operation acquired the grant")
  let .unrecorded ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "crossed claim consumed permission")
  -- This time the claim reaches the worker. Lose the outer Start reply
  -- while the authorized action is paused, then replace the endpoint.
  uncertain (do
    let .started ← next.start job | return ()
    throw (IO.userError "lost Start reply"))
  let last ← IO.ofExcept (WorkerInstance.parse "pod-7")
  let latest ← openAt servePeer last
  let laterKey : Key := ⟨2, 1⟩
  let later : DispatchHandle := ⟨laterKey, dispatch⟩
  try
    for _ in [:1000] do
      unless (← entered.get).isEmpty do break
      IO.sleep 5
    require ((← entered.get) == #[(fresh, job)]) "wrong admitted action"
    let .claimed ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "lost Start did not retain its claim")
    let .unavailable ← aliasWorker.start job | throw (IO.userError "alias reused a consumed right")
    gate.reopen 5 last
    let .unavailable ← latest.bind job | throw (IO.userError "replacement adopted a consumed direct claim")
    let .unavailable ← prior.start job | throw (IO.userError "old cache admitted a second task")
    let .existing ← next.start job | throw (IO.userError "lost Start retry lost the original task")
    let some .active ← next.confirmQuiescence job | throw (IO.userError "premature direct confirmation")
    let .busy ← next.settle job | throw (IO.userError "paused task lost its hold")
    require ((← executions.get).isEmpty && (← ledger.held).contains (key, dispatch.assignment))
      "rebind dropped the paused execution's charge"
    -- Same descriptor, operation, claimant and assignment. A second
    -- generation can run concurrently only with its own charge.
    ledger.reserve laterKey
    let .grant (.recorded (.granted 0)) ← ledger.grant laterKey 7 ⟨5, none, descriptor⟩
      | throw (IO.userError "missing replacement grant")
    require ((← ledger.dispatch laterKey) == some dispatch) "replacement dispatch changed"
    let .bound ← latest.bind later | throw (IO.userError "replacement bind")
    let .started ← latest.start later | throw (IO.userError "replacement start")
    for _ in [:1000] do
      if (← entered.get).size ≥ 2 then break
      IO.sleep 5
    require ((← entered.get) == #[(fresh, job), (last, later)] && (← executions.get).isEmpty)
      "expected two paused generations"
    let holds ← peer.authority.held
    require (holds.contains (key, 0) && holds.contains (laterKey, 0)) "missing overlapping holds"
    let #[⟨"cpu", 4, 4⟩] ← peer.capacity | throw (IO.userError "missing overlapping charges")
    let extra : Key := ⟨2, 2⟩
    ledger.reserve extra
    let .reservationRefused ← ledger.grant extra 7 ⟨5, none, descriptor⟩
      | throw (IO.userError "overlapping executions left spare capacity")
    let some .active ← latest.confirmQuiescence later | throw (IO.userError "premature replacement join")
    let .busy ← latest.settle later | throw (IO.userError "released live replacement")
  finally
    resume.set true
  for _ in [:1000] do
    if let some ⟨_, some (.ok _)⟩ ← next.observe job then break
    IO.sleep 5
  require ((← executions.get) == #[(fresh, job)])
    "wrong worker or duplicate execution"
  let .proposed .succeeded (.ok .committed) ← next.complete job decideSuccess
    | throw (IO.userError "completion after rebind")
  let some .quiescent ← next.confirmQuiescence job
    | throw (IO.userError "quiescence after rebind")
  let .settled true ← next.settle job | throw (IO.userError "settlement after rebind")
  let some ⟨.settled, some (.ok _)⟩ ← next.observe job | throw (IO.userError "lost settled result")
  let .settled false ← next.settle job | throw (IO.userError "duplicate release")
  let .claimed ← journal.read ⟨key, dispatch⟩ | throw (IO.userError "launch claim lost")
  let #[⟨"cpu", 4, 3⟩] ← store.capacity | throw (IO.userError "wrong release amount")
  require ((← ledger.held).contains (laterKey, 0)) "settled the wrong generation"
  let some .active ← latest.confirmQuiescence later | throw (IO.userError "joined wrong generation")
  let .busy ← latest.settle later | throw (IO.userError "replacement charge lost")
  resumeLater.set true
  for _ in [:1000] do
    if let some ⟨_, some (.ok _)⟩ ← latest.observe later then break
    IO.sleep 5
  require ((← executions.get) == #[(fresh, job), (last, later)]) "wrong replacement execution"
  let .proposed .succeeded (.ok .committed) ← latest.complete later decideSuccess
    | throw (IO.userError "replacement completion")
  let some .quiescent ← latest.confirmQuiescence later | throw (IO.userError "replacement join")
  let .settled true ← latest.settle later | throw (IO.userError "replacement settlement")
  let #[⟨"cpu", 4, 2⟩] ← store.capacity | throw (IO.userError "wrong remaining capacity")
  require ((← ledger.held) == held) "settlement affected unrelated holds"

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLITE DATABASE")
  exercise sqlite database
  IO.println "Direct launch and settlement retained exact named grants and excluded managed claims"
