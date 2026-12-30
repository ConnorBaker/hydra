import HydraDirect.JobsetDispatch
import HydraPlacementRpc.Grpc
import HydraPlacementRpcLaws.Grpc
import HydraTestSupport.Assertions

open Hydra.Controller.JobsetDispatch
open Hydra.Scheduler (Snapshot)
open Std.Async Std.Net
open Hydra.TestSupport (require rejectWith)

private def workers : Array Worker := #[
  ⟨"first", "first-store", #["linux"], 1⟩,
  ⟨"second", "second-store", #["linux"], 1⟩,
  ⟨"other", "other-store", #["darwin"], 1⟩]

private def choose (snapshot : Snapshot) (machine : String) : Except String Snapshot.Plan := do
  let some request := snapshot.requests[0]? | throw "expected one request"
  let some alternative := request.alternatives.find? (·.machine == machine)
    | throw s!"worker {machine} was not offered"
  return ⟨snapshot.id, #[⟨request.id, request.kind, alternative⟩]⟩

private def localContention : IO Unit := do
  rejectWith (Pool.open (workers.push ⟨"first", "distinct-store", #["linux"], 1⟩))
    (·.toString == "duplicate realization worker name or store for \"first\"") "duplicate worker accepted"
  let pool ← Pool.open workers
  let .ok defaults ← pool.run "linux" (fun worker => do
    let competing ← BaseIO.asTask (prio := .dedicated) <| pool.run "linux" fun other => do
      require ((← pool.load).map (·.held) == #[1, 1, 0]) "overlapping calls did not retain both charges"
      return other.store
    let .ok placed ← IO.wait competing | throw (IO.userError "competing local call failed")
    require (placed.worker == "second" && placed.value == "second-store") "local choice reused a full worker"
    return worker.store) | throw (IO.userError "the local planner failed to place eligible work")
  require (defaults.worker == "first" && defaults.value == "first-store")
    "the local planner changed its default worker choice"
  let .error (.workerFailed "other" _) ← pool.run "darwin" (Value := Unit) (fun _ => throw (IO.userError "failed"))
    | throw (IO.userError "the failed call did not reach its compatible worker")
  require ((← pool.load).all (·.held == 0)) "local calls leaked a charge"

private def advisory : IO Unit := do
  let advised ← Pool.openWith workers fun snapshot => do
    require (snapshot == ⟨"jobset-dispatch/0", #[⟨"first", 1, 0⟩, ⟨"second", 1, 0⟩, ⟨"other", 1, 0⟩],
      #[⟨"selected-output", .realization, #[⟨"first", "first", #[1, 0, 0]⟩, ⟨"second", "second", #[0, 1, 0]⟩]⟩]⟩)
      "advice did not receive the ordered, fully charged offers"
    return choose snapshot "second"
  let .ok placed ← advised.run "linux" (fun worker => pure worker.store)
    | throw (IO.userError "advice did not place eligible work")
  require (placed.worker == "second" && placed.value == "second-store")
    "the worker call did not follow the validated advice"

  let calls ← IO.mkRef 0
  let count (_ : Worker) := calls.modify (· + 1)
  let localPool ← Pool.open workers
  let .error (.noEligibleWorker "freebsd") ← localPool.run "freebsd" count " "
    | throw (IO.userError "unsupported system did not preempt request validation")
  let .error (.placementFailed (.userError "request has a blank identifier")) ← localPool.run "linux" count " "
    | throw (IO.userError "blank request did not fail validation")
  let incompatible ← Pool.openWith workers fun snapshot =>
    pure (.ok ⟨snapshot.id, #[⟨"selected-output", .realization, ⟨"other", "other", #[0, 0, 1]⟩⟩]⟩)
  let .error (.placementFailed _) ← incompatible.run "linux" count
    | throw (IO.userError "an unoffered platform passed placement validation")

  let uncharged ← Pool.openWith workers fun snapshot =>
    pure (.ok ⟨snapshot.id, #[⟨"selected-output", .realization, ⟨"first", "first", #[0, 0, 0]⟩⟩]⟩)
  let .error (.placementFailed _) ← uncharged.run "linux" count
    | throw (IO.userError "a worker with a forged charge passed placement validation")

  let defer ← Pool.openWith workers fun snapshot => pure (.ok ⟨snapshot.id, #[]⟩)
  let .error (.deferred "linux") ← defer.run "linux" count
    | throw (IO.userError "an empty plan did not report deferral")

  let unavailable ← Pool.openWith workers fun _ => pure (.error "planner unavailable")
  let .error (.placementFailed (.userError "planner unavailable")) ← unavailable.run "linux" count
    | throw (IO.userError "an unavailable planner did not report its failure")
  require ((← calls.get) == 0) "rejected placement invoked a worker"
  for pool in #[localPool, incompatible, uncharged, defer, unavailable] do
    require ((← pool.load).all (·.held == 0)) "rejected placement charged a worker"

private def contention : IO Unit := do
  let planning ← IO.Promise.new (α := Unit)
  let reply ← IO.Promise.new (α := Unit)
  let started ← IO.Promise.new (α := Unit)
  let finish ← IO.Promise.new (α := Unit)
  let observations ← IO.mkRef (#[] : Array String)
  let pool ← Pool.openWith workers fun snapshot => do
    let firstIsFree := snapshot.resources[0]?.any (·.held == 0)
    if snapshot.requests[0]?.any (·.id == "deferred-request") then
      observations.modify (·.push snapshot.id)
      if firstIsFree then
        planning.resolve ()
        IO.wait reply.result!
    return choose snapshot (if firstIsFree then "first" else "second")
  try
    let delayed ← BaseIO.asTask (prio := .dedicated) <|
      pool.run "linux" (request := "deferred-request") (fun worker => pure worker.store)
    IO.wait planning.result!
    let competing ← BaseIO.asTask (prio := .dedicated) <|
      pool.run "linux" (request := "competing-request") fun worker => do
        started.resolve ()
        IO.wait finish.result!
        pure worker.store
    IO.wait started.result!
    require ((← pool.load)[0]?.any (·.held == 1))
      "the first worker did not retain its in-flight charge"
    reply.resolve ()
    let .ok retried ← IO.wait delayed | throw (IO.userError "contention did not produce a valid retry")
    require (retried.worker == "second" && retried.value == "second-store")
      "the stale advice was used after the first worker filled"
    let #[before, after] ← observations.get
      | throw (IO.userError "contention did not produce exactly one new snapshot")
    require (before != after) "contention reused a previous snapshot identity"
    finish.resolve ()
    let .ok observed ← IO.wait competing | throw (IO.userError "the competing call failed")
    require (observed.worker == "first" && (← pool.load).all (·.held == 0))
      "completed calls did not return their live charges"
  finally
    reply.resolve ()
    finish.resolve ()

private def native : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let .v4 address ← listener.getSockName | throw (IO.userError "expected a loopback planner socket")
    let accepted ← listener.accept.asTask
    let served ← IO.mkRef (#[] : Array (Snapshot × Snapshot.Plan))
    let server := Hydra.Scheduler.Grpc.nativeServer (fun snapshot => do
      let result := (choose snapshot "second").mapError fun message =>
        { _root_.Grpc.Status.invalidArgument with message }
      if let .ok plan := result then served.modify (·.push (snapshot, plan))
      return result) .default
    let peer ← IO.asTask (prio := .dedicated) (do
      let socket ← Async.ofAsyncTask accepted
      try
        H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
      finally
        socket.close : Async Unit).block
    try
      let planner ← Hydra.Scheduler.Grpc.configuredPlanner {
        host := "localhost", port := address.port.toNat, timeoutMs := 5000 }
      let received ← IO.mkRef (#[] : Array (Snapshot × Snapshot.Plan))
      let pool ← Pool.openWith workers fun snapshot => do
        let result ← planner snapshot
        if let .ok plan := result then received.modify (·.push (snapshot, plan))
        return result
      let .ok observed ← pool.run "linux" (fun worker => pure worker.store)
        | throw (IO.userError "the loopback planner failed to place an eligible call")
      let #[exchange] ← received.get | throw (IO.userError "expected one configured planning success")
      require ((← served.get) == #[exchange]) "the Plan invocation changed the submitted snapshot or advice"
      require (observed.worker == "second" && observed.value == "second-store")
        "the native planner response did not govern placement"
    finally
      IO.cancel peer
  finally
    listener.close

def main : IO Unit := do
  localContention
  advisory
  contention
  native
