import Batteries.Tactic.OpenPrivate
import HydraWebLocal.Http
import HydraWebGatewayLaws.Http.Pipeline

/-! One GET or a pipeline on each fresh connection. Interrupt the installed
outbox at its transport boundary, keeping peer reads independent. -/

open Std Async Std.Http Hydra.Web.Http Hydra.Web.Http.Observation.Serial
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private Gateway Gateway.mk instHandlerGateway in withServer

private inductive Cut where
  | before
  | between
  | after
  | normal
  deriving BEq

private structure Wire where
  peer : TCP.Socket.Client
  cut : Cut
  prepared : IO.Ref (Array (Request.Head × Response Body.Full))
  attempted : IO.Ref (Array ByteArray)
  forwarded : IO.Ref (Array ByteArray)
  completed : IO.Ref (Array ByteArray)
  release : IO.Ref Bool
  size : IO.Ref Nat
  received : IO.Ref Bool
  failures : IO.Ref (Array String)
  reads : IO.Ref (Array ByteArray)
  completedAtEntry : IO.Ref (Array ByteArray)

private def wireAsync (listener : TCP.Socket.Server) (cut : Cut) : Async Wire := do
  return {
    peer := ← listener.accept, cut
    prepared := ← IO.mkRef #[], attempted := ← IO.mkRef #[]
    forwarded := ← IO.mkRef #[], completed := ← IO.mkRef #[]
    release := ← IO.mkRef false, size := ← IO.mkRef 0, received := ← IO.mkRef false
    failures := ← IO.mkRef #[], reads := ← IO.mkRef #[], completedAtEntry := ← IO.mkRef #[] }

private def awaitFlag (flag : IO.Ref Bool) : Async Unit := do
  for _ in [:500] do
    if ← flag.get then return
    Std.Async.sleep 10
  throw (IO.userError "timed out at transport gate")

private def record (r : Wire) (data : Option ByteArray) : BaseIO Unit := do
  if let some bytes := data then r.reads.modify (·.push bytes)

private instance : Transport Wire where
  recv r size := do
    let data ← Transport.recv r.peer size
    record r data
    return data
  recvSelector r size :=
    let sel := Transport.recvSelector r.peer size
    { tryFn := do
        let result ← sel.tryFn
        if let some data := result then record r data
        return result
      registerFn := fun waiter => do
        let p ← IO.Promise.new (α := Except IO.Error (Option ByteArray))
        BaseIO.chainTask (sync := true) p.result? fun result => do
          if let some answer := result then
            if let .ok data := answer then record r data
            waiter.promise.resolve answer
        sel.registerFn (waiter.withPromise p)
      unregisterFn := sel.unregisterFn }
  close w := Transport.close w.peer
  shutdown w := Transport.shutdown w.peer
  sendAll w data := do
    w.attempted.modify (· ++ data)
    awaitFlag w.release
    let last := (join (← w.attempted.get).toList).size >= (← w.size.get)
    let interrupt := w.cut == .before || (w.cut == .between && last)
    unless interrupt do
      Transport.sendAll w.peer data
      w.forwarded.modify (· ++ data)
    if last && w.cut == .after then awaitFlag w.received
    if interrupt || (last && w.cut == .after) then
      discard <| Transport.shutdown w.peer
      throw (IO.userError "interrupted gateway write")
    w.completed.modify (· ++ data)

private structure Logged where
  wire : Wire
  service : Hydra.Jobset.Service

private instance : Server.Handler Logged where
  ResponseBody := Body.Full
  onFailure h error := h.wire.failures.modify (·.push error.toString)
  onRequest h req := do
    let confirmed := join (← h.wire.completed.get).toList
    h.wire.completedAtEntry.modify (·.push confirmed)
    let r : Response Body.Full ← Server.Handler.onRequest (Gateway.mk h.service) req
    if ← Body.isClosed r.body then throw (IO.userError "gateway reused a consumed body")
    h.wire.prepared.modify (·.push (req.line, r))
    return r

private def readChunkAsync (client : TCP.Socket.Client) : Async (Option ByteArray) :=
  Std.Async.Async.race (client.recv? 8192) (do
    Std.Async.sleep 5000
    throw (IO.userError "timed out reading response"))

private def waitForAsync (label : String) (ready : IO Bool) : Async Unit := do
  for _ in [:500] do
    if ← ready then return
    Std.Async.sleep 10
  throw (IO.userError s!"timed out waiting for {label}")

private def dateOf (headers : ByteArray) : IO Header.Value := do
  let some text := String.fromUTF8? headers | throw (IO.userError "invalid frame")
  let some value := (text.splitOn "\r\n").find? (·.startsWith "Date: ")
    | throw (IO.userError "missing date")
  let some date := Header.Value.ofString? (value.drop 6).toString
    | throw (IO.userError "invalid date")
  return date

private def exercise (cut : Cut) : IO Unit := do
  let calls ← IO.mkRef (#[] : Array String)
  let service : Hydra.Jobset.Service := {
    list := pure #[]
    read := fun p n => do calls.modify (·.push s!"{p}/{n}"); return none
    run := fun _ _ _ _ => pure none
    trigger := fun _ _ _ _ => pure .unknown }
  let listener ← TCP.Socket.Server.mk
  let client ← TCP.Socket.Client.mk
  try
    listener.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let w ← (do
      client.connect (← listener.getSockName)
      wireAsync listener cut : Async Wire).block
    let task ← (Server.serveConnection w (Logged.mk w service) { maxBodySize := maxRequestBytes }).run.toIO
    try
      let request := "GET /api/v1/jobsets/p/n HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
      let (line, prepared, closed) ← (do
        client.send request
        waitForAsync "write" (do return !(← w.attempted.get).isEmpty)
        let #[(line, prepared)] ← w.prepared.get | throw (IO.userError "missing unique callback")
        return (line, prepared, ← Body.isClosed prepared.body) : Async _).block
      unless (← calls.get) == #["p/n"] && closed &&
          (← w.forwarded.get).isEmpty && (← w.completed.get).isEmpty do
        throw (IO.userError "expected consumed callback body before TCP write")
      let headers := join (← w.attempted.get).toList
      let date ← dateOf headers
      let parts := #["api", "v1", "jobsets", "p", "n"]
      -- Replay the caller's single input, independently of TCP segmentation.
      let some (before, head) := receive start [request] | throw (IO.userError "invalid request")
      unless target head parts && target line parts && prepared.line.status == .notFound do
        throw (IO.userError "wrong callback or response")
      let some (expected, _) := emit before.step.1 prepared (some date)
        | throw (IO.userError "cannot replay response")
      let data := Std.Http.Body.Full.data prepared.body
      let sent := (before.step.1.setKnownSize (.fixed data.size)).send prepared.line
      let first := ({ sent with date := some date } : Machine).sendData #[Chunk.ofByteArray data] |>.step
      unless headers == first.2.output.toByteArray && headers.size < expected.size do
        throw (IO.userError s!"unexpected attempted frame {String.fromUTF8? headers} expected {String.fromUTF8? expected}")
      w.size.set expected.size
      w.release.set true
      let visible := match cut with
        | .before => ByteArray.empty
        | .between => headers
        | .after | .normal => expected
      let observed ← (do
        let mut observed := ByteArray.empty
        if cut != .before then
          while observed.size < visible.size do
            let some bytes ← readChunkAsync client | throw (IO.userError "short response")
            observed := observed ++ bytes
          unless observed == visible do throw (IO.userError "caller saw different frame")
          w.received.set true
        if cut == .normal then
          waitForAsync "completion" (do return (join (← w.completed.get).toList).size >= expected.size)
        else
          unless (← readChunkAsync client).isNone do
            throw (IO.userError "expected EOF after interrupted write")
        return observed : Async ByteArray).block
      let confirmed := match cut with
        | .before => ByteArray.empty
        | .between | .after => headers
        | .normal => expected
      unless join (← w.completed.get).toList == confirmed &&
          join (← w.forwarded.get).toList == observed &&
          join (← w.attempted.get).toList == (if cut == .before then headers else expected) do
        throw (IO.userError "confused write attempt, TCP success, transport return or receipt")
    finally
      w.release.set true
      w.received.set true
      client.close
      task.block
    let reported := (← w.failures.get).filter (· == "interrupted gateway write")
    unless reported.size == (if cut == .normal then 0 else 1) do
      throw (IO.userError s!"unexpected outbox errors {← w.failures.get}")
  finally
    listener.close

-- Both calls return the same absence body. The two positions and service
-- effects distinguish an early GET from an admitted trigger.
private def pipeline (post fail : Bool) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  let client ← TCP.Socket.Client.mk
  try
    listener.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    listener.listen 1
    let w ← (do
      client.connect (← listener.getSockName)
      wireAsync listener (if fail then .before else .normal) : Async Wire).block
    let calls ← IO.mkRef (#[] : Array String)
    let service : Hydra.Jobset.Service := {
      list := pure #[]
      read := fun p n => do calls.modify (·.push s!"{p}/{n}"); return none
      run := fun _ _ _ _ => pure none
      trigger := fun p n force token => do
        unless !force && token == some "second" do throw (IO.userError "wrong trigger body")
        calls.modify (·.push s!"{p}/{n}/trigger")
        return .unknown }
    let first := "GET /api/v1/jobsets/p/n HTTP/1.1\r\nHost: localhost\r\n\r\n"
    let body := r#"{"force":false,"triggerId":"second"}"#
    let second := if post then
        "POST /api/v1/jobsets/q/n/trigger HTTP/1.1\r\nHost: localhost\r\n" ++
        s!"Content-Type: application/json\r\nContent-Length: {body.utf8ByteSize}\r\n\r\n{body}"
      else "GET /api/v1/jobsets/q/n HTTP/1.1\r\nHost: localhost\r\n\r\n"
    let bytes := (first ++ second).toUTF8
    let task ← (Server.serveConnection w (Logged.mk w service) { maxBodySize := maxRequestBytes }).run.toIO
    try
      (do
        client.send bytes
        waitForAsync "first headers" (do return !(← w.attempted.get).isEmpty)
        unless post do waitForAsync "second GET callback" (do return (← w.prepared.get).size == 2) : Async Unit).block
      let some (line, response) := (← w.prepared.get)[0]? | throw (IO.userError "missing first callback")
      let #[input] ← w.reads.get | throw (IO.userError "expected one buffered TCP read")
      let headers := join (← w.attempted.get).toList
      let date ← dateOf headers
      let some (a, frame, next, b) := Observation.Pipeline.buffered input response (some date)
        | throw (IO.userError "cannot replay buffered head")
      let expectedTarget := #["api", "v1", "jobsets", "q", "n"] ++ (if post then #["trigger"] else #[])
      let matchesSecond := fun (h : Request.Head) =>
        match h.uri with
        | .originForm path none => h.method == (if post then .post else .get) && path.absolute &&
          path.segments.mapM URI.EncodedSegment.decode == some expectedTarget
        | _ => false
      unless input == bytes && target a #["api", "v1", "jobsets", "p", "n"] &&
          target line #["api", "v1", "jobsets", "p", "n"] && matchesSecond b &&
          b.method.isSafe == !post && headers == frame.extract 0 headers.size &&
          (← w.forwarded.get).isEmpty && (← w.completed.get).isEmpty &&
          (← calls.get) == (if post then #["p/n"] else #["p/n", "q/n"]) do
        throw (IO.userError "buffered request attribution failed")
      w.release.set true
      (do
        if fail then
          unless (← readChunkAsync client).isNone do throw (IO.userError "unexpected response after failure")
        else
          -- Both absence responses have the same length, even if Date changes.
          waitForAsync "second completed body" (do return (join (← w.completed.get).toList).size >= 2 * frame.size)
          let sent := join (← w.completed.get).toList
          let mut observed := ByteArray.empty
          while observed.size < sent.size do
            let some chunk ← readChunkAsync client | throw (IO.userError "missing pipeline bytes")
            observed := observed ++ chunk
          let some (_, prepared) := (← w.prepared.get)[1]? | throw (IO.userError "missing second callback")
          let secondDate ← dateOf (observed.extract frame.size observed.size)
          let machine ← if post then do
              let (pulled, some data) := next.step.1.pullBody
                | throw (IO.userError "trigger payload missing")
              unless data.final && data.chunk.data == body.toUTF8 do
                throw (IO.userError "wrong trigger payload")
              pure pulled.step.1
            else pure next.step.1
          let data := Std.Http.Body.Full.data prepared.body
          let sentHead := (machine.setKnownSize (.fixed data.size)).send prepared.line
          let (drained, headBatch) := ({ sentHead with date := some secondDate } : Machine).sendData
            #[Chunk.ofByteArray data] |>.step
          let reply := headBatch.output.toByteArray ++ drained.userClosedBody.step.2.output.toByteArray
          unless sent == observed && observed == frame ++ reply do throw (IO.userError "wrong pipeline") : Async Unit).block
      unless post && fail do
        let some (actual, _) := (← w.prepared.get)[1]? | throw (IO.userError "missing second head")
        unless matchesSecond actual && (← w.completedAtEntry.get)[1]? ==
            some (if post then frame else ByteArray.empty) do
          throw (IO.userError "wrong second head or preceding write confirmation")
    finally
      w.release.set true
      client.close
      task.block
    let expected := if post && fail then #["p/n"]
      else #["p/n", if post then "q/n/trigger" else "q/n"]
    unless (← calls.get) == expected && (← w.prepared.get).size == expected.size &&
        (← w.completedAtEntry.get).size == expected.size &&
        (!fail || ((← w.forwarded.get).isEmpty && (← w.completed.get).isEmpty)) &&
        ((← w.failures.get).filter (· == "interrupted gateway write")).size == (if fail then 1 else 0) do
      throw (IO.userError s!"unexpected pipeline effects {← calls.get} {← w.failures.get}")
  finally
    listener.close

def main : IO Unit := do
  for cut in [Cut.before, .between, .after, .normal] do exercise cut
  for post in [false, true] do
    for fail in [true, false] do pipeline post fail
