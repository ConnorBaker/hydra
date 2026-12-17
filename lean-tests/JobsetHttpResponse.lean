import HydraWebLocal.Http
import HydraWebLaws.Http.Response

/-! One GET on each fresh loopback connection. Interrupt the installed
outbox at its transport boundary, keeping peer reads independent. -/

open Std Async Std.Http Hydra.Web.Http Hydra.Web.Http.Observation.Serial
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private Gateway Gateway.mk instHandlerGateway maxRequestBytes in withServer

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

private def awaitFlag (flag : IO.Ref Bool) : Async Unit := do
  for _ in [:500] do
    if ← flag.get then return
    Std.Async.sleep 10
  throw (IO.userError "timed out at transport gate")

private instance : Transport Wire where
  recv w n := Transport.recv w.peer n
  recvSelector w n := Transport.recvSelector w.peer n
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
    let r : Response Body.Full ← Server.Handler.onRequest (Gateway.mk h.service) req
    if ← Body.isClosed r.body then throw (IO.userError "gateway reused a consumed body")
    h.wire.prepared.modify (·.push (req.line, r))
    return r

private def readChunk (client : TCP.Socket.Client) : IO (Option ByteArray) :=
  (Std.Async.Async.race (client.recv? 8192) (do
    Std.Async.sleep 5000
    throw (IO.userError "timed out reading response"))).block

private def waitFor (label : String) (ready : IO Bool) : IO Unit := do
  for _ in [:500] do
    if ← ready then return
    IO.sleep 10
  throw (IO.userError s!"timed out waiting for {label}")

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
    (client.connect (← listener.getSockName)).block
    let w : Wire := ⟨← listener.accept.block, cut, ← IO.mkRef #[], ← IO.mkRef #[],
      ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef false, ← IO.mkRef 0, ← IO.mkRef false, ← IO.mkRef #[]⟩
    let task ← (Server.serveConnection w (Logged.mk w service) { maxBodySize := maxRequestBytes }).run.toIO
    try
      let request := "GET /api/v1/jobsets/p/n HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
      (client.send request).block
      waitFor "write" (do return !(← w.attempted.get).isEmpty)
      let #[(line, prepared)] ← w.prepared.get | throw (IO.userError "missing unique callback")
      unless (← calls.get) == #["p/n"] && (← (Body.isClosed prepared.body).block) &&
          (← w.forwarded.get).isEmpty && (← w.completed.get).isEmpty do
        throw (IO.userError "expected consumed callback body before TCP write")
      let headers := join (← w.attempted.get).toList
      let some text := String.fromUTF8? headers | throw (IO.userError "invalid frame")
      let some value := (text.splitOn "\r\n").find? (·.startsWith "Date: ")
        | throw (IO.userError "missing date")
      let some date := Header.Value.ofString? (value.drop 6).toString
        | throw (IO.userError "invalid date")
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
        throw (IO.userError s!"unexpected attempted frame {text} expected {String.fromUTF8? expected}")
      w.size.set expected.size
      w.release.set true
      let mut observed := ByteArray.empty
      let visible := match cut with
        | .before => ByteArray.empty
        | .between => headers
        | .after | .normal => expected
      if cut != .before then
        while observed.size < visible.size do
          let some bytes ← readChunk client | throw (IO.userError "short response")
          observed := observed ++ bytes
        unless observed == visible do throw (IO.userError "caller saw different frame")
        w.received.set true
      if cut == .normal then
        waitFor "completion" (do return (join (← w.completed.get).toList).size >= expected.size)
      else
        unless (← readChunk client).isNone do
          throw (IO.userError "expected EOF after interrupted write")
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

def main : IO Unit := do
  for cut in [Cut.before, .between, .after, .normal] do exercise cut
