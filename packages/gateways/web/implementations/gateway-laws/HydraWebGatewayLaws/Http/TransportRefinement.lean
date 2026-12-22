module

public import HydraWebGatewayLaws.Http.Pipeline

/-! End-to-end HTTP/1 gateway transport refinement laws composing the installed
connection loop factorization, safe-head write-wait bypass, buffered pipelined
request emission, and captured serial detail/attempt-log exchange proofs. -/

namespace Hydra.Web.Http.TransportRefinement

open Lean Std Async Std.Http Std.Http.Protocol Std.Http.Server Std.Http.Internal
open Hydra.Protocol.JobsetGateway Hydra.Web.Http.Observation

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- On a captured query-free detail GET, replayed wire input, callback dispatch,
status/body rendering, occurrence-indexed caller trace, and synchronous gateway
exchange all agree on the exact service answer and wire framing. -/
public theorem detail_captured_refines {m next : Serial.Machine} {index : Nat}
    {p n : String} {c : Serial.Capture} {service : Jobset.Service}
    {ctx : CancellationContext} {s u : Token} {req : Request Body.Stream} {old : Value}
    (ok : Serial.check m index #["api", "v1", "jobsets", p, n] c = some next)
    (line : req.line = c.line)
    (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩) :
    c.position = index ∧ Serial.join c.written = Serial.join c.observed ∧
      ∃ answer t,
        dispatch service (.read p n) s = .ok answer t ∧
        c.prepared.line.status = (detailReply answer).1 ∧
        StdHttpBridge.bodyData c.prepared.body = (detailReply answer).2.compress.toUTF8 ∧
        let arrival : Occurrence.Answer (fun _ : Nat => .read p n) := ⟨c.position, answer⟩
        Occurrence.project index arrival = [.request, .response answer] ∧
        Occurrence.project index arrival ∈ callerTraces (dispatched service s) (.read p n) ∧
        ∃ final, (endpointLts (dispatched service s)).MTr (initial (.read p n) old)
          [.com .caller .gateway (Value.command (.read p n)),
           .com .gateway .caller (Value.result (.read p n) answer)] final ∧
          final.store .caller () = .result (.read p n) answer ∧
          ∀ role, final.net role = .nil := by
  obtain ⟨pos, _, _, _, _, _, _, wire⟩ := Serial.checked ok
  exact ⟨pos, wire, Serial.detail ok line done old⟩

/-- On a captured query-free attempt-log discovery GET, the replayed request head
and mounted reader callback agree on the step binding key, emitted status/body,
wire bytes, and both local and global `AuthorityCall` session traces. -/
public theorem attempt_bindings_captured_refines {m next : Serial.Machine} {index : Nat}
    {p n epoch id selection step : String} {c : Serial.Capture}
    {service : Jobset.Service} {reader : Option Hydra.Jobset.AttemptLogs.Reader}
    {key : Hydra.Jobset.AttemptLogs.Discovery.StepKey}
    {ctx : CancellationContext} {s u : Token} {req : Request Body.Stream}
    {old : Hydra.Protocol.AuthorityCall.Value Hydra.Jobset.AttemptLogs.Discovery.StepKey
      (Hydra.Jobset.AttemptLogs.Discovery.Result key)}
    (ok : Serial.check m index #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step] c = some next)
    (line : req.line = c.line)
    (decoded : Attempt.stepKey? p n epoch id selection step = some key)
    (done : Server.Handler.onRequest (Attempt.attemptGateway service reader) req ctx s = ⟨.pure (.ok c.prepared), u⟩) :
    c.position = index ∧ Serial.join c.written = Serial.join c.observed ∧
      ∃ answer t,
        Hydra.Jobset.AttemptLogs.Discovery.observe reader key s = .ok answer t ∧
        c.prepared.line.status = (Attempt.bindingsReply answer).1 ∧
        StdHttpBridge.bodyData c.prepared.body = (Attempt.bindingsReply answer).2.compress.toUTF8 ∧
        (c.prepared.line.status = .ok → ∃ rows port, reader = some port ∧ answer = .found rows ∧
          port.bindings key.val s = .ok rows.val t) ∧
        (Hydra.Protocol.AuthorityCall.caller key (Attempt.Bindings.answers reader key)).MTr
          .ready [.call key, .response key answer] (.answered answer) := by
  obtain ⟨pos, answer, t, seen, code, body, wire, found, localTrace, _⟩ :=
    Serial.attemptBindings ok line decoded done old
  exact ⟨pos, wire, answer, t, seen, code, body, found, localTrace⟩

/-- The installed HTTP/1 connection loop factorizes through `Pipeline.gate`,
which bypasses `outbox.awaitWritten` for safe `endHeaders`/`needAnswer` heads,
while keeping buffered pipelined request heads available without extra reads. -/
public theorem connection_pipeline_safe_and_buffered {α σ : Type} [Handler σ] [Transport α]
    (connection : Connection α) (config : Std.Http.Config) (ctx : CancellationContext) (handler : σ)
    {head second : Request.Head} (safeMethod : head.method.isSafe = true)
    (outbox : Outbox α) (state : StdHttpBridge.ConnState (Handler.ResponseBody σ))
    (resume : Unit → Async (ForInStep (StdHttpBridge.ConnState (Handler.ResponseBody σ))))
    {bytes frame : ByteArray} {response : Response Body.Full} {date : Option Header.Value}
    {next : Serial.Machine}
    (pipelined : Pipeline.buffered bytes response date = some (head, frame, next, second)) :
    (let _ : Body (Handler.ResponseBody σ) := Handler.responseBodyInstance
      ∃ (poll : Outbox α → StdHttpBridge.ConnState (Handler.ResponseBody σ) →
          Async (ForInStep (StdHttpBridge.ConnState (Handler.ResponseBody σ))))
        (cleanup : Outbox α → StdHttpBridge.ConnState (Handler.ResponseBody σ) → Async Unit),
        StdHttpBridge.connectionHandle connection config ctx handler = (do
          let stream ← Body.mkStream
          let channel ← Std.Channel.new
          let initial : StdHttpBridge.ConnState (Handler.ResponseBody σ) :=
            StdHttpBridge.ConnState.mk connection.machine stream
              (StdHttpBridge.ConnTimer.keepAlive config.keepAliveTimeout.val) channel none none
              StdHttpBridge.ConnHandlerState.idle none none true
          let outbox ← Outbox.new connection.socket config.writeTimeout.toInt.toNat
          let last ← forIn Lean.Loop.mk initial fun _ st => do
            if ¬(StdHttpBridge.ConnState.machine st).halted then
              let dated ← StdHttpBridge.refreshDate config st
              let (m, step) := (StdHttpBridge.ConnState.machine dated).step
              let state := StdHttpBridge.ConnState.mk m (StdHttpBridge.ConnState.requestStream dated)
                (StdHttpBridge.ConnState.timer dated) (StdHttpBridge.ConnState.response dated)
                (StdHttpBridge.ConnState.respStream dated) (StdHttpBridge.ConnState.inputWanted dated)
                (StdHttpBridge.ConnState.handler dated) (StdHttpBridge.ConnState.pendingHead dated)
                (StdHttpBridge.ConnState.dateSecond dated) (StdHttpBridge.ConnState.requestEnded dated)
              if ← outbox.push step.output then
                Pipeline.gate handler outbox step.events state fun _ => do
                  let pending ← StdHttpBridge.processH1Events handler config ctx step.events state
                  let active ← StdHttpBridge.dispatchPendingRequest handler connection.extensions ctx pending
                  poll outbox active
              else StdHttpBridge.reportWriteFailure handler outbox; return .done state
            else return .done st
          cleanup outbox last)) ∧
    Pipeline.gate handler outbox #[.endHeaders head, .needAnswer] state resume = resume () ∧
    0 < (Serial.start.step.1.feed bytes).step.1.reader.input.remainingBytes ∧
    next.step.2.events = #[.endHeaders second, .needAnswer] := by
  have hloop := Pipeline.installed connection config ctx handler
  have hsafe := Pipeline.safe handler outbox state resume safeMethod
  obtain ⟨_, hrem, _, hsecond⟩ := Pipeline.pair pipelined
  exact ⟨hloop, hsafe, hrem, hsecond⟩

/-- Discovery capability probes report the mounted reader presence directly,
independent of any individual stream existence or historical state. -/
public theorem attempt_capability_refines (service : Hydra.Jobset.Service)
    (reader : Option Hydra.Jobset.AttemptLogs.Reader) (ctx : CancellationContext) (s : Token)
    {req : Request Body.Stream} {path : URI.Path} {query : Option URI.Query}
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v2", "jobsets", "attempt-logs"]) :
    ∃ response t,
      Server.Handler.onRequest (Attempt.attemptGateway service reader) req ctx s =
        ⟨.pure (.ok response), t⟩ ∧
      response.line.status = .ok ∧
      StdHttpBridge.bodyData response.body =
        (Json.mkObj [("enabled", toJson reader.isSome)]).compress.toUTF8 :=
  Attempt.capability service reader ctx s target method parts

end Hydra.Web.Http.TransportRefinement
