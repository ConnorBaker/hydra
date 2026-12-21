module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.StdHttpBridge
import HydraFoundationProof.Mutex
import HydraWebGatewayLaws.Http.AsyncBridge
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Std.Http.Data.Body.Stream
import all Std.Http.Data.Response

/-! Correspondence at the boundary between the HTTP server and the jobset service. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http Hydra.Protocol.JobsetGateway Hydra.Web.Http.AsyncBridge

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n epoch segment : String} {s t : Token}

/-- The callback installed by `withServer`, specialized to its private gateway. -/
public def handleRequest (service : Jobset.Service) (req : Request Body.Stream) :
    ContextAsync (Response Body.Full) :=
  Server.Handler.onRequest (Gateway.mk service) req

private theorem dispatch_returns (service : Jobset.Service) (c : Jobset.Command) (s : Token) :
    ∃ answer t, dispatch service c s = .ok answer t := by
  rw [dispatch_outcome]; cases operation service c s <;> exact ⟨_, _, rfl⟩

public theorem jsonDone (status : Status) (payload : Json) (ctx : CancellationContext) (s : Token) :
    ∃ response t, jsonResponse status payload none ctx s = ⟨.pure (.ok response), t⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  unfold jsonResponse Body.Full.ofString
  dsimp only [MonadLift.monadLift, monadLift, liftM, Bind.bind, ReaderT.bind, Pure.pure, ReaderT.pure]
  change ∃ response t, (((liftM (Std.Mutex.new Body.Full.State.ready) : Async _) >>= _) >>= _) s = _ ∧ _
  rw [easync_bind_left (lift_baseIO_async (Std.Mutex.new Body.Full.State.ready) s), bindEAsync (easync_pure_def _ _)]
  exact ⟨_, _, easync_pure_def _ _, rfl, rfl⟩

public theorem handle_route_io {α : Type} {action : IO α} {a : α} {t : Token}
    {f : α → Status × Json} {ctx : CancellationContext} {body : ContextAsync (Response Body.Full)}
    (sel : body = (do let x ← liftM (EAsync.lift action); let (st, pl) := f x; jsonResponse st pl))
    (done : action s = .ok a t) :
    ∃ response u,
      (tryCatch body fun error => do discard (reportFailure error).toBaseIO; unavailable) ctx s =
        ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (f a).1 ∧ StdHttpBridge.bodyData response.body = (f a).2.compress.toUTF8 := by
  obtain ⟨response, u, rendered, code, data⟩ := jsonDone (f a).1 (f a).2 ctx t
  exact ⟨response, u, catchOk (by rw [sel]; exact (bindIO done _ _).trans rendered) _, code, data⟩

/-- Any route that immediately selects `jsonResponse status payload` renders
that exact status and compact JSON body without throwing. -/
public theorem handle_route_json {status : Status} {payload : Json} {ctx : CancellationContext}
    {action : ContextAsync (Response Body.Full)} (sel : action = jsonResponse status payload) :
    ∃ response u,
      (tryCatch action fun error => do discard (reportFailure error).toBaseIO; unavailable) ctx s =
        ⟨.pure (.ok response), u⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  obtain ⟨response, u, rendered, result⟩ := jsonDone status payload ctx s
  exact ⟨response, u, catchOk (sel ▸ rendered) _, result⟩

private theorem readReturns (service : Jobset.Service) (p n epoch segment : String) (s : Token) :
    ∃ status payload t, Historical.read service p n epoch segment s = .ok (status, payload) t := by
  unfold Historical.read; cases segment.toNat?
  · exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩
  · dsimp only; split
    · exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩
    · obtain ⟨answer, t, invoked⟩ := dispatch_returns service (.run p n epoch _) s
      erw [Hydra.WP.EIO.bind_of_ok _ invoked]
      rcases answer with (_ | _) | _ <;> exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩

private theorem routed_reply (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (c : Jobset.Command) (reply : Result c → Status × Json) (old : Value)
    (hroute : route service req = (do
      let answer ← liftM (EAsync.lift (dispatch service c)); let (st, pl) := reply answer; jsonResponse st pl)) :
    ∃ answer t response u,
      dispatch service c s = .ok answer t ∧ handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (reply answer).1 ∧
      StdHttpBridge.bodyData response.body = (reply answer).2.compress.toUTF8 ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial c old)
        [.com .caller .gateway (Value.command c), .com .gateway .caller (Value.result c answer)] final ∧
        final.store .caller () = .result c answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨answer, t, done⟩ := dispatch_returns service c s
  obtain ⟨response, u, rendered, code, data⟩ := handle_route_io (body := route service req) (f := reply) hroute done
  exact ⟨answer, t, response, u, done, rendered, code, data, exchange_trace (dispatched service s) _ old answer ⟨_, done⟩⟩

/-- Routing a decoded historical GET produces exactly the status and body of the endpoint. -/
public theorem routed_history (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment]) :
    ∃ status payload t response u,
      Historical.read service p n epoch segment s = .ok (status, payload) t ∧
      handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  obtain ⟨status, payload, t, done⟩ := readReturns service p n epoch segment s
  obtain ⟨response, u, rendered, code, data⟩ := handle_route_io (body := route service req) (f := id)
    (by delta route; rw [target]; dsimp only; rw [parts, method]; rfl) done
  exact ⟨status, payload, t, response, u, done, rendered, code, data⟩

/-- A 200 response at this parsed request has precisely the UTF-8 body
of a checked answer from this service call. A decoded segment with leading
zeros cannot select the same run. Delivery requires separate evidence. -/
public theorem historical_body_iff (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    {id : Nat} (parsed : segment.toNat? = some id) (bytes : ByteArray) :
    (∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ StdHttpBridge.bodyData response.body = bytes) ↔
    toString id = segment ∧ ¬epoch.trimAscii.isEmpty = true ∧
      ∃ answer t, dispatch service (.run p n epoch id) s =
          .ok (.observed (some (answer, service.logsEnabled))) t ∧
        service.run p n epoch id s = .ok (some answer.val) t ∧
        bytes = (if service.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true
          else toJson answer.val).compress.toUTF8 := by
  obtain ⟨_, _, t, response, u, read, returned, code, data⟩ := routed_history service ctx s target method parts
  constructor
  · rintro ⟨_, _, got, ok, rfl⟩; cases returned.symm.trans got; cases code.symm.trans ok
    obtain ⟨canonical, valid, answer, _, called, rfl⟩ := (historical_ok_iff parsed).mp read
    obtain ⟨served, same⟩ := (run_iff _).mp called; cases eq_of_beq same; exact ⟨canonical, valid, answer, t, called, served, data⟩
  · rintro ⟨canonical, valid, answer, v, called, _, rfl⟩
    cases read.symm.trans ((historical_ok_iff (service := service) (s := s) (t := v) parsed).mpr
      ⟨canonical, valid, answer, service.logsEnabled, called, rfl⟩); exact ⟨response, u, returned, code, data⟩

/-- The installed ordinary POST route waits for this request's full body.
This equality leaves the stream and any scheduled task in place. -/
public theorem routed_trigger (service : Jobset.Service)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "trigger"])
    (media : hasJsonBody req = true) :
    handleRequest service req = (do
      try let bytes ← req.body.readAll (α := ByteArray); Trigger.respond service p n bytes
      catch error => discard (reportFailure error).toBaseIO; unavailable) := by
  unfold handleRequest; change tryCatch (route service req) _ = _
  rw [show route service req = trigger service p n false req by delta route; rw [target]; dsimp only; rw [parts, method]; rfl]
  unfold trigger; rw [media]; rfl

/-- The parsed detail GET returns exactly the checked result's status and
body. Both projected roles can exchange this command and answer. -/
public theorem routed_detail (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n]) (old : Value) :
    ∃ answer t response u,
      dispatch service (.read p n) s = .ok answer t ∧ handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (detailReply answer).1 ∧
      StdHttpBridge.bodyData response.body = (detailReply answer).2.compress.toUTF8 ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial (.read p n) old)
        [.com .caller .gateway (Value.command (.read p n)), .com .gateway .caller (Value.result (.read p n) answer)] final ∧
        final.store .caller () = .result (.read p n) answer ∧ ∀ role, final.net role = .nil :=
  routed_reply service ctx s (.read p n) detailReply old (by delta route; rw [target]; dsimp only; rw [parts, method]; rfl)

section Logs

variable {encoded : String} {activity : Option String} {key : Jobset.LogKey}

end Logs

namespace Ingress

open Std.Http.Protocol Std.Http.Server

/-- A request head, with each nonfinal step asking only for more data.
The final step consumes the buffered input and asks for an answer to one head.
This excludes buffered pipeline tails, continuation decisions and a failure
clearing that head. The body may still be outstanding. -/
public inductive Reads : H1.Machine .receiving → List ByteArray → Request.Head → Prop where
  /-- Only a demand for input precedes the next feed. -/
  | more {machine : H1.Machine .receiving} {size chunk chunks head}
      (wait : machine.step.2.events.toList = [.needMoreData size])
      (rest : Reads (machine.step.1.feed chunk) chunks head) :
      Reads machine (chunk :: chunks) head
  /-- The final step emits the complete head and waits for the response. -/
  | ready {machine : H1.Machine .receiving} {head}
      (done : machine.step.2.events.toList = [.endHeaders head, .needAnswer])
      (empty : machine.step.1.reader.input.remainingBytes = 0) :
      Reads machine [] head

/-- Replay the HTTP/1 receiving machine on the supplied chunks.
A caller must separately establish which bytes and configuration it observed. -/
public def receive (machine : H1.Machine .receiving) : List ByteArray → Option Request.Head
  | [] => match machine.step.2.events.toList with
    | [.endHeaders head, .needAnswer] => if machine.step.1.reader.input.remainingBytes = 0 then some head else none
    | _ => none
  | chunk :: chunks => match machine.step.2.events.toList with
    | [.needMoreData _] => receive (machine.step.1.feed chunk) chunks
    | _ => none

variable {machine : H1.Machine .receiving} {chunks : List ByteArray} {head : Request.Head}

/-- A caller's expected history handle, checked against the decoded origin form.
Require no query and the canonical decoded run number. -/
public def matchesHistory (head : Request.Head) (p n epoch : String) (id : Nat) : Bool :=
  match head.uri with
  | .originForm path none =>
    decide (head.method = .get ∧ path.absolute = true ∧
      path.segments.mapM URI.EncodedSegment.decode = some #["api", "v1", "jobsets", p, n, "runs", epoch, toString id] ∧
      (toString id).toNat? = some id ∧ epoch.trimAscii.isEmpty = false)
  | _ => false

/-- Check an isolated historical GET head with the gateway's configured limits. -/
public def historyHead (chunks : List ByteArray) (p n epoch : String) (id : Nat) : Option Request.Head :=
  (receive { config := Config.toH1Config { maxBodySize := maxRequestBytes } } chunks).filter
    (fun line => matchesHistory line p n epoch id)

#guard Id.run do
  let first := "GET /api/v1/jobsets/%66ixture/pub%6"
  let last := "Cication/runs/%37%31/7 HTTP/1.1\r\nHost: localhost\r\n\r\n"
  let read := fun (chunks : List String) => (historyHead (chunks.map String.toUTF8) "fixture" "publication" "71" 7).isSome
  unless read [first, last] && read [first ++ last] do return false
  for other in ["POST /api/v1/jobsets/fixture/publication/runs/71/7",
      "GET /api/v1/jobsets/fixture/publication/runs/72/7",
      "GET /api/v1/jobsets/fixture/publication/runs/71/07",
      "GET /api/v1/jobsets/fixture/publication/runs/%xx/7"] do
    if read [other ++ " HTTP/1.1\r\nHost: localhost\r\n\r\n"] then return false
  return !(read [first] || read [first ++ last ++ first ++ last])

end Ingress

end Hydra.Web.Http.Observation
