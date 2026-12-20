module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebLocal.Http
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import HydraWebGatewayLaws.Http.AsyncBridge
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetApi.Service
import all HydraJobsetApi.Service.Types
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all HydraWebLocal.Http
import all Lean.Data.Json.Printer
import all Std.Http.Data.Body.Full
import all Std.Http.Data.Body.Stream
import all Std.Http.Data.Response
import all Std.Http.Server.Connection

/-! Correspondence at the boundary between the HTTP server and the jobset service. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http
open Hydra.Protocol.JobsetGateway
open Hydra.Web.Http.AsyncBridge

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n epoch segment : String}
    {s t : Token}

/-- The callback installed by `withServer`, specialized to its private gateway. -/
public def handleRequest (service : Jobset.Service) (req : Request Body.Stream) :
    ContextAsync (Response Body.Full) :=
  Server.Handler.onRequest (Gateway.mk service) req

private theorem dispatch_returns (service : Jobset.Service) (c : Jobset.Command) (s : Token) :
    ∃ answer t, dispatch service c s = .ok answer t := by
  rw [dispatch_outcome]; cases operation service c s <;> exact ⟨_, _, rfl⟩

/-- The direct lift preserves the result (including IO errors) and final IO state
of the default lift. It avoids a task for an already computed result.
This comparison does not cover scheduling or cancellation of continuations. -/
public theorem direct_lift {α : Type} (action : IO α) (ctx : CancellationContext) (s : Token) :
    let prior := (liftM action : ContextAsync α) ctx s
    let direct := (liftM (EAsync.lift action) : ContextAsync α) ctx s
    prior.val.get = direct.val.get ∧ prior.state = direct.state := by
  have old := ofIOTask_eq (Task.pure <$> action) s
  have new := lift_easync_eq action s
  dsimp only
  change (Async.ofIOTask (Task.pure <$> action) s).val.get = (EAsync.lift action s).val.get ∧
    (Async.ofIOTask (Task.pure <$> action) s).state = (EAsync.lift action s).state
  rw [old, new]
  cases done : action s with
  | ok a u =>
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr (Hydra.WP.EIO.map_of_ok Task.pure done),
      Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
    dsimp only; rw [ofAsyncTask_eq]
    exact ⟨by dsimp only; rw [maybeTask_ofTask_get, maybeTask_pure_get]; rfl, rfl⟩
  | error e u =>
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr (Hydra.WP.EIO.map_of_error Task.pure done),
      Hydra.WP.EIO.toBaseIO_eq_error.mpr done]
    dsimp only; rw [Hydra.WP.BaseIO.pure_eq]; exact ⟨rfl, rfl⟩

private theorem jsonDone (status : Status) (payload : Json) (ctx : CancellationContext) (s : Token) :
    ∃ response t, jsonResponse status payload none ctx s = ⟨.pure (.ok response), t⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  unfold jsonResponse Body.Full.ofString
  dsimp only [MonadLift.monadLift, monadLift, liftM, Bind.bind, ReaderT.bind,
    Pure.pure, ReaderT.pure]
  change ∃ response t, (((liftM (Std.Mutex.new Body.Full.State.ready) : Async _) >>= _) >>= _) s = _ ∧ _
  rw [easync_bind_left (lift_baseIO_async (Std.Mutex.new Body.Full.State.ready) s),
    bindEAsync (easync_pure_def _ _)]
  exact ⟨_, _, easync_pure_def _ _, rfl, rfl⟩

private theorem handle_route_io {α : Type} {action : IO α} {a : α} {t : Token}
    {f : α → Status × Json} {ctx : CancellationContext}
    (sel : route service req = (do let x ← EAsync.lift action; let (st, pl) := f x; jsonResponse st pl))
    (done : action s = .ok a t) :
    ∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (f a).1 ∧ StdHttpBridge.bodyData response.body = (f a).2.compress.toUTF8 := by
  obtain ⟨response, u, rendered, code, data⟩ := jsonDone (f a).1 (f a).2 ctx t
  refine ⟨response, u, ?_, code, data⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  exact catchOk (by rw [sel]; exact (bindIO done _ _).trans rendered) _

private theorem readReturns (service : Jobset.Service) (p n epoch segment : String) (s : Token) :
    ∃ status payload t, Historical.read service p n epoch segment s = .ok (status, payload) t := by
  unfold Historical.read
  cases segment.toNat? with
  | none => exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩
  | some id =>
    dsimp only; split
    · exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩
    · obtain ⟨answer, t, invoked⟩ := dispatch_returns service (.run p n epoch id) s
      erw [Hydra.WP.EIO.bind_of_ok _ invoked]
      rcases answer with result | _
      · cases result <;> exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩
      · exact ⟨_, _, _, Hydra.WP.EIO.pure_eq _ _⟩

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
  obtain ⟨response, u, rendered, code, data⟩ := handle_route_io (f := id)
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
  obtain ⟨status, payload, t, response, u, read, returned, code, data⟩ :=
    routed_history service ctx s target method parts
  constructor
  · rintro ⟨_, _, got, ok, rfl⟩
    cases returned.symm.trans got; cases code.symm.trans ok
    obtain ⟨canonical, valid, answer, logs, called, rfl⟩ := (historical_ok_iff parsed).mp read
    obtain ⟨served, same⟩ := (run_iff _).mp called
    cases eq_of_beq same
    exact ⟨canonical, valid, answer, t, called, served, data⟩
  · rintro ⟨canonical, valid, answer, v, called, _, rfl⟩
    cases read.symm.trans ((historical_ok_iff (service := service) (s := s) (t := v) parsed).mpr
      ⟨canonical, valid, answer, service.logsEnabled, called, rfl⟩)
    exact ⟨response, u, returned, code, data⟩

/-- Positive evidence selects exactly one configured occurrence and one successful
build, with the invocation, derivation and output retained by that build. -/
public theorem inputs_exact {detail : Jobset.RunDetail} {key : Jobset.InputKey}
    {inputs : Jobset.DeclaredInputs} (found : detail.inputs key = .observed inputs) :
    detail.project = key.project ∧ detail.name = key.name ∧ detail.epoch = key.epoch ∧
    ¬key.epoch.trimAscii.isEmpty ∧ detail.run.id = key.id ∧
    detail.selections.toList.filter (· == key.selection) = [key.selection] ∧
    ∃ b, detail.run.builds.toList.filter (·.selection == key.selection) = [b] ∧
      b.declaredInputs = some inputs ∧ inputs.key = key ∧
      inputs.derivationPath = b.derivationPath ∧ (b.status == .succeeded) ∧
      b.outputPath = some inputs.outputPath := by
  unfold Jobset.RunDetail.inputs at found
  split at found
  · rename_i valid
    obtain ⟨project, name, epoch, valid, id, selections⟩ := valid
    split at found <;> [rename_i b one; cases found]
    split at found <;> [cases found; rename_i x retained]
    split at found <;> [rename_i checked; cases found]
    cases found
    exact ⟨project, name, epoch, valid, id, selections, b, one, retained, checked⟩
  · cases found

/-- A positive endpoint result requires a parsed key and a checked historical
answer from this invocation of the gateway, before response serialization. -/
public theorem inputs_returned {encoded : String}
    {body : Json}
    (returned : Historical.inputs service p n epoch segment encoded s = .ok (.ok, body) t)
    (present : body ≠ Json.mkObj [("inputs", .null)]) :
    ∃ key answer logs inputs,
      Historical.inputKey? p n epoch segment encoded = some key ∧
      dispatch service (.run key.project key.name key.epoch key.id) s =
        .ok (.observed (some (answer, logs))) t ∧
      answer.val.inputs key = .observed inputs ∧ body = Json.mkObj [("inputs", toJson inputs)] := by
  unfold Historical.inputs at returned
  cases parsed : Historical.inputKey? p n epoch segment encoded with
  | none => rw [parsed] at returned; cases (Hydra.WP.EIO.pure_ok returned).1
  | some key =>
    rw [parsed] at returned
    obtain ⟨observed, u, called, result⟩ := Hydra.WP.EIO.bind_ok returned
    rcases observed with (_ | ⟨answer, logs⟩) | _
    · cases (Hydra.WP.EIO.pure_ok result).1
    · cases located : answer.val.inputs key <;> simp only [located] at result
      · cases (Hydra.WP.EIO.pure_ok result).1
      · exact (present (Prod.mk.inj (Hydra.WP.EIO.pure_ok result).1).2.symm).elim
      · obtain ⟨hpair, rfl⟩ := Hydra.WP.EIO.pure_ok result
        exact ⟨key, answer, logs, _, rfl, called, located, (Prod.mk.inj hpair).2.symm⟩
    · cases (Hydra.WP.EIO.pure_ok result).1

/-- The installed GET for a parsed key and a positive checked answer emits
the exact declaration selected from the same service call. -/
public theorem inputs_body (ctx : CancellationContext) {encoded : String} {key : Jobset.InputKey}
    {answer} {logs : Bool} {inputs : Jobset.DeclaredInputs}
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "inputs", epoch, segment, encoded])
    (parsed : Historical.inputKey? p n epoch segment encoded = some key)
    (called : dispatch service (.run key.project key.name key.epoch key.id) s =
      .ok (.observed (some (answer, logs))) t)
    (found : answer.val.inputs key = .observed inputs) :
    service.run key.project key.name key.epoch key.id s = .ok (some answer.val) t ∧
    ∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ StdHttpBridge.bodyData response.body =
        (Json.mkObj [("inputs", toJson inputs)]).compress.toUTF8 := by
  have done : Historical.inputs service p n epoch segment encoded s =
      .ok (.ok, Json.mkObj [("inputs", toJson inputs)]) t := by
    simp only [Historical.inputs, parsed]
    erw [Hydra.WP.EIO.bind_of_ok _ called]
    simp only [found]
    exact Hydra.WP.EIO.pure_eq _ _
  exact ⟨((run_iff _).mp called).1, handle_route_io (f := id)
    (by delta route; rw [target]; dsimp only; rw [parts, method]; rfl) done⟩


/-- The installed ordinary POST route waits for this request's full body.
This equality leaves the stream and any scheduled task in place. -/
public theorem routed_trigger (service : Jobset.Service)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "trigger"])
    (media : hasJsonBody req = true) :
    handleRequest service req = (do
      try
        let bytes ← req.body.readAll (α := ByteArray)
        Trigger.respond service p n bytes
      catch error =>
        discard (reportFailure error).toBaseIO
        unavailable) := by
  unfold handleRequest
  change tryCatch (route service req) _ = _
  rw [show route service req = trigger service p n false req by
    delta route; rw [target]; dsimp only; rw [parts, method]; rfl]
  unfold trigger
  rw [media]
  rfl

/-- Given the completed request body and the IO state at resumption, the
ordinary POST continuation prepares the status and exact compact JSON bytes.
This also covers refusal, decoding failure and unavailability. -/
public theorem trigger_body {bytes : ByteArray} {status : Status} {payload : Json}
    (ctx : CancellationContext)
    (done : Trigger.submit service p n bytes s = .ok (status, payload) t) :
    ∃ response u, Trigger.respond service p n bytes ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  unfold Trigger.respond
  erw [bindIO done]
  exact jsonDone status payload ctx t

/-- A durable receipt is prepared for the decoded caller session. The caller
may still lose it, and the same bytes can be returned for a different command. -/
public theorem registered_body {bytes : ByteArray} {id : Nat} {replayed : Bool}
    (ctx : CancellationContext)
    (done : Trigger.submit service p n bytes s =
      .ok (Trigger.reply (.registered id replayed)) t) :
    (∃ response u, Trigger.respond service p n bytes ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .accepted ∧ StdHttpBridge.bodyData response.body =
        (Trigger.reply (.registered id replayed)).2.compress.toUTF8) ∧
    ∃ force key, Trigger.decode bytes = .ok (force, some key) ∧
      let traces := callerTraces (dispatched service s) (.trigger p n force (some key))
      [.request, .response (.observed (.registered id replayed))] ∈ traces ∧
      [.request, .cut] ∈ traces ∧
      ∀ reused, [.request, .response (.observed (.accepted id reused))] ∉ traces := by
  refine ⟨trigger_body ctx done, ?_⟩
  rw [← callerTraces_eq service s reportFailure]
  exact (registration_session_iff reportFailure).mp ⟨_, done⟩

/-- The parsed detail GET returns exactly the checked result's status and
body. Both projected roles can exchange this command and answer. -/
public theorem routed_detail (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n]) (old : Value) :
    ∃ answer t response u,
      dispatch service (.read p n) s = .ok answer t ∧
      handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (detailReply answer).1 ∧
      StdHttpBridge.bodyData response.body = (detailReply answer).2.compress.toUTF8 ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial (.read p n) old)
        [.com .caller .gateway (Value.command (.read p n)),
         .com .gateway .caller (Value.result (.read p n) answer)] final ∧
        final.store .caller () = .result (.read p n) answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨answer, t, done⟩ := dispatch_returns service (.read p n) s
  obtain ⟨response, u, rendered, code, data⟩ := handle_route_io (f := detailReply)
    (by delta route; rw [target]; dsimp only; rw [parts, method]; rfl) done
  exact ⟨answer, t, response, u, done, rendered, code, data,
    exchange_trace (dispatched service s) _ old answer ⟨_, done⟩⟩

/-- A prepared 200 body comes from exactly this project and jobset, with
both capabilities taken from the serving gateway at the same invocation. -/
public theorem detail_body_iff (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n]) (bytes : ByteArray) :
    (∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ StdHttpBridge.bodyData response.body = bytes) ↔
    ∃ (detail : {d : Jobset.Detail // d.project = p ∧ d.name = n}) (t : Token),
      service.read p n s = .ok (some detail.val) t ∧
        let body := withLogFlag service.logsEnabled (toJson detail.val)
        let body := if service.restart.isSome then body.setObjVal! "restartEnabled" true else body
        bytes = (Json.mkObj [("jobset", body)]).compress.toUTF8 := by
  obtain ⟨answer, t, response, u, called, returned, code, data, _⟩ :=
    routed_detail service ctx s target method parts (.command (.read p n))
  constructor
  · rintro ⟨_, _, got, ok, rfl⟩
    cases returned.symm.trans got
    rcases answer with (_ | ⟨d, c⟩) | _ <;> cases code.symm.trans ok
    obtain ⟨read, caps⟩ := (detail_iff (d, c)).mp called
    change c = _ at caps; subst c
    exact ⟨d, t, read, data⟩
  · rintro ⟨d, v, read, rfl⟩
    cases called.symm.trans ((detail_iff (service := service) (s := s) (t := v)
      (p := p) (n := n) (d, detailCapabilities service)).mpr ⟨read, rfl⟩)
    exact ⟨response, u, returned, code, data⟩


section Logs

variable {encoded : String} {activity : Option String} {key : Jobset.LogKey}

/-- Successful decoding preserves the historical address, exact selection,
and both ordinal and subject of any step. Compare parsed JSON values, so
white space and member order do not identify separate logs. -/
public theorem log_key_exact
    (parsed : Historical.logKey? p n epoch segment encoded activity = some key) :
    key.project = p ∧ key.name = n ∧ key.epoch = epoch ∧ toString key.id = segment ∧
    (∃ json, (Json.parse encoded).toOption = some json ∧
      (fromJson? json).toOption = some key.selection ∧ (toJson key.selection == json)) ∧
    match activity with
    | none => key.step = none
    | some text => ∃ step json, key.step = some step ∧
        (Json.parse text).toOption = some json ∧ (fromJson? json).toOption = some step ∧
        (toJson step == json) ∧ step.subject ≠ "" := by
  cases activity <;>
    simp [Historical.logKey?, Historical.inputKey?, decimal?, token?, Option.bind_eq_some_iff,
      guard, Option.pure_def] at parsed
  · obtain ⟨_, _, ⟨⟨_, id⟩, selection, _⟩, rfl⟩ := parsed
    exact ⟨rfl, rfl, rfl, id, selection, rfl⟩
  · obtain ⟨_, _, ⟨⟨_, id⟩, selection, _⟩, step, ⟨json, raw, decoded, same⟩, subject, rfl⟩ := parsed
    exact ⟨rfl, rfl, rfl, id, selection, step, json, rfl, raw, decoded, same, subject⟩

private theorem selectLog (service : Jobset.Service)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some (#["api", "v1", "jobsets", p, n, "logs", epoch, segment, encoded] ++ activity.toArray)) :
    route service req = logRequest service p n epoch segment encoded activity := by
  delta route
  rw [target]
  dsimp only
  rw [parts, method]
  cases activity <;> rfl

/-- An invalid build or step key prepares the fixed 400 body. -/
public theorem log_invalid (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some (#["api", "v1", "jobsets", p, n, "logs", epoch, segment, encoded] ++ activity.toArray))
    (invalid : Historical.logKey? p n epoch segment encoded activity = none) :
    ∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .badRequest ∧ StdHttpBridge.bodyData response.body =
        (Json.mkObj [("code", toJson "invalid_log"), ("error", toJson "invalid log request")]).compress.toUTF8 := by
  obtain ⟨response, u, rendered, code, data⟩ := jsonDone .badRequest
    (Json.mkObj [("code", toJson "invalid_log"), ("error", toJson "invalid log request")]) ctx s
  refine ⟨response, u, ?_, code, data⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  exact catchOk (by rw [selectLog service target method parts, logRequest, invalid]; exact rendered) _

/-- Both installed log GETs use the same full-key command for the service
operation, projected exchange and prepared response. -/
public theorem routed_log (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some (#["api", "v1", "jobsets", p, n, "logs", epoch, segment, encoded] ++ activity.toArray))
    (parsed : Historical.logKey? p n epoch segment encoded activity = some key) (old : Value) :
    ∃ answer t response u,
      dispatch service (.log key) s = .ok answer t ∧
      handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (logReply answer).1 ∧
      StdHttpBridge.bodyData response.body = (logReply answer).2.compress.toUTF8 ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial (.log key) old)
        [.com .caller .gateway (Value.command (.log key)),
         .com .gateway .caller (Value.result (.log key) answer)] final ∧
        final.store .caller () = .result (.log key) answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨answer, t, done⟩ := dispatch_returns service (.log key) s
  obtain ⟨response, u, rendered, code, data⟩ := handle_route_io (f := logReply)
    (by rw [selectLog service target method parts, logRequest, parsed]) done
  exact ⟨answer, t, response, u, done, rendered, code, data,
    exchange_trace (dispatched service s) _ old answer ⟨_, done⟩⟩

/-- Successful v1 bytes come from the installed reader on this exact key.
Even if the same derivation occurs twice, the log remains derivation-scoped. -/
public theorem log_body_iff (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some (#["api", "v1", "jobsets", p, n, "logs", epoch, segment, encoded] ++ activity.toArray))
    (parsed : Historical.logKey? p n epoch segment encoded activity = some key) (bytes : ByteArray) :
    (∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ StdHttpBridge.bodyData response.body = bytes) ↔
    ∃ reader observation t, service.logReader = some reader ∧
      reader key s = .ok (some observation) t ∧ logMatches key observation ∧
      observation.log.key = key ∧ observation.logScope = .derivation ∧
      bytes = (toJson observation).compress.toUTF8 := by
  obtain ⟨answer, t, response, u, called, returned, code, data, trace⟩ :=
    routed_log service ctx s target method parts parsed (.command (.log key))
  constructor
  · rintro ⟨_, _, got, ok, rfl⟩
    cases returned.symm.trans got
    rcases answer with (_ | item) | _ <;> cases code.symm.trans ok
    obtain ⟨final, trace, _⟩ := trace
    rcases (log_exchange_iff service s _ key (some item)).mp ⟨final, trace⟩ with
      ⟨_, h⟩ | ⟨reader, v, installed, read⟩
    · contradiction
    have good := item.property
    exact ⟨reader, item.val, v, installed, read, good,
      (by simp [logMatches, scopedLogMatches, and_assoc] at good; exact good.1),
      logMatches_derivation good, data⟩
  · rintro ⟨reader, observation, v, installed, read, good, _, _, rfl⟩
    rw [dispatch_outcome] at called
    simp [operation, invoke, Jobset.Service.log, installed, read, checkReply, good] at called
    obtain ⟨rfl, rfl⟩ := called; exact ⟨response, u, returned, code, data⟩

/-- The installed route reports a gateway failure for a crossed key or
attempt-scoped text, even when the derivation path is the same. -/
public theorem log_rejected (service : Jobset.Service) (ctx : CancellationContext)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some (#["api", "v1", "jobsets", p, n, "logs", epoch, segment, encoded] ++ activity.toArray))
    (parsed : Historical.logKey? p n epoch segment encoded activity = some key)
    {observation : Jobset.LogObservation}
    (read : service.log key s = .ok (some observation) t)
    (crossed : observation.log.key ≠ key ∨ observation.logScope ≠ .derivation) :
    ∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .internalServerError ∧ StdHttpBridge.bodyData response.body =
        (Json.mkObj [("error", toJson "gateway request failed")]).compress.toUTF8 := by
  obtain ⟨answer, _, response, u, called, returned, code, data, _⟩ :=
    routed_log service ctx s target method parts parsed (.command (.log key))
  have bad : ¬logMatches key observation := fun good => by
    rcases crossed with different | different
    · simp [logMatches, scopedLogMatches, different] at good
    · exact different (logMatches_derivation good)
  rw [dispatch_outcome] at called
  simp [operation, invoke, read, checkReply, bad] at called
  obtain ⟨rfl, rfl⟩ := called; exact ⟨response, u, returned, code, data⟩

end Logs

namespace Ingress

open Std.Http.Protocol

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
  | [] =>
    match machine.step.2.events.toList with
    | [.endHeaders head, .needAnswer] =>
      if machine.step.1.reader.input.remainingBytes = 0 then some head else none
    | _ => none
  | chunk :: chunks =>
    match machine.step.2.events.toList with
    | [.needMoreData _] => receive (machine.step.1.feed chunk) chunks
    | _ => none

variable {machine : H1.Machine .receiving} {chunks : List ByteArray} {head : Request.Head}

/-- The checker recognizes exactly these event traces. -/
public theorem receive_iff : receive machine chunks = some head ↔ Reads machine chunks head := by
  constructor
  · induction chunks generalizing machine with
    | nil =>
      rw [receive]; split
      · split
        · intro h; cases h; exact .ready (by assumption) (by assumption)
        · simp
      · simp
    | cons x xs ih => rw [receive]; split; exact fun h => .more (by assumption) (ih h); simp
  · intro read
    induction read with
    | more wait _ ih => rw [receive, wait]; exact ih
    | ready done empty => rw [receive, done]; simp [empty]

open Std.Http.Server

private theorem setKnownSize_ok (stream : Body.Stream) (size : Body.Length) (s : Token) :
    ∃ u, Body.Stream.setKnownSize stream (some size) s = ⟨.pure (.ok ()), u⟩ := by
  unfold Body.Stream.setKnownSize
  rw [Hydra.WP.Mutex.atomically_def, Hydra.WP.AtomicT.modify_apply, Hydra.WP.ST.Ref.modifyGet_lift_eq]
  have hx : ∃ u1, (liftM stream.state.mutex.lock >>= fun _ =>
      liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref stream.state)
        fun a => ((), { a with knownSize := some size })) : Async Unit) s = ⟨.pure (.ok ()), u1⟩ := by
    rw [bindEAsync (lift_baseIO_async _ s)]; exact ⟨_, lift_baseIO_async _ _⟩
  obtain ⟨u1, hx⟩ := hx
  exact ⟨_, easync_map_eq Prod.fst
    (easync_tryFinally_pure (c := fun _ => liftM stream.state.mutex.unlock) hx (lift_baseIO_async _ u1))⟩

private theorem pending_event_spec {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState β)
    (head : Request.Head) (s : Token) :
    ∃ next t, StdHttpBridge.processH1Events handler config ctx
      #[.endHeaders head, .needAnswer] state s = ⟨.pure (.ok next), t⟩ ∧
      StdHttpBridge.ConnState.pendingHead next = some head ∧
      StdHttpBridge.ConnState.requestStream next = StdHttpBridge.ConnState.requestStream state ∧
      StdHttpBridge.ConnState.response next = StdHttpBridge.ConnState.response state ∧
      StdHttpBridge.ConnState.machine next = StdHttpBridge.ConnState.machine state := by
  unfold StdHttpBridge.ConnState at state
  unfold StdHttpBridge.processH1Events Connection.processH1Events
  unfold StdHttpBridge.ConnState.pendingHead StdHttpBridge.ConnState.requestStream
    StdHttpBridge.ConnState.response StdHttpBridge.ConnState.machine
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  cases H1.Message.Head.getSize (dir := .receiving) head true with
  | none =>
    dsimp only
    rw [easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind]
    exact ⟨_, _, easync_pure_eq _ _, rfl, rfl, rfl, rfl⟩
  | some size =>
    obtain ⟨u, hset⟩ := setKnownSize_ok state.requestStream size s
    dsimp only [Body.setKnownSize]
    rw [easync_bind_left2 hset, easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind]
    exact ⟨_, u, easync_pure_eq _ _, rfl, rfl, rfl, rfl⟩

/-- On the final event pair of `Reads`, the pinned stream updates any known
size immediately. The pending head belongs to the same request stream and
response channel. -/
public theorem pending_event {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState β)
    (head : Request.Head) (s : Token) :
    ∃ next t, StdHttpBridge.processH1Events handler config ctx
      #[.endHeaders head, .needAnswer] state s = ⟨.pure (.ok next), t⟩ ∧
      StdHttpBridge.ConnState.pendingHead next = some head ∧
      StdHttpBridge.ConnState.requestStream next = StdHttpBridge.ConnState.requestStream state ∧
      StdHttpBridge.ConnState.response next = StdHttpBridge.ConnState.response state := by
  obtain ⟨next, t, h, hp, hr, hresp, _⟩ := pending_event_spec handler config ctx state head s
  exact ⟨next, t, h, hp, hr, hresp⟩

/-- Any `processH1Events` execution for `#[.endHeaders head, .needAnswer]` preserves
`ConnState.machine` even on the stream-sized branch. -/
public theorem pending_event_machine {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState β)
    (head : Request.Head) {pending : StdHttpBridge.ConnState β} {s t : Token}
    (done : StdHttpBridge.processH1Events handler config ctx
      #[.endHeaders head, .needAnswer] state s = ⟨.pure (.ok pending), t⟩) :
    StdHttpBridge.ConnState.machine pending = StdHttpBridge.ConnState.machine state := by
  obtain ⟨_, _, h, _, _, _, hm⟩ := pending_event_spec handler config ctx state head s
  cases h.symm.trans done
  exact hm

/-- At a pending head the server starts the installed callback with this
connection's request stream. The continuation targets the response channel
captured here, even if a subsequent request uses another channel. -/
public theorem dispatch_pending {σ : Type} [Handler σ] (handler : σ) (extensions : Extensions)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState (Handler.ResponseBody σ))
    (head : Request.Head) (pending : StdHttpBridge.ConnState.pendingHead state = some head) :
    StdHttpBridge.dispatchPendingRequest handler extensions ctx state = (do
      let task ← (Server.Handler.onRequest handler
        { line := head, body := StdHttpBridge.ConnState.requestStream state, extensions } ctx).asTask
      BaseIO.chainTask task (discard ∘ (StdHttpBridge.ConnState.response state).send)
      return StdHttpBridge.ConnState.mk
        (StdHttpBridge.ConnState.machine state) (StdHttpBridge.ConnState.requestStream state)
        (StdHttpBridge.ConnState.timer state) (StdHttpBridge.ConnState.response state)
        (StdHttpBridge.ConnState.respStream state) (StdHttpBridge.ConnState.inputWanted state)
        (StdHttpBridge.ConnHandlerState.running task) none (StdHttpBridge.ConnState.dateSecond state)
        (StdHttpBridge.ConnState.requestEnded state)) := by
  unfold StdHttpBridge.ConnState at state
  unfold StdHttpBridge.ConnState.pendingHead at pending
  unfold StdHttpBridge.dispatchPendingRequest Connection.dispatchPendingRequest
  rw [pending]; rfl

/-- This dispatch step has no handler effect without a pending head. -/
public theorem dispatch_idle {σ : Type} [Handler σ] (handler : σ) (extensions : Extensions)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState (Handler.ResponseBody σ))
    (idle : StdHttpBridge.ConnState.pendingHead state = none) :
    StdHttpBridge.dispatchPendingRequest handler extensions ctx state = pure state := by
  unfold StdHttpBridge.ConnState at state
  unfold StdHttpBridge.ConnState.pendingHead at idle
  unfold StdHttpBridge.dispatchPendingRequest Connection.dispatchPendingRequest
  rw [idle]; rfl

/-- A caller's expected history handle, checked against the decoded origin form.
Require no query and the canonical decoded run number. -/
public def matchesHistory (head : Request.Head) (p n epoch : String) (id : Nat) : Bool :=
  match head.uri with
  | .originForm path none =>
    decide (head.method = .get ∧ path.absolute = true ∧
      path.segments.mapM URI.EncodedSegment.decode =
        some #["api", "v1", "jobsets", p, n, "runs", epoch, toString id] ∧
      (toString id).toNat? = some id ∧ epoch.trimAscii.isEmpty = false)
  | _ => false


/-- Check an isolated historical GET head with the gateway's configured limits. -/
public def historyHead (chunks : List ByteArray) (p n epoch : String) (id : Nat) : Option Request.Head :=
  (receive { config := Config.toH1Config { maxBodySize := maxRequestBytes } } chunks).filter
    (fun line => matchesHistory line p n epoch id)

/-- The exact request head selected by replay reaches the checked run handler
when used as the line of the callback request. The stream and extensions
are arbitrary. No completion of a network write is asserted. -/
public theorem history_body {id : Nat} (checked : historyHead chunks p n epoch id = some req.line)
    (service : Jobset.Service) (ctx : CancellationContext) (s : Token) (bytes : ByteArray) :
    Reads { config := Config.toH1Config { maxBodySize := maxRequestBytes } } chunks req.line ∧
    ((∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ StdHttpBridge.bodyData response.body = bytes) ↔
      ∃ answer t, dispatch service (.run p n epoch id) s =
          .ok (.observed (some (answer, service.logsEnabled))) t ∧
        service.run p n epoch id s = .ok (some answer.val) t ∧
        bytes = (if service.logsEnabled then (toJson answer.val).setObjVal! "logsEnabled" true
          else toJson answer.val).compress.toUTF8 ∧
        ∀ old, let cmd := Jobset.Command.run p n epoch id
               let result : Result cmd := .observed (some (answer, service.logsEnabled))
               ∃ final, (endpointLts (dispatched service s)).MTr (initial cmd old)
                 [.com .caller .gateway (Value.command cmd), .com .gateway .caller (Value.result cmd result)] final ∧
                 final.store .caller () = .result cmd result ∧ ∀ role, final.net role = .nil) := by
  obtain ⟨read, target⟩ := Option.filter_eq_some_iff.mp checked
  refine ⟨receive_iff.mp read, ?_⟩
  unfold matchesHistory at target
  split at target
  · obtain ⟨method, _, parts, parsed, epochOk⟩ := of_decide_eq_true target
    rw [historical_body_iff service ctx s (by assumption) method parts parsed]
    simp only [epochOk, Bool.false_eq_true, not_false_eq_true, true_and]
    exact ⟨fun ⟨answer, t, sent, served, data⟩ => ⟨answer, t, sent, served, data,
      fun old => exchange_trace (dispatched service s) _ old _ ⟨t, sent⟩⟩,
      fun ⟨answer, t, sent, served, data, _⟩ => ⟨answer, t, sent, served, data⟩⟩
  · contradiction

#guard Id.run do
  let first := "GET /api/v1/jobsets/%66ixture/pub%6"
  let last := "Cication/runs/%37%31/7 HTTP/1.1\r\nHost: localhost\r\n\r\n"
  let read := fun (chunks : List String) =>
    (historyHead (chunks.map String.toUTF8) "fixture" "publication" "71" 7).isSome
  unless read [first, last] && read [first ++ last] do return false
  for other in ["POST /api/v1/jobsets/fixture/publication/runs/71/7",
      "GET /api/v1/jobsets/fixture/publication/runs/72/7",
      "GET /api/v1/jobsets/fixture/publication/runs/71/07",
      "GET /api/v1/jobsets/fixture/publication/runs/%xx/7"] do
    if read [other ++ " HTTP/1.1\r\nHost: localhost\r\n\r\n"] then return false
  return !(read [first] || read [first ++ last ++ first ++ last])

end Ingress

end Hydra.Web.Http.Observation
