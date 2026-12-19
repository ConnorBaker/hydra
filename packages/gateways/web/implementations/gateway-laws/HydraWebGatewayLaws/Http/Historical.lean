module

public import HydraWebGatewayLaws.Http.Endpoint
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebLocal.Http
import HydraFoundationProof.WP
import HydraFoundationProof.Mutex
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraJobsetApi.Service
import all HydraJobsetApi.Service.Types
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all HydraWebLocal.Http
import all Lean.Data.Json.Printer
import all Std.Async.Basic
import all Std.Http.Data.Body.Full
import all Std.Http.Data.Body.Stream
import all Std.Http.Data.Response
import all Std.Http.Server.Connection

/-! Correspondence at the boundary between the HTTP server and the jobset service. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http
open Hydra.Protocol.JobsetGateway

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n epoch segment : String}
    {s t : Token}

/-- The callback installed by `withServer`, specialized to its private gateway. -/
public def handleRequest (service : Jobset.Service) (req : Request Body.Stream) :
    ContextAsync (Response Body.Full) :=
  Server.Handler.onRequest (Gateway.mk service) req

private theorem routed
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment]) :
    route service req = (do
      let (status, payload) ← EAsync.lift (Historical.read service p n epoch segment)
      jsonResponse status payload) := by
  delta route
  rw [target]
  dsimp only
  rw [parts, method]
  rfl

private theorem baseAsync_pure_eq {α : Type} (a : α) (s : Token) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ := by
  unfold BaseAsync.pure
  exact Hydra.WP.BaseIO.pure_eq _ s

private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α}
    (done : action s = ⟨.pure x, t⟩) (f : α → BaseAsync β) :
    BaseAsync.bind action f .default false s = f x t := by
  unfold BaseAsync.bind
  change ((action.toRawBaseIO : BaseIO (MaybeTask α)) >>= fun t =>
    (BaseAsync.bind.bindAsyncTask Task.Priority.default false t f).toRawBaseIO) s = _
  rw [Hydra.WP.BaseIO.bind_eq]
  change (BaseAsync.bind.bindAsyncTask Task.Priority.default false (action s).val f).toRawBaseIO
    (action s).state = _
  rw [done]
  rfl

private theorem bindEAsync {α β : Type} {x : EAsync IO.Error α} {a : α}
    (done : x s = ⟨.pure (.ok a), t⟩) (f : α → EAsync IO.Error β) :
    (x >>= f) s = f a t := by
  change EAsync.bind x f s = _
  unfold EAsync.bind
  exact bindBase done _

private theorem easync_pure_def {α : Type} (a : α) (s : Token) :
    (EAsync.pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

private theorem easync_pure_eq {α : Type} (a : α) (s : Token) :
    (pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

private theorem easync_pure_bind {α β : Type} (a : α) (f : α → Async β) (s : Token) :
    ((pure a : Async α) >>= f) s = f a s := by
  change EAsync.bind (EAsync.pure a) f s = _
  unfold EAsync.bind EAsync.pure
  exact bindBase (baseAsync_pure_eq _ s) _

private theorem easync_bind_left {α β γ : Type} {x : Async α} {f : α → Async β} {g : β → Async γ}
    {a : α} (done : x s = ⟨.pure (.ok a), t⟩) :
    ((x >>= f) >>= g) s = (f a >>= g) t := by
  change EAsync.bind (EAsync.bind x f) g s = EAsync.bind (f a) g t
  unfold EAsync.bind BaseAsync.bind
  change (((x.toRawBaseIO : BaseIO (MaybeTask (Except IO.Error α))) >>= _) >>= _) s =
    ((f a).toRawBaseIO >>= _) t
  rw [bind_assoc, Hydra.WP.BaseIO.bind_eq]
  change ((BaseAsync.bind.bindAsyncTask Task.Priority.default false (x s).val _).toRawBaseIO >>= _)
    (x s).state = _
  rw [done]
  rfl

private theorem easync_bind_left2 {α β γ δ : Type} {x : Async α} {f : α → Async β}
    {g : β → Async γ} {h : γ → Async δ} {a : α} (done : x s = ⟨.pure (.ok a), t⟩) :
    (((x >>= f) >>= g) >>= h) s = ((f a >>= g) >>= h) t := by
  change EAsync.bind (EAsync.bind (EAsync.bind x f) g) h s =
    EAsync.bind (EAsync.bind (f a) g) h t
  unfold EAsync.bind BaseAsync.bind
  change ((((x.toRawBaseIO : BaseIO (MaybeTask (Except IO.Error α))) >>= _) >>= _) >>= _) s =
    (((f a).toRawBaseIO >>= _) >>= _) t
  rw [bind_assoc, bind_assoc, Hydra.WP.BaseIO.bind_eq]
  unfold BaseAsync.toRawBaseIO
  rw [done]
  dsimp only [BaseAsync.bind.bindAsyncTask, BaseAsync.mk]
  change ((f a).toRawBaseIO >>= fun x => _) t = (((f a).toRawBaseIO >>= _) >>= _) t
  rw [← bind_assoc]

private theorem easync_pure_bind_left {α β γ : Type} (a : α) (f : α → Async β)
    (g : β → Async γ) (s : Token) :
    (((pure a : Async α) >>= f) >>= g) s = (f a >>= g) s :=
  easync_bind_left (easync_pure_eq a s)

private theorem easync_tryFinally_pure {α β : Type} {x : Async α} {c : Option α → Async β}
    {a : α} {b : β} {u : Token}
    (hx : x s = ⟨.pure (.ok a), u⟩) (hc : c (some a) u = ⟨.pure (.ok b), t⟩) :
    EAsync.tryFinally' x c .default false s = ⟨.pure (.ok (a, b)), t⟩ := by
  let x' : BaseAsync (Except IO.Error α) := x
  have hx' : x' s = ⟨.pure (.ok a), u⟩ := hx
  let c' : BaseAsync (Except IO.Error β) := c (some a)
  have hc' : c' u = ⟨.pure (.ok b), t⟩ := hc
  unfold EAsync.tryFinally' BaseAsync.mk
  change BaseAsync.bind x' _ .default false s = _
  rw [bindBase hx']
  dsimp only
  change BaseAsync.bind c' _ .default false u = _
  rw [bindBase hc']
  exact baseAsync_pure_eq _ _

private theorem lift_baseIO_async {α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : Async α) s = ⟨.pure (.ok (x s).val), (x s).state⟩ := by
  change BaseAsync.mk (BaseAsync.map Except.ok (BaseAsync.lift x)) s = _
  unfold BaseAsync.map BaseAsync.lift BaseAsync.toRawBaseIO
  change (((fun x => MaybeTask.map Except.ok .default false x) <$>
    ((x : BaseIO α) >>= (pure ∘ pure : α → BaseIO (MaybeTask α)))) : BaseIO _) s = _
  rw [Hydra.WP.BaseIO.map_eq, Hydra.WP.BaseIO.bind_eq]
  dsimp only [Function.comp_def]
  rw [Hydra.WP.BaseIO.pure_eq]
  rfl

private theorem lift_easync_eq {α : Type} (x : IO α) (s : Token) :
    EAsync.lift x s = ⟨.pure (x.toBaseIO s).val, (x.toBaseIO s).state⟩ := by
  unfold EAsync.lift BaseAsync.lift
  change (x.toBaseIO >>= (pure ∘ pure : _ → BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.bind_eq]
  exact Hydra.WP.BaseIO.pure_eq _ _

private theorem ofIOTask_eq {α : Type} (x : IO (Task α)) (s : Token) :
    Async.ofIOTask x s =
      (match (x.toBaseIO s).val with
       | .ok task => Async.ofAsyncTask (task.map Except.ok)
       | .error err => pure (f := BaseIO) (MaybeTask.pure (Except.error err))) (x.toBaseIO s).state := by
  unfold Async.ofIOTask
  exact bindEAsync (lift_baseIO_async x.toBaseIO s) _

/-- The direct lift preserves the result (including IO errors) and final IO state
of the default lift. It avoids a task for an already computed result.
This comparison does not cover scheduling or cancellation of continuations. -/
public theorem direct_lift {α : Type} (action : IO α) (ctx : CancellationContext) (s : Token) :
    let prior := (liftM action : ContextAsync α) ctx s
    let direct := (liftM (EAsync.lift action) : ContextAsync α) ctx s
    prior.val.get = direct.val.get ∧ prior.state = direct.state := by
  have old : (liftM action : ContextAsync α) ctx s =
      (match ((Task.pure <$> action).toBaseIO s).val with
       | .ok task => Async.ofAsyncTask (task.map Except.ok)
       | .error err => pure (f := BaseIO) (MaybeTask.pure (.error err)))
          ((Task.pure <$> action).toBaseIO s).state :=
    ofIOTask_eq (Task.pure <$> action) s
  have new : (liftM (EAsync.lift action) : ContextAsync α) ctx s =
      ⟨.pure (action.toBaseIO s).val, (action.toBaseIO s).state⟩ :=
    lift_easync_eq action s
  dsimp only
  rw [old, new]
  cases done : action s with
  | ok a u =>
    have h1 : (Task.pure <$> action) s = .ok (Task.pure a) u := by
      rw [map_eq_pure_bind, Hydra.WP.EIO.bind_of_ok _ done]
      exact Hydra.WP.EIO.pure_eq _ _
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr h1, Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
    dsimp only [Async.ofAsyncTask]
    rw [Hydra.WP.BaseIO.pure_eq]
    exact ⟨rfl, rfl⟩
  | error e u =>
    have h1 : (Task.pure <$> action) s = .error e u := by
      rw [map_eq_pure_bind, Hydra.WP.EIO.bind_of_error _ done]
    rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr h1, Hydra.WP.EIO.toBaseIO_eq_error.mpr done]
    dsimp only
    rw [Hydra.WP.BaseIO.pure_eq]
    exact ⟨rfl, rfl⟩

private theorem bindIO {α β : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) (f : α → ContextAsync β) (ctx : CancellationContext) :
    ((liftM (EAsync.lift action) : ContextAsync α) >>= f) ctx s = f x ctx t := by
  have lifted : EAsync.lift action s = ⟨.pure (.ok x), t⟩ := by
    rw [lift_easync_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
  exact bindEAsync lifted (fun a => f a ctx)

private theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  exact baseAsync_pure_eq _ _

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

private theorem readReturns (service : Jobset.Service) (p n epoch segment : String) (s : Token) :
    ∃ status payload t, Historical.read service p n epoch segment s = .ok (status, payload) t := by
  open Hydra.WP Std.WP in
  unfold Historical.read
  cases parsed : segment.toNat? with
  | none => exact ⟨_, _, _, Triple.ok_of (by set_option experimental.vcgen true in vcgen)⟩
  | some id =>
    dsimp only
    split
    · exact ⟨_, _, _, Triple.ok_of (by set_option experimental.vcgen true in vcgen)⟩
    · have returns : ∃ answer t, dispatch service (.run p n epoch id) s = .ok answer t := by
        rw [dispatch_outcome]
        cases operation service _ s with
        | ok reply u =>
          exact ⟨checkReply (detailCapabilities service) (.run p n epoch id) reply, u,
            Triple.ok_of (by set_option experimental.vcgen true in vcgen <;> (rename_i h; cases h); all_goals rfl)⟩
        | error e u =>
          exact ⟨.unavailable, (EIO.toBaseIO (reportFailure e) u).state,
            Triple.ok_of (by set_option experimental.vcgen true in vcgen <;> (rename_i h; cases h); all_goals rfl)⟩
      obtain ⟨answer, t, invoked⟩ := returns
      erw [Hydra.WP.EIO.bind_of_ok _ invoked]
      cases answer with
      | unavailable => exact ⟨_, _, _, Triple.ok_of (by set_option experimental.vcgen true in vcgen)⟩
      | observed result => cases result <;> exact ⟨_, _, _, Triple.ok_of (by set_option experimental.vcgen true in vcgen)⟩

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
  obtain ⟨response, u, rendered, code, data⟩ := jsonDone status payload ctx t
  refine ⟨status, payload, t, response, u, done, ?_, code, data⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  apply catchOk
  rw [routed target method parts]
  erw [bindIO done]
  exact rendered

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
    cases returned.symm.trans got
    cases code.symm.trans ok
    obtain ⟨canonical, valid, answer, logs, called, rfl⟩ := (historical_ok_iff parsed).mp read
    obtain ⟨served, same⟩ := (run_iff _).mp called
    have matchLogs : logs = service.logsEnabled := eq_of_beq same
    subst logs
    exact ⟨canonical, valid, answer, t, called, served, data⟩
  · rintro ⟨canonical, valid, answer, v, called, _, rfl⟩
    have accepted := (historical_ok_iff (service := service) (s := s) (t := v) parsed).mpr
      ⟨canonical, valid, answer, service.logsEnabled, called, rfl⟩
    cases read.symm.trans accepted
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
    split at found
    · rename_i b one
      split at found
      · cases found
      · rename_i x retained
        split at found
        · rename_i checked
          cases found
          exact ⟨project, name, epoch, valid, id, selections, b, one, retained, checked⟩
        · cases found
    · cases found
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
  | none =>
    rw [parsed] at returned
    exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok returned; vcgen; simp_all
  | some key =>
    rw [parsed] at returned
    have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
        (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
    obtain ⟨observed, u, called, result⟩ := step returned
    cases observed with
    | unavailable =>
      exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok result; vcgen; simp_all
    | observed reply =>
      rcases reply with _ | ⟨answer, logs⟩
      · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok result; vcgen; simp_all
      cases located : answer.val.inputs key with
      | missing =>
        simp only [located] at result
        exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok result; vcgen; simp_all
      | unavailable =>
        simp only [located] at result
        have hok : (Status.ok, Json.mkObj [("inputs", .null)]) = (Status.ok, body) ∧ u = t := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok result; vcgen <;> simp_all
        exact (present (Prod.mk.inj hok.1).2.symm).elim
      | observed inputs =>
        simp only [located] at result
        have hok : (Status.ok, Json.mkObj [("inputs", toJson inputs)]) = (Status.ok, body) ∧ u = t := by
          open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok result; vcgen <;> simp_all
        obtain ⟨hpair, rfl⟩ := hok
        exact ⟨key, answer, logs, inputs, rfl, called, located, (Prod.mk.inj hpair).2.symm⟩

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
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.ok_of; vcgen
  have routedInputs : route service req = (do
      let (status, payload) ← EAsync.lift (Historical.inputs service p n epoch segment encoded)
      jsonResponse status payload) := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  obtain ⟨response, u, rendered, code, data⟩ := jsonDone .ok
    (Json.mkObj [("inputs", toJson inputs)]) ctx t
  refine ⟨((run_iff _).mp called).1, response, u, ?_, code, data⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  apply catchOk
  rw [routedInputs]
  erw [bindIO done]
  exact rendered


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
  have selected : route service req = trigger service p n false req := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  unfold handleRequest
  change tryCatch (route service req) _ = _
  rw [selected]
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
  have selected : route service req = (do
      let answer ← EAsync.lift (dispatch service (.read p n))
      let (status, payload) := detailReply answer
      jsonResponse status payload) := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  have returns : ∃ answer t, dispatch service (.read p n) s = .ok answer t := by
    rw [dispatch_outcome]
    cases operation service _ s <;> exact ⟨_, _, rfl⟩
  obtain ⟨answer, t, done⟩ := returns
  obtain ⟨response, u, rendered, code, data⟩ :=
    jsonDone (detailReply answer).1 (detailReply answer).2 ctx t
  refine ⟨answer, t, response, u, done, ?_, code, data,
    exchange_trace (dispatched service s) _ old answer ⟨_, done⟩⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  apply catchOk
  rw [selected]
  erw [bindIO done]
  exact rendered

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
    have status := code.symm.trans ok
    cases answer with
    | unavailable => cases status
    | observed result =>
      cases result with
      | none => cases status
      | some detail =>
        obtain ⟨read, caps⟩ := (detail_iff detail).mp called
        obtain ⟨d, c⟩ := detail
        change c = _ at caps
        subst c
        exact ⟨d, t, read, data⟩
  · rintro ⟨d, v, read, rfl⟩
    have accepted := (detail_iff (service := service) (s := s) (t := v)
      (p := p) (n := n) (d, detailCapabilities service)).mpr ⟨read, rfl⟩
    cases called.symm.trans accepted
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
  apply catchOk
  rw [selectLog service target method parts]
  unfold logRequest
  rw [invalid]
  exact rendered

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
  have returns : ∃ answer t, dispatch service (.log key) s = .ok answer t := by
    rw [dispatch_outcome]
    cases operation service _ s <;> exact ⟨_, _, rfl⟩
  obtain ⟨answer, t, done⟩ := returns
  obtain ⟨response, u, rendered, code, data⟩ :=
    jsonDone (logReply answer).1 (logReply answer).2 ctx t
  refine ⟨answer, t, response, u, done, ?_, code, data,
    exchange_trace (dispatched service s) _ old answer ⟨_, done⟩⟩
  unfold handleRequest
  change (tryCatch (route service req) _) ctx s = _
  apply catchOk
  rw [selectLog service target method parts]
  unfold logRequest
  rw [parsed]
  dsimp only
  erw [bindIO done]
  exact rendered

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
    have status := code.symm.trans ok
    cases answer with
    | unavailable => cases status
    | observed result =>
      cases result with
      | none => cases status
      | some item =>
        obtain ⟨final, trace, _⟩ := trace
        rcases (log_exchange_iff service s _ key (some item)).mp ⟨final, trace⟩ with
          ⟨_, h⟩ | ⟨reader, v, installed, read⟩
        · contradiction
        have good := item.property
        have same : item.val.log.key = key := by
          simp [logMatches, scopedLogMatches, and_assoc] at good
          exact good.1
        exact ⟨reader, item.val, v, installed, read, item.property, same,
          logMatches_derivation item.property, data⟩
  · rintro ⟨reader, observation, v, installed, read, good, _, _, rfl⟩
    rw [dispatch_outcome] at called
    simp [operation, invoke, Jobset.Service.log, installed, read, checkReply, good] at called
    obtain ⟨rfl, rfl⟩ := called
    exact ⟨response, u, returned, code, data⟩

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
  have bad : ¬logMatches key observation := by
    intro good
    rcases crossed with different | different
    · simp [logMatches, scopedLogMatches, different] at good
    · exact different (logMatches_derivation good)
  rw [dispatch_outcome] at called
  simp [operation, invoke, read, checkReply, bad] at called
  obtain ⟨rfl, rfl⟩ := called
  exact ⟨response, u, returned, code, data⟩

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
      rw [receive]
      split
      · split
        · intro h
          cases h
          exact .ready (by assumption) (by assumption)
        · simp
      · simp
    | cons x xs ih =>
      rw [receive]
      split
      · exact fun h => .more (by assumption) (ih h)
      · simp
  · intro read
    induction read with
    | more wait _ ih => rw [receive, wait]; exact ih
    | ready done empty => rw [receive, done]; simp [empty]

open Std.Http.Server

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
  unfold StdHttpBridge.ConnState at state
  unfold StdHttpBridge.processH1Events Connection.processH1Events
  unfold StdHttpBridge.ConnState.pendingHead StdHttpBridge.ConnState.requestStream StdHttpBridge.ConnState.response
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  cases H1.Message.Head.getSize (dir := .receiving) head true with
  | none =>
    dsimp only
    rw [easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind]
    exact ⟨_, _, baseAsync_pure_eq _ _, rfl, rfl, rfl⟩
  | some size =>
    have hset : ∃ u, Body.Stream.setKnownSize state.requestStream (some size) s = ⟨.pure (.ok ()), u⟩ := by
      unfold Body.Stream.setKnownSize
      rw [Hydra.WP.Mutex.atomically_def, Hydra.WP.AtomicT.modify_apply, Hydra.WP.ST.Ref.modifyGet_lift_eq]
      change ∃ u, (Prod.fst <$> EAsync.tryFinally'
        (liftM state.requestStream.state.mutex.lock >>= fun _ =>
          liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state) _))
        (fun _ => liftM state.requestStream.state.mutex.unlock)) s = _
      have hx : ∃ u1, (liftM state.requestStream.state.mutex.lock >>= fun _ =>
          liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state)
            fun a => ((), { a with knownSize := some size })) : Async Unit) s =
          ⟨.pure (.ok ()), u1⟩ := by
        rw [bindEAsync (lift_baseIO_async _ s)]
        exact ⟨_, lift_baseIO_async _ _⟩
      obtain ⟨u1, hx⟩ := hx
      have htf : ∃ u2, (EAsync.tryFinally'
          (liftM state.requestStream.state.mutex.lock >>= fun _ =>
            liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state)
              fun a => ((), { a with knownSize := some size })))
          (fun _ => (liftM state.requestStream.state.mutex.unlock : Async Unit))) s =
          ⟨.pure (.ok ((), ())), u2⟩ :=
        ⟨_, easync_tryFinally_pure (c := fun _ => liftM state.requestStream.state.mutex.unlock)
          hx (lift_baseIO_async _ u1)⟩
      obtain ⟨u2, htf⟩ := htf
      have hmap : ∀ (y : EAsync IO.Error (Unit × Unit)) (w v : Token) (ab : Unit × Unit),
          y w = ⟨.pure (.ok ab), v⟩ →
          (Prod.fst <$> y) w = ⟨.pure (.ok ab.1), v⟩ := by
        intro y w v ab hy
        unfold Functor.map EAsync.instFunctor EAsync.map BaseAsync.map
        change ((fun t => MaybeTask.map (Except.map Prod.fst) .default false t) <$>
          (y.toRawBaseIO : BaseIO _)) w = _
        rw [Hydra.WP.BaseIO.map_eq]
        unfold BaseAsync.toRawBaseIO
        rw [hy]
        rfl
      exact ⟨u2, hmap _ s u2 ((), ()) htf⟩
    obtain ⟨u, hset⟩ := hset
    dsimp only [Body.setKnownSize]
    rw [easync_bind_left2 hset, easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind]
    exact ⟨_, u, baseAsync_pure_eq _ _, rfl, rfl, rfl⟩

/-- Any `processH1Events` execution for `#[.endHeaders head, .needAnswer]` preserves
`ConnState.machine` even on the stream-sized branch. -/
public theorem pending_event_machine {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState β)
    (head : Request.Head) {pending : StdHttpBridge.ConnState β} {s t : Token}
    (done : StdHttpBridge.processH1Events handler config ctx
      #[.endHeaders head, .needAnswer] state s = ⟨.pure (.ok pending), t⟩) :
    StdHttpBridge.ConnState.machine pending = StdHttpBridge.ConnState.machine state := by
  unfold StdHttpBridge.ConnState at state pending
  unfold StdHttpBridge.processH1Events Connection.processH1Events at done
  unfold StdHttpBridge.ConnState.machine
  rw [← Array.forIn_toList] at done
  simp only [List.forIn_cons, List.forIn_nil] at done
  cases size : H1.Message.Head.getSize (dir := .receiving) head true with
  | none =>
    rw [size] at done
    dsimp only at done
    rw [easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind, easync_pure_eq] at done
    cases done
    rfl
  | some sizeVal =>
    rw [size] at done
    have hset : ∃ u, Body.Stream.setKnownSize state.requestStream (some sizeVal) s = ⟨.pure (.ok ()), u⟩ := by
      unfold Body.Stream.setKnownSize
      rw [Hydra.WP.Mutex.atomically_def, Hydra.WP.AtomicT.modify_apply, Hydra.WP.ST.Ref.modifyGet_lift_eq]
      change ∃ u, (Prod.fst <$> EAsync.tryFinally'
        (liftM state.requestStream.state.mutex.lock >>= fun _ =>
          liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state) _))
        (fun _ => liftM state.requestStream.state.mutex.unlock)) s = _
      have hx : ∃ u1, (liftM state.requestStream.state.mutex.lock >>= fun _ =>
          liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state)
            fun a => ((), { a with knownSize := some sizeVal })) : Async Unit) s =
          ⟨.pure (.ok ()), u1⟩ := by
        rw [bindEAsync (lift_baseIO_async _ s)]
        exact ⟨_, lift_baseIO_async _ _⟩
      obtain ⟨u1, hx⟩ := hx
      have htf : ∃ u2, (EAsync.tryFinally'
          (liftM state.requestStream.state.mutex.lock >>= fun _ =>
            liftM (ST.Prim.Ref.modifyGet (Hydra.WP.Mutex.ref state.requestStream.state)
              fun a => ((), { a with knownSize := some sizeVal })))
          (fun _ => (liftM state.requestStream.state.mutex.unlock : Async Unit))) s =
          ⟨.pure (.ok ((), ())), u2⟩ :=
        ⟨_, easync_tryFinally_pure (c := fun _ => liftM state.requestStream.state.mutex.unlock)
          hx (lift_baseIO_async _ u1)⟩
      obtain ⟨u2, htf⟩ := htf
      have hmap : ∀ (y : EAsync IO.Error (Unit × Unit)) (w v : Token) (ab : Unit × Unit),
          y w = ⟨.pure (.ok ab), v⟩ →
          (Prod.fst <$> y) w = ⟨.pure (.ok ab.1), v⟩ := by
        intro y w v ab hy
        unfold Functor.map EAsync.instFunctor EAsync.map BaseAsync.map
        change ((fun t => MaybeTask.map (Except.map Prod.fst) .default false t) <$>
          (y.toRawBaseIO : BaseIO _)) w = _
        rw [Hydra.WP.BaseIO.map_eq]
        unfold BaseAsync.toRawBaseIO
        rw [hy]
        rfl
      exact ⟨u2, hmap _ s u2 ((), ()) htf⟩
    obtain ⟨u, hset⟩ := hset
    dsimp only [Body.setKnownSize] at done
    rw [easync_bind_left2 hset, easync_pure_bind_left, easync_pure_bind_left, easync_pure_bind,
      easync_pure_eq] at done
    cases done
    rfl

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
  rw [pending]
  rfl

/-- This dispatch step has no handler effect without a pending head. -/
public theorem dispatch_idle {σ : Type} [Handler σ] (handler : σ) (extensions : Extensions)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState (Handler.ResponseBody σ))
    (idle : StdHttpBridge.ConnState.pendingHead state = none) :
    StdHttpBridge.dispatchPendingRequest handler extensions ctx state = pure state := by
  unfold StdHttpBridge.ConnState at state
  unfold StdHttpBridge.ConnState.pendingHead at idle
  unfold StdHttpBridge.dispatchPendingRequest Connection.dispatchPendingRequest
  rw [idle]
  rfl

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
    constructor
    · rintro ⟨answer, t, sent, served, data⟩
      exact ⟨answer, t, sent, served, data, fun old =>
        exchange_trace (dispatched service s) _ old _ ⟨t, sent⟩⟩
    · rintro ⟨answer, t, sent, served, data, _⟩
      exact ⟨answer, t, sent, served, data⟩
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
