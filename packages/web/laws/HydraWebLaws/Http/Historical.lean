import HydraWebLaws.Http.Endpoint
import HydraWebLocal.Http
import Batteries.Tactic.OpenPrivate

/-! Correspondence at the boundary between the HTTP server and the historical run service. -/

namespace Hydra.Web.Http.Observation

open Lean Std Async Std.Http
open Hydra.Protocol.JobsetGateway
open private Gateway Gateway.mk instHandlerGateway in withServer
open private route in instHandlerGateway
open private jsonResponse in route
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : Jobset.Service} {req : Request Body.Stream}
    {path : URI.Path} {query : Option URI.Query} {p n epoch segment : String}
    {s t : Token}

/-- The callback installed by `withServer`, specialized to its private gateway. -/
def handleRequest (service : Jobset.Service) (req : Request Body.Stream) :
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

/-- The direct lift preserves the result (including IO errors) and final IO state
of the default lift. It avoids a task for an already computed result.
This comparison does not cover scheduling or cancellation of continuations. -/
theorem direct_lift {α : Type} (action : IO α) (ctx : CancellationContext) (s : Token) :
    let prior := (liftM action : ContextAsync α) ctx s
    let direct := (liftM (EAsync.lift action) : ContextAsync α) ctx s
    prior.val.get = direct.val.get ∧ prior.state = direct.state := by
  have old : (liftM action : ContextAsync α) ctx s =
      (match ((Task.pure <$> action).toBaseIO s).val with
       | .ok task => Async.ofAsyncTask (task.map Except.ok)
       | .error err => pure (f := BaseIO) (MaybeTask.pure (.error err)))
          ((Task.pure <$> action).toBaseIO s).state := by rfl
  have new : (liftM (EAsync.lift action) : ContextAsync α) ctx s =
      ⟨.pure (action.toBaseIO s).val, (action.toBaseIO s).state⟩ := by rfl
  dsimp only
  rw [old, new]
  have m : (Task.pure <$> action) = EST.bind action (EST.pure ∘ Task.pure) := rfl
  rw [m]
  cases done : action s <;> simp only [EIO.toBaseIO, EST.bind, done] <;> exact ⟨rfl, rfl⟩

open private BaseAsync.bind.bindAsyncTask in BaseAsync.bind

private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α}
    (done : action s = ⟨.pure x, t⟩) (f : α → BaseAsync β) :
    BaseAsync.bind action f .default false s = f x t := by
  change BaseAsync.bind.bindAsyncTask .default false (action s).val f (action s).state = _
  rw [done]
  rfl

private theorem bindIO {α β : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) (f : α → ContextAsync β) (ctx : CancellationContext) :
    ((liftM (EAsync.lift action) : ContextAsync α) >>= f) ctx s = f x ctx t := by
  have lifted : EAsync.lift action s = ⟨.pure (.ok x), t⟩ := by
    change ST.Out.mk (MaybeTask.pure (action.toBaseIO s).val) (action.toBaseIO s).state = _
    simp only [EIO.toBaseIO, done]
  change EAsync.bind (EAsync.lift action) (fun a => f a ctx) s = _
  unfold EAsync.bind BaseAsync.mk
  rw [bindBase lifted]

private theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  rfl

open private Std.Http.Body.Full.State Std.Http.Body.Full.State.ready from Std.Http.Data.Body.Full
private theorem jsonDone (status : Status) (payload : Json) (ctx : CancellationContext) (s : Token) :
    ∃ response t, jsonResponse status payload none ctx s = ⟨.pure (.ok response), t⟩ ∧
      response.line.status = status ∧ Std.Http.Body.Full.data response.body = payload.compress.toUTF8 := by
  let made := Std.Mutex.new Std.Http.Body.Full.State.ready s
  exact ⟨_, made.state, rfl, rfl, rfl⟩

private theorem readReturns (service : Jobset.Service) (p n epoch segment : String) (s : Token) :
    ∃ status payload t, Historical.read service p n epoch segment s = .ok (status, payload) t := by
  unfold Historical.read
  cases parsed : segment.toNat? with
  | none => exact ⟨_, _, _, rfl⟩
  | some id =>
    dsimp only
    split
    · exact ⟨_, _, _, rfl⟩
    · have returns : ∃ answer t, dispatch service (.run p n epoch id) s = .ok answer t := by
        rw [dispatch_outcome]
        cases operation service _ s <;> exact ⟨_, _, rfl⟩
      obtain ⟨answer, t, invoked⟩ := returns
      erw [Hydra.EST.bind_of_ok _ invoked]
      cases answer with
      | unavailable => exact ⟨_, _, _, rfl⟩
      | observed result => cases result <;> exact ⟨_, _, _, rfl⟩

/-- Routing a decoded historical GET produces exactly the status and body of the endpoint. -/
theorem routed_history (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment]) :
    ∃ status payload t response u,
      Historical.read service p n epoch segment s = .ok (status, payload) t ∧
      handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = status ∧ Std.Http.Body.Full.data response.body = payload.compress.toUTF8 := by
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
theorem historical_body_iff (service : Jobset.Service) (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v1", "jobsets", p, n, "runs", epoch, segment])
    {id : Nat} (parsed : segment.toNat? = some id) (bytes : ByteArray) :
    (∃ response u, handleRequest service req ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = .ok ∧ Std.Http.Body.Full.data response.body = bytes) ↔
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

end Hydra.Web.Http.Observation
