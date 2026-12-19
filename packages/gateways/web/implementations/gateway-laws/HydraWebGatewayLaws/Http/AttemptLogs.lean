module

public import HydraJobsetApi.AttemptLogs
public import HydraSessions.AuthorityCall
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
public import HydraWebLocal.Http
import HydraFoundationProof.WP
import all HydraJobsetApi.AttemptLogs
import all HydraSessions.AuthorityCall
import all HydraWebLocal.Http
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Lean.Data.Json.Printer
import all Std.Async.Basic
import all Std.Http.Data.Body.Full
import all Std.Http.Data.Response
-- `Std.Sync.Mutex` internals kept via `HydraWebLocal.Http` / `import all` for `Std.Mutex.new` in `jsonDone`.

/-! One explicitly addressed jobset log at the HTTP callback. -/

namespace Hydra.Web.Http.Attempt

open Lean Std Async Std.Http Hydra.Jobset Hydra.Jobset.AttemptLogs

local notation "Token" => ST.Internal.Void IO.RealWorld

public noncomputable def AttemptGateway : Type :=
  Hydra.Web.Http.Gateway

public noncomputable def attemptGateway (service : Hydra.Jobset.Service)
    (reader : Option Reader) : AttemptGateway :=
  reader.elim (Gateway.mk service) (Gateway.withAttempts service)

public noncomputable def attemptOnRequest (gateway : AttemptGateway)
    (req : Request Body.Stream) : ContextAsync (Response Body.Full) :=
  Server.Handler.onRequest (σ := Hydra.Web.Http.Gateway) gateway req

public noncomputable instance : Server.Handler AttemptGateway where
  ResponseBody := Body.Full
  responseBodyInstance := inferInstance
  onRequest := attemptOnRequest

private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α} {s t : Token}
    (done : action s = ⟨.pure x, t⟩) (f : α → BaseAsync β) :
    BaseAsync.bind action f .default false s = f x t := by
  change BaseAsync.bind.bindAsyncTask .default false (action s).val f (action s).state = _
  rw [done]
  rfl

private theorem bindIO {α β : Type} {action : IO α} {x : α} {s t : Token}
    (done : action s = .ok x t) (f : α → ContextAsync β) (ctx : CancellationContext) :
    ((liftM (EAsync.lift action) : ContextAsync α) >>= f) ctx s = f x ctx t := by
  have lifted : EAsync.lift action s = ⟨.pure (.ok x), t⟩ := by
    change ST.Out.mk (MaybeTask.pure (action.toBaseIO s).val) (action.toBaseIO s).state = _
    rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
  change EAsync.bind (EAsync.lift action) (fun a => f a ctx) s = _
  unfold EAsync.bind BaseAsync.mk
  rw [bindBase lifted]

private theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    {s t : Token} (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  rfl

private theorem jsonDone (status : Std.Http.Status) (payload : Json) (ctx : CancellationContext) (s : Token) :
    ∃ response t, jsonResponse status payload none ctx s = ⟨.pure (.ok response), t⟩ ∧
      response.line.status = status ∧ StdHttpBridge.bodyData response.body = payload.compress.toUTF8 := by
  let made := Std.Mutex.new Std.Http.Body.Full.State.ready s
  exact ⟨_, made.state, rfl, rfl, rfl⟩

variable {reader : Option Reader} {req : Request Body.Stream}
  {path : URI.Path} {query : Option URI.Query} {s t : Token} {bytes : ByteArray}
  {binding : LogBinding} {answer : AttemptLogs.Observation}

/-- Discovery reports whether this mount has a reader. It does not inspect
the latest invocation or promise that any individual stream exists. -/
public theorem capability (service : Hydra.Jobset.Service) (reader : Option Reader)
    (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", "attempt-logs"]) :
    ∃ response t, Server.Handler.onRequest (attemptGateway service reader) req ctx s =
        ⟨.pure (.ok response), t⟩ ∧ response.line.status = .ok ∧
      StdHttpBridge.bodyData response.body =
        (Json.mkObj [("enabled", toJson reader.isSome)]).compress.toUTF8 := by
  let payload := Json.mkObj [("enabled", toJson reader.isSome)]
  have selected : route service req reader = jsonResponse .ok payload := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  obtain ⟨response, t, rendered, result⟩ := jsonDone .ok payload ctx s
  refine ⟨response, t, ?_, result⟩
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> change (tryCatch (route service req _) _) ctx s = _ <;>
    rw [selected] <;> exact catchOk rendered _

/-- Both the default and opt-in listeners select the same typed operation.
The stream read remains in the server's asynchronous context. -/
public theorem routed (service : Hydra.Jobset.Service) (reader : Option Reader)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", "attempt-logs"])
    (media : hasJsonBody req = true) :
    Server.Handler.onRequest (attemptGateway service reader) req = (do
      try
        let body ← req.body.readAll (α := ByteArray)
        respond reader body
      catch error =>
        discard (reportFailure error).toBaseIO
        unavailable) := by
  have selected : route service req reader = request reader req := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    rfl
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> change tryCatch (route service req _) _ = _ <;>
    rw [selected] <;> unfold request <;> rw [media] <;> rfl

/-- Every result of this completed body comes from the reader mounted here
at the state where the body was resumed. -/
public theorem submit_iff {rendered : Std.Http.Status × Json} (decoded : decode bytes = some binding) :
    submit reader bytes s = .ok rendered t ↔
      ∃ a, observe reader binding s = .ok a t ∧ rendered = reply a := by
  simp only [submit, decoded]
  have hbind : (observe reader binding >>= fun a => pure (reply a)) s = .ok rendered t ↔
      ∃ a u, observe reader binding s = .ok a u ∧ (pure (reply a) : IO _) u = .ok rendered t := by
    open Hydra.WP Std.WP in
    constructor
    · intro h; set_option experimental.vcgen true in apply Triple.of_ok h; vcgen; subst_vars; exact ⟨_, _, ‹_›, rfl⟩
    · rintro ⟨a, u, hx, hf⟩; exact Hydra.WP.EIO.bind_of_ok _ hx ▸ hf
  erw [hbind]
  constructor
  · rintro ⟨a, u, call, done⟩
    have hok : reply a = rendered ∧ u = t := by
      open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen <;> simp_all
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨a, call, rfl⟩
  · rintro ⟨a, call, rfl⟩
    refine ⟨a, t, call, ?_⟩
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.ok_of; vcgen

/-- A 200 response requires the exact retained pair from this reader call.
A missing or inconsistent pair cannot select any other stream. -/
public theorem success {body : Json} (decoded : decode bytes = some binding)
    (sent : submit reader bytes s = .ok (.ok, body) t) :
    ∃ port log, reader = some port ∧ port.lookup binding s = .ok (some (binding, log)) t ∧
      body = toJson log ∧ log.logScope = .attempt binding.identity ∧
      log.log.key = binding.key ∧ log.log.derivationPath = binding.derivationPath := by
  obtain ⟨a, observed, response⟩ := (submit_iff decoded).mp sent
  cases a <;> cases response
  rename_i log
  cases reader with
  | none => cases observed
  | some port =>
    have run : observe (some port) binding s = match port.lookup binding s with
      | .error _ u => .ok .unavailable u
      | .ok row u => .ok (classify binding row) u := by
      open Hydra.WP Std.WP in
      unfold observe
      dsimp only
      cases call : port.lookup binding s with
      | error e u =>
        set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
          (first | (rename_i h; rw [call] at h; cases h; rfl) | (rename_i h; rw [call] at h; cases h))
      | ok row u =>
        set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
          (first | (rename_i h; rw [call] at h; cases h; rfl) | (rename_i h; rw [call] at h; cases h))
    rw [run] at observed
    cases call : port.lookup binding s with
    | error =>
      rw [call] at observed
      cases observed
    | ok row u =>
      rw [call] at observed
      rcases row with _ | ⟨retained, candidate⟩
      · simp only [classify] at observed; cases observed
      simp only [classify] at observed
      split at observed
      · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok observed; vcgen
      · rename_i checked
        cases observed
        obtain ⟨rfl, rfl, scope, key, path⟩ := checked_exact checked
        exact ⟨port, _, rfl, call, rfl, scope, key, path⟩

/-- The checked read returns the provider's own assessment and exit code
under the exact requested binding, even if the log has been pruned. -/
public theorem result_exact {lookup : LogBinding → IO (Option CommandResult)} {result : CommandResult}
    (ok : readResult lookup binding s = .ok (some result) t) :
    validBinding binding = true ∧ lookup binding s = .ok (some result) t ∧
      result.binding = binding ∧ result.status ≠ .pending ∧ result.status ≠ .running := by
  unfold readResult at ok
  cases valid : validBinding binding <;> simp only [valid, Bool.false_eq_true, ↓reduceIte] at ok
  · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : Token}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨row, u, found, done⟩ := step ok
  cases row with
  | none => exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen; simp_all
  | some value =>
    dsimp only at done
    cases accepted : value.matches binding <;>
      simp only [accepted, Bool.false_eq_true, ↓reduceIte] at done
    · exfalso; open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen
    · have hok : value = result ∧ u = t := by
        open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok done; vcgen <;> simp_all
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, found, CommandResult.matches_iff.mp accepted⟩

open Hydra.Protocol.AuthorityCall

/-- A permitted response is an outcome of this particular observation port. -/
public def answers (reader : Option Reader) (binding : LogBinding) (a : AttemptLogs.Observation) : Prop :=
  ∃ before after, observe reader binding before = .ok a after

/-- The gateway prepares the exact bytes. The same observation permits a
correlated exchange in the projected protocol and the caller's local session.
Socket delivery remains a separate obligation. -/
public theorem exchange (ctx : CancellationContext) (old : Value LogBinding AttemptLogs.Observation)
    (decoded : decode bytes = some binding) (seen : observe reader binding s = .ok answer t) :
    (∃ response u, respond reader bytes ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (reply answer).1 ∧
      StdHttpBridge.bodyData response.body = (reply answer).2.compress.toUTF8) ∧
    (caller binding (answers reader binding)).MTr .ready [.call binding, .response binding answer]
      (.answered answer) ∧
    ∃ final, serviceLts.MTr (initial (answers reader) binding old)
        [.com .client .service (.request binding : Value LogBinding AttemptLogs.Observation),
         .com .service .client (.response binding answer : Value LogBinding AttemptLogs.Observation)] final ∧
      final.store .client () = .response binding answer ∧ ∀ role, final.net role = .nil := by
  have done : submit reader bytes s = .ok (reply answer) t := (submit_iff decoded).mpr ⟨_, seen, rfl⟩
  have allowed : answers reader binding answer := ⟨s, t, seen⟩
  refine ⟨?_, .stepL ⟨.request, rfl⟩ (.stepL ⟨.response answer allowed, rfl⟩ .refl),
    service_trace allowed old⟩
  unfold respond
  erw [bindIO done]
  exact jsonDone _ _ ctx t

namespace Bindings

variable {key : Discovery.StepKey} {answer : Discovery.Result key}

/-- The decoded address selects the callback for discovery only. -/
public theorem routed (service : Hydra.Jobset.Service) (reader : Option Reader)
    {p n epoch id selection step : String}
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step])
    (decoded : stepKey? p n epoch id selection step = some key) :
    Server.Handler.onRequest (attemptGateway service reader) req = (do
      try respondBindings reader key
      catch error =>
        discard (reportFailure error).toBaseIO
        unavailable) := by
  have selected : route service req reader = respondBindings reader key := by
    delta route
    rw [target]
    dsimp only
    rw [parts, method]
    change bindingsRequest reader p n epoch id selection step = _
    rw [bindingsRequest, decoded]
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> change tryCatch (route service req _) _ = _ <;> rw [selected]

/-- A response carrying bindings comes from the mounted reader at the
requested key. The list is unchanged and valid for that step. -/
public theorem found {rows : { rows : Array LogBinding // Discovery.valid key rows }}
    (seen : Discovery.observe reader key s = .ok (.found rows) t) :
    ∃ port, reader = some port ∧ port.bindings key.val s = .ok rows.val t := by
  cases reader with
  | none => cases seen
  | some port =>
    have run : Discovery.observe (some port) key s = match port.bindings key.val s with
      | .error _ u => .ok .unavailable u
      | .ok bindings u =>
        if h : Discovery.valid key bindings then .ok (.found ⟨bindings, h⟩) u else .ok .unavailable u := by
      open Hydra.WP Std.WP in
      unfold Discovery.observe
      dsimp only
      cases call : port.bindings key.val s with
      | error e u =>
        set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
          (first
            | rename_i h _; rw [call] at h; cases h
            | rename_i h; rw [call] at h; cases h; rfl)
      | ok bindings u =>
        dsimp only
        by_cases valid : Discovery.valid key bindings <;> simp only [valid, ↓reduceDIte]
        · set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
            (first
              | rename_i h _; rw [call] at h; cases h; first | rfl | contradiction
              | rename_i h; rw [call] at h; cases h)
        · set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
            (first
              | rename_i h _; rw [call] at h; cases h; first | rfl | exact absurd ‹_› valid
              | rename_i h; rw [call] at h; cases h)
    rw [run] at seen
    cases call : port.bindings key.val s with
    | error => rw [call] at seen; cases seen
    | ok bindings u =>
      rw [call] at seen
      change (if h : Discovery.valid key bindings then .ok (.found ⟨bindings, h⟩) u
        else .ok .unavailable u : EST.Out IO.Error IO.RealWorld (Discovery.Result key)) =
          .ok (.found rows) t at seen
      by_cases valid : Discovery.valid key bindings
      · rw [dite_eq_left valid] at seen
        cases seen
        exact ⟨port, rfl, call⟩
      · rw [dite_eq_right valid] at seen
        cases seen

/-- Bind a reply, including an empty list, to one exact step on this listener. -/
public def answers (reader : Option Reader) (other : Discovery.StepKey) (a : Discovery.Result key) : Prop :=
  other = key ∧ ∃ before after, Discovery.observe reader key before = .ok a after

/-- The same typed observation determines the rendered reply and both
projected continuations. Reaching the client over HTTP is a separate step. -/
public theorem exchange (ctx : CancellationContext) (old : Value Discovery.StepKey (Discovery.Result key))
    (seen : Discovery.observe reader key s = .ok answer t) :
    (∃ response u, respondBindings reader key ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (bindingsReply answer).1 ∧
      StdHttpBridge.bodyData response.body = (bindingsReply answer).2.compress.toUTF8) ∧
    (caller key (answers reader key)).MTr .ready [.call key, .response key answer]
      (.answered answer) ∧
    ∃ final, serviceLts.MTr (initial (answers reader) key old)
        [.com .client .service (.request key : Value Discovery.StepKey (Discovery.Result key)),
         .com .service .client (.response key answer : Value Discovery.StepKey (Discovery.Result key))] final ∧
      final.store .client () = .response key answer ∧ ∀ role, final.net role = .nil := by
  have allowed : answers reader key answer := ⟨rfl, s, t, seen⟩
  refine ⟨?_, .stepL ⟨.request, rfl⟩ (.stepL ⟨.response answer allowed, rfl⟩ .refl),
    service_trace allowed old⟩
  unfold respondBindings
  erw [bindIO seen]
  cases h : bindingsReply answer with
  | mk status payload => simp only; exact jsonDone _ _ ctx t

end Bindings

end Hydra.Web.Http.Attempt
