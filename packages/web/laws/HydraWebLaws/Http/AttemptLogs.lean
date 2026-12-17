import HydraJobsetApi.AttemptLogs
import HydraSessions.AuthorityCall
import HydraWebLaws.Http.Historical
import HydraWebLocal.Http
import Batteries.Tactic.OpenPrivate

/-! One explicitly addressed jobset log at the HTTP callback. -/

namespace Hydra.Web.Http.Attempt

open Lean Std Async Std.Http Hydra.Jobset Hydra.Jobset.AttemptLogs
open private Gateway Gateway.mk Gateway.withAttempts instHandlerGateway in withServer
open private route unavailable in instHandlerGateway
open private hasJsonBody in request
open private jsonResponse in route
open private bindIO jsonDone catchOk from HydraWebLaws.Http.Historical
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {reader : Option Reader} {req : Request Body.Stream}
  {path : URI.Path} {query : Option URI.Query} {s t : Token} {bytes : ByteArray}
  {binding : LogBinding} {answer : AttemptLogs.Observation}

/-- Discovery reports whether this mount has a reader. It does not inspect
the latest invocation or promise that any individual stream exists. -/
theorem capability (service : Hydra.Jobset.Service) (reader : Option Reader)
    (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", "attempt-logs"]) :
    ∃ response t, Server.Handler.onRequest
      (reader.elim (Gateway.mk service) (Gateway.withAttempts service)) req ctx s =
        ⟨.pure (.ok response), t⟩ ∧ response.line.status = .ok ∧
      Std.Http.Body.Full.data response.body =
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
  cases reader <;> change (tryCatch (route service req _) _) ctx s = _ <;>
    rw [selected] <;> exact catchOk rendered _

/-- Both the default and opt-in listeners select the same typed operation.
The stream read remains in the server's asynchronous context. -/
theorem routed (service : Hydra.Jobset.Service) (reader : Option Reader)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", "attempt-logs"])
    (media : hasJsonBody req = true) :
    Server.Handler.onRequest (reader.elim (Gateway.mk service) (Gateway.withAttempts service)) req = (do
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
  cases reader <;> change tryCatch (route service req _) _ = _ <;>
    rw [selected] <;> unfold request <;> rw [media] <;> rfl

/-- Every result of this completed body comes from the reader mounted here
at the state where the body was resumed. -/
theorem submit_iff {rendered : Std.Http.Status × Json} (decoded : decode bytes = some binding) :
    submit reader bytes s = .ok rendered t ↔
      ∃ a, observe reader binding s = .ok a t ∧ rendered = reply a := by
  simp only [submit, decoded]
  erw [Hydra.EST.bind_ok]
  constructor
  · rintro ⟨a, u, call, done⟩
    cases done
    exact ⟨a, call, rfl⟩
  · rintro ⟨a, call, rfl⟩
    exact ⟨a, t, call, rfl⟩

/-- A 200 response requires the exact retained pair from this reader call.
A missing or inconsistent pair cannot select any other stream. -/
theorem success {body : Json} (decoded : decode bytes = some binding)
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
      simp only [observe]
      erw [Hydra.EST.bind_apply]
      have h : (liftM (port.lookup binding).toBaseIO : IO _) s =
          .ok ((port.lookup binding).toBaseIO s).val ((port.lookup binding).toBaseIO s).state := rfl
      erw [h]
      cases call : port.lookup binding s <;> simp only [EIO.toBaseIO, call] <;> rfl
    rw [run] at observed
    cases call : port.lookup binding s with
    | error => rw [call] at observed; cases observed
    | ok row u =>
      rw [call] at observed
      rcases row with _ | ⟨retained, candidate⟩
      · cases observed
      simp only [classify] at observed
      split at observed
      · cases observed
      · rename_i checked
        cases observed
        obtain ⟨rfl, rfl, scope, key, path⟩ := checked_exact checked
        exact ⟨port, _, rfl, call, rfl, scope, key, path⟩

/-- The checked read returns the provider's own assessment and exit code
under the exact requested binding, even if the log has been pruned. -/
theorem result_exact {lookup : LogBinding → IO (Option CommandResult)} {result : CommandResult}
    (ok : readResult lookup binding s = .ok (some result) t) :
    validBinding binding = true ∧ lookup binding s = .ok (some result) t ∧
      result.binding = binding ∧ result.status ≠ .pending ∧ result.status ≠ .running := by
  unfold readResult at ok
  cases valid : validBinding binding <;> simp only [valid, Bool.false_eq_true, ↓reduceIte] at ok
  · cases ok
  obtain ⟨row, u, found, done⟩ := Hydra.EST.bind_ok.mp ok
  cases row with
  | none => cases done
  | some value =>
    dsimp only at done
    cases accepted : value.matches binding <;>
      simp only [accepted, Bool.false_eq_true, ↓reduceIte] at done <;> cases done
    exact ⟨rfl, found, CommandResult.matches_iff.mp accepted⟩

open Hydra.Protocol.AuthorityCall

/-- A permitted response is an outcome of this particular observation port. -/
def answers (reader : Option Reader) (binding : LogBinding) (a : AttemptLogs.Observation) : Prop :=
  ∃ before after, observe reader binding before = .ok a after

/-- The gateway prepares the exact bytes. The same observation permits a
correlated exchange in the projected protocol and the caller's local session.
Socket delivery remains a separate obligation. -/
theorem exchange (ctx : CancellationContext) (old : Value LogBinding AttemptLogs.Observation)
    (decoded : decode bytes = some binding) (seen : observe reader binding s = .ok answer t) :
    (∃ response u, respond reader bytes ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (reply answer).1 ∧
      Std.Http.Body.Full.data response.body = (reply answer).2.compress.toUTF8) ∧
    (caller binding (answers reader binding)).MTr .ready [.call binding, .response binding answer]
      (.answered answer) ∧
    ∃ final, (serviceLts (answers reader)).MTr (initial binding old)
        [.com .client .service (.request binding), .com .service .client (.response binding answer)] final ∧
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
theorem routed (service : Hydra.Jobset.Service) (reader : Option Reader)
    {p n epoch id selection step : String}
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode =
      some #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step])
    (decoded : stepKey? p n epoch id selection step = some key) :
    Server.Handler.onRequest (reader.elim (Gateway.mk service) (Gateway.withAttempts service)) req = (do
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
  cases reader <;> change tryCatch (route service req _) _ = _ <;> rw [selected]

/-- A response carrying bindings comes from the mounted reader at the
requested key. The list is unchanged and valid for that step. -/
theorem found {rows : { rows : Array LogBinding // Discovery.valid key rows }}
    (seen : Discovery.observe reader key s = .ok (.found rows) t) :
    ∃ port, reader = some port ∧ port.bindings key.val s = .ok rows.val t := by
  cases reader with
  | none => cases seen
  | some port =>
    have run : Discovery.observe (some port) key s = match port.bindings key.val s with
      | .error _ u => .ok .unavailable u
      | .ok bindings u =>
        if h : Discovery.valid key bindings then .ok (.found ⟨bindings, h⟩) u else .ok .unavailable u := by
      simp only [Discovery.observe]
      erw [Hydra.EST.bind_apply]
      have h : (liftM (port.bindings key.val).toBaseIO : IO _) s =
          .ok ((port.bindings key.val).toBaseIO s).val ((port.bindings key.val).toBaseIO s).state := rfl
      erw [h]
      cases call : port.bindings key.val s with
      | error => simp only [EIO.toBaseIO, call]; rfl
      | ok bindings u =>
        simp only [EIO.toBaseIO, call]
        by_cases valid : Discovery.valid key bindings
        · rw [dite_eq_left valid, dite_eq_left valid]; rfl
        · rw [dite_eq_right valid, dite_eq_right valid]; rfl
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
def answers (reader : Option Reader) (other : Discovery.StepKey) (a : Discovery.Result key) : Prop :=
  other = key ∧ ∃ before after, Discovery.observe reader key before = .ok a after

/-- The same typed observation determines the rendered reply and both
projected continuations. Reaching the client over HTTP is a separate step. -/
theorem exchange (ctx : CancellationContext) (old : Value Discovery.StepKey (Discovery.Result key))
    (seen : Discovery.observe reader key s = .ok answer t) :
    (∃ response u, respondBindings reader key ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (bindingsReply answer).1 ∧
      Std.Http.Body.Full.data response.body = (bindingsReply answer).2.compress.toUTF8) ∧
    (caller key (answers reader key)).MTr .ready [.call key, .response key answer]
      (.answered answer) ∧
    ∃ final, (serviceLts (answers reader)).MTr (initial key old)
        [.com .client .service (.request key), .com .service .client (.response key answer)] final ∧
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
