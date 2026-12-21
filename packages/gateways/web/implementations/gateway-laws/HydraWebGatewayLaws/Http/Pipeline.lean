module

public import HydraSessions.AuthorityCall
public import HydraJobsetLaws.Protocol.JobsetGateway.Handler
public import HydraWebGatewayLaws.Http.Historical
import HydraWebGatewayLaws.Http.AsyncBridge
import all HydraJobsetApi.AttemptLogs
import all HydraSessions.AuthorityCall
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Std.Http.Data.Body.Full
import all Std.Http.Protocol.H1
import all Std.Http.Server.Connection

/-! Attempt-log HTTP handlers, serial HTTP/1 connection capture/response
verification, and pipeline loop/buffering laws. -/

namespace Hydra.Web.Http.Attempt

open Lean Std Async Std.Http Hydra.Jobset Hydra.Jobset.AttemptLogs
open Hydra.Web.Http.AsyncBridge Hydra.Protocol.AuthorityCall

local notation "Token" => ST.Internal.Void IO.RealWorld

public noncomputable def AttemptGateway : Type := Hydra.Web.Http.Gateway
public noncomputable def attemptGateway (service : Hydra.Jobset.Service) (reader : Option Reader) : AttemptGateway :=
  reader.elim (Gateway.mk service) (Gateway.withAttempts service)
public noncomputable def attemptOnRequest (gateway : AttemptGateway) (req : Request Body.Stream) :
    ContextAsync (Response Body.Full) :=
  Server.Handler.onRequest (σ := Hydra.Web.Http.Gateway) gateway req

public noncomputable instance : Server.Handler AttemptGateway where
  ResponseBody := Body.Full
  responseBodyInstance := inferInstance
  onRequest := attemptOnRequest

variable {reader : Option Reader} {req : Request Body.Stream}
  {path : URI.Path} {query : Option URI.Query} {s t : Token} {bytes : ByteArray}
  {binding : LogBinding} {answer : AttemptLogs.Observation}

/-- Discovery reports whether this mount has a reader. It does not inspect
the latest invocation or promise that any individual stream exists. -/
public theorem capability (service : Hydra.Jobset.Service) (reader : Option Reader)
    (ctx : CancellationContext) (s : Token)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .get)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v2", "jobsets", "attempt-logs"]) :
    ∃ response t, Server.Handler.onRequest (attemptGateway service reader) req ctx s =
        ⟨.pure (.ok response), t⟩ ∧ response.line.status = .ok ∧
      StdHttpBridge.bodyData response.body = (Json.mkObj [("enabled", toJson reader.isSome)]).compress.toUTF8 := by
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> exact Observation.handle_route_json (by delta route; rw [target]; dsimp only; rw [parts, method]; rfl)

/-- Both the default and opt-in listeners select the same typed operation.
The stream read remains in the server's asynchronous context. -/
public theorem routed (service : Hydra.Jobset.Service) (reader : Option Reader)
    (target : req.line.uri = .originForm path query) (method : req.line.method = .post)
    (parts : path.segments.mapM URI.EncodedSegment.decode = some #["api", "v2", "jobsets", "attempt-logs"])
    (media : hasJsonBody req = true) :
    Server.Handler.onRequest (attemptGateway service reader) req = (do
      try let body ← req.body.readAll (α := ByteArray); respond reader body
      catch error => discard (reportFailure error).toBaseIO; unavailable) := by
  have selected : route service req reader = request reader req := by
    delta route; rw [target]; dsimp only; rw [parts, method]; rfl
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> change tryCatch (route service req _) _ = _ <;> rw [selected] <;> unfold request <;> rw [media] <;> rfl

/-- Every result of this completed body comes from the reader mounted here
at the state where the body was resumed. -/
public theorem submit_iff {rendered : Std.Http.Status × Json} (decoded : decode bytes = some binding) :
    submit reader bytes s = .ok rendered t ↔
      ∃ a, observe reader binding s = .ok a t ∧ rendered = reply a := by
  simp only [submit, decoded]; erw [Hydra.WP.EIO.bind_ok_iff]
  exact ⟨by rintro ⟨a, _, call, done⟩; obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok done; exact ⟨a, call, rfl⟩,
    fun ⟨a, call, eq⟩ => ⟨a, t, call, eq ▸ Hydra.WP.EIO.pure_eq _ _⟩⟩

/-- A 200 response requires the exact retained pair from this reader call.
A missing or inconsistent pair cannot select any other stream. -/
public theorem success {body : Json} (decoded : decode bytes = some binding)
    (sent : submit reader bytes s = .ok (.ok, body) t) :
    ∃ port log, reader = some port ∧ port.lookup binding s = .ok (some (binding, log)) t ∧
      body = toJson log ∧ log.logScope = .attempt binding.identity ∧
      log.log.key = binding.key ∧ log.log.derivationPath = binding.derivationPath := by
  obtain ⟨a, observed, response⟩ := (submit_iff decoded).mp sent
  cases a <;> cases response
  cases reader with
  | none => cases (Hydra.WP.EIO.pure_ok observed).1
  | some port =>
    open Hydra.WP Std.WP in
    apply Triple.of_ok observed; unfold observe classify
    set_option experimental.vcgen true in vcgen <;> subst_vars
    all_goals try cases ‹_ = AttemptLogs.Observation.found _›
    rename_i row _ hlook hmatch
    rcases row with _ | ⟨retained, candidate⟩; · cases hmatch
    cases hchk : checked binding retained candidate <;> simp only [hchk] at hmatch <;> cases hmatch
    obtain ⟨hret, hcand, scope, key, path⟩ := checked_exact hchk
    rw [← hret, ← hcand] at hlook; exact ⟨port, _, rfl, hlook, rfl, scope, key, path⟩

/-- The checked read returns the provider's own assessment and exit code
under the exact requested binding, even if the log has been pruned. -/
public theorem result_exact {lookup : LogBinding → IO (Option CommandResult)} {result : CommandResult}
    (ok : readResult lookup binding s = .ok (some result) t) :
    validBinding binding = true ∧ lookup binding s = .ok (some result) t ∧
      result.binding = binding ∧ result.status ≠ .pending ∧ result.status ≠ .running := by
  open Hydra.WP Std.WP in
  apply Triple.of_ok ok; unfold readResult
  set_option experimental.vcgen true in vcgen <;> subst_vars <;> simp_all [CommandResult.matches_iff]

/-- A permitted response is an outcome of this particular observation port. -/
public def answers (reader : Option Reader) (binding : LogBinding) (a : AttemptLogs.Observation) : Prop :=
  ∃ before after, observe reader binding before = .ok a after

private theorem exchange_of {Req : Type} {Rep : Type} {req : Req} {rep : Rep}
    {allowed : Req → Rep → Prop} (ctx : CancellationContext) (old : Value Req Rep)
    {action : IO (Std.Http.Status × Json)} {out : Std.Http.Status × Json} (done : action s = .ok out t)
    (perm : allowed req rep) :
    (∃ response u, (liftM (EAsync.lift action) >>= fun (st, pl) => jsonResponse st pl : ContextAsync (Response Body.Full)) ctx s =
        ⟨.pure (.ok response), u⟩ ∧ response.line.status = out.1 ∧ StdHttpBridge.bodyData response.body = out.2.compress.toUTF8) ∧
    (caller req (allowed req)).MTr .ready [.call req, .response req rep] (.answered rep) ∧
    ∃ final, serviceLts.MTr (initial allowed req old)
        [.com .client .service (.request req : Value Req Rep), .com .service .client (.response req rep : Value Req Rep)] final ∧
      final.store .client () = .response req rep ∧ ∀ role, final.net role = .nil := by
  refine ⟨?_, .stepL ⟨.request, rfl⟩ (.stepL ⟨.response rep perm, rfl⟩ .refl), service_trace perm old⟩
  erw [bindIO done]; exact Observation.jsonDone _ _ ctx t

/-- The gateway prepares the exact bytes. The same observation permits a
correlated exchange in the projected protocol and the caller's local session.
Socket delivery remains a separate obligation. -/
public theorem exchange (ctx : CancellationContext) (old : Value LogBinding AttemptLogs.Observation)
    (decoded : decode bytes = some binding) (seen : observe reader binding s = .ok answer t) :
    (∃ response u, respond reader bytes ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (reply answer).1 ∧ StdHttpBridge.bodyData response.body = (reply answer).2.compress.toUTF8) ∧
    (caller binding (answers reader binding)).MTr .ready [.call binding, .response binding answer] (.answered answer) ∧
    ∃ final, serviceLts.MTr (initial (answers reader) binding old)
        [.com .client .service (.request binding : Value LogBinding AttemptLogs.Observation),
         .com .service .client (.response binding answer : Value LogBinding AttemptLogs.Observation)] final ∧
      final.store .client () = .response binding answer ∧ ∀ role, final.net role = .nil := by
  have done : submit reader bytes s = .ok (reply answer) t := (submit_iff decoded).mpr ⟨_, seen, rfl⟩
  unfold respond; exact exchange_of ctx old done ⟨s, t, seen⟩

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
      catch error => discard (reportFailure error).toBaseIO; unavailable) := by
  have selected : route service req reader = respondBindings reader key := by
    delta route; rw [target]; dsimp only; rw [parts, method]
    change bindingsRequest reader p n epoch id selection step = _; rw [bindingsRequest, decoded]
  unfold Server.Handler.onRequest instHandlerAttemptGateway attemptOnRequest attemptGateway
  cases reader <;> change tryCatch (route service req _) _ = _ <;> rw [selected]

/-- A response carrying bindings comes from the mounted reader at the
requested key. The list is unchanged and valid for that step. -/
public theorem found {rows : { rows : Array LogBinding // Discovery.valid key rows }}
    (seen : Discovery.observe reader key s = .ok (.found rows) t) :
    ∃ port, reader = some port ∧ port.bindings key.val s = .ok rows.val t := by
  cases reader with
  | none => cases (Hydra.WP.EIO.pure_ok seen).1
  | some port =>
    open Hydra.WP Std.WP in
    apply Triple.of_ok seen; unfold Discovery.observe
    set_option experimental.vcgen true in vcgen <;> subst_vars
    all_goals cases ‹_ = Discovery.Result.found rows›
    exact ⟨port, rfl, ‹port.bindings _ _ = _›⟩

/-- Bind a reply, including an empty list, to one exact step on this listener. -/
public def answers (reader : Option Reader) (other : Discovery.StepKey) (a : Discovery.Result key) : Prop :=
  other = key ∧ ∃ before after, Discovery.observe reader key before = .ok a after

/-- The same typed observation determines the rendered reply and both
projected continuations. Reaching the client over HTTP is a separate step. -/
public theorem exchange (ctx : CancellationContext) (old : Value Discovery.StepKey (Discovery.Result key))
    (seen : Discovery.observe reader key s = .ok answer t) :
    (∃ response u, respondBindings reader key ctx s = ⟨.pure (.ok response), u⟩ ∧
      response.line.status = (bindingsReply answer).1 ∧ StdHttpBridge.bodyData response.body = (bindingsReply answer).2.compress.toUTF8) ∧
    (caller key (answers reader key)).MTr .ready [.call key, .response key answer] (.answered answer) ∧
    ∃ final, serviceLts.MTr (initial (answers reader) key old)
        [.com .client .service (.request key : Value Discovery.StepKey (Discovery.Result key)),
         .com .service .client (.response key answer : Value Discovery.StepKey (Discovery.Result key))] final ∧
      final.store .client () = .response key answer ∧ ∀ role, final.net role = .nil := by
  have allowed : answers reader key answer := ⟨rfl, s, t, seen⟩
  refine ⟨?_, .stepL ⟨.request, rfl⟩ (.stepL ⟨.response answer allowed, rfl⟩ .refl),
    service_trace allowed old⟩
  unfold respondBindings; erw [bindIO seen]; exact Observation.jsonDone _ _ ctx t

end Bindings

end Hydra.Web.Http.Attempt

namespace Hydra.Web.Http.Observation.Serial

open Lean Std Async Std.Http Std.Http.Protocol Std.Http.Server
open Hydra.Protocol.JobsetGateway Hydra.Web.Http.AsyncBridge

section Connection

local notation "Token" => ST.Internal.Void IO.RealWorld

public abbrev Machine := H1.Machine .receiving
public def start : Machine := { config := Config.toH1Config { maxBodySize := maxRequestBytes } }

/-- Retain the machine just before the step that emits the request head.
Do not admit pipeline tails or expect/continue exchanges. -/
public def receive (m : Machine) : List ByteArray → Option (Machine × Request.Head)
  | [] => match m.step.2.events.toList with
    | [.endHeaders head, .needAnswer] => if m.step.1.reader.input.remainingBytes = 0 then some (m, head) else none
    | _ => none
  | bytes :: rest => match m.step.2.events.toList with
    | [.needMoreData _] => receive (m.step.1.feed bytes) rest
    | _ => none

variable {m before next : Machine} {chunks : List ByteArray} {head : Request.Head}

public theorem received (got : receive m chunks = some (before, head)) :
    Ingress.Reads m chunks head ∧ before.step.2.events = #[.endHeaders head, .needAnswer] := by
  induction chunks generalizing m with
  | nil =>
    rw [receive] at got; split at got; swap; · contradiction
    rename_i events; split at got
    · cases got; exact ⟨.ready events (by assumption), Array.toList_inj.mp events⟩
    · contradiction
  | cons _ _ ih =>
    rw [receive] at got; split at got
    · obtain ⟨read, events⟩ := ih got; exact ⟨.more (by assumption) read, events⟩
    · contradiction

/-- Phases two and three of the pinned loop at the final receiving step.
The post-step state supplies the stream and the response channel. -/
public theorem schedule (got : receive m chunks = some (before, head))
    (service : Jobset.Service) (config : Std.Http.Config) (extensions : Extensions)
    (ctx : CancellationContext) (state : StdHttpBridge.ConnState Body.Full)
    (advanced : StdHttpBridge.ConnState.machine state = before.step.1) (s : Token)
    (attempts : Option Jobset.AttemptLogs.Reader := none) :
    let gateway := Attempt.attemptGateway service attempts
    ∃ pending t, StdHttpBridge.processH1Events gateway config ctx
        before.step.2.events state s = ⟨.pure (.ok pending), t⟩ ∧
      StdHttpBridge.ConnState.machine pending = before.step.1 ∧
      StdHttpBridge.dispatchPendingRequest gateway extensions ctx pending = (do
        let task ← (Server.Handler.onRequest gateway
          { line := head, body := StdHttpBridge.ConnState.requestStream state, extensions } ctx).asTask
        BaseIO.chainTask task (discard ∘ (StdHttpBridge.ConnState.response state).send)
        return StdHttpBridge.ConnState.mk
          (StdHttpBridge.ConnState.machine pending) (StdHttpBridge.ConnState.requestStream state)
          (StdHttpBridge.ConnState.timer pending) (StdHttpBridge.ConnState.response state)
          (StdHttpBridge.ConnState.respStream pending) (StdHttpBridge.ConnState.inputWanted pending)
          (StdHttpBridge.ConnHandlerState.running task) none (StdHttpBridge.ConnState.dateSecond pending)
          (StdHttpBridge.ConnState.requestEnded pending)) := by
  dsimp only; rw [(received got).2]
  obtain ⟨pending, t, done, found, stream, channel⟩ :=
    Ingress.pending_event (Attempt.attemptGateway service attempts) config ctx state head s
  refine ⟨pending, t, done,
    (Ingress.pending_event_machine (Attempt.attemptGateway service attempts) config ctx state head done).trans advanced, ?_⟩
  rw [Ingress.dispatch_pending (Attempt.attemptGateway service attempts) extensions ctx pending head found, stream, channel]

/-- One nonempty full JSON body, with the date at head generation supplied
by the connection. The response must still have been fresh at the drain. -/
public def emit (machine : Machine) (response : Response Body.Full) (date : Option Header.Value) :
    Option (ByteArray × Machine) := do
  let data := StdHttpBridge.bodyData response.body
  guard (!data.isEmpty)
  let sent := (machine.setKnownSize (.fixed data.size)).send response.line
  guard (!sent.writer.omitBody)
  let (drain, first) := ({ sent with date } : Machine).sendData #[Chunk.ofByteArray data] |>.step
  let [.closeBody] := first.events.toList | none
  let (next, last) := drain.userClosedBody.step
  let [.next] := last.events.toList | none
  return (first.output.toByteArray ++ last.output.toByteArray, next)

/-- The callback position is recorded at entry. Outbox batches are recorded
only after sendAll returns. Caller reads can have different boundaries. -/
public structure Capture where
  /-- Zero-based callback entry number on this connection. -/
  position : Nat
  /-- Socket reads preceding this request head, in receive order. -/
  reads : List ByteArray
  /-- Request head passed to the installed callback. -/
  line : Request.Head
  /-- Full callback result, with its original bytes retained after draining. -/
  prepared : Response Body.Full
  /-- HTTP date supplied to the writer at head emission. -/
  date : Option Header.Value
  /-- Bytes in completed transport writes, in submission order. -/
  written : List ByteArray
  /-- Bytes received by the waiting caller for this request. -/
  observed : List ByteArray

public def join (chunks : List ByteArray) : ByteArray := chunks.foldl (· ++ ·) .empty

/-- Check the absolute GET path at both the replay and the callback.
Restrict the correspondence to query-free requests. -/
public def target (line : Request.Head) (parts : Array String) : Bool :=
  match line.uri with
  | .originForm path none =>
    decide (line.method = .get ∧ path.absolute = true ∧ path.segments.mapM URI.EncodedSegment.decode = some parts)
  | _ => false

public def check (m : Machine) (index : Nat) (parts : Array String) (c : Capture) : Option Machine := do
  guard (c.position == index)
  let (before, head) ← receive m c.reads
  guard (target head parts && target c.line parts)
  let (frame, next) ← emit before.step.1 c.prepared c.date
  guard (join c.written == frame && join c.observed == frame)
  return next

public theorem checked {index : Nat} {parts : Array String} {c : Capture}
    (ok : check m index parts c = some next) :
    c.position = index ∧ ∃ before head,
      receive m c.reads = some (before, head) ∧ target head parts ∧ target c.line parts ∧
      emit before.step.1 c.prepared c.date = some (join c.observed, next) ∧
      join c.written = join c.observed := by
  simp [check, Option.bind_eq_some_iff] at ok; simpa only [and_assoc] using ok

private theorem capture_route {m index parts c next} {req : Request Body.Stream}
    (ok : check m index parts c = some next) (line : req.line = c.line) :
    c.position = index ∧ join c.written = join c.observed ∧
    ∃ path, req.line.uri = .originForm path none ∧ req.line.method = .get ∧
      path.segments.mapM URI.EncodedSegment.decode = some parts := by
  obtain ⟨pos, _, _, _, _, routed, _, wire⟩ := checked ok; rw [← line] at routed
  unfold target at routed; split at routed
  · obtain ⟨method, _, decoded⟩ := of_decide_eq_true routed; exact ⟨pos, wire, _, by assumption, method, decoded⟩
  · contradiction

variable {service : Jobset.Service} {ctx : CancellationContext} {s u : Token}
    {req : Request Body.Stream} {c : Capture} {index : Nat} {p n epoch segment : String}

/-- The replayed detail request and the callback select the same command.
The invocation is identified by callback entry, even for repeated absence.
Receipt of the complete emitted bytes is checked independently of the
application exchange. No general task progress is required. -/
public theorem detail (ok : check m index #["api", "v1", "jobsets", p, n] c = some next)
    (line : req.line = c.line) (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩) (old : Value) :
    ∃ answer t,
      dispatch service (.read p n) s = .ok answer t ∧
      c.prepared.line.status = (detailReply answer).1 ∧
      StdHttpBridge.bodyData c.prepared.body = (detailReply answer).2.compress.toUTF8 ∧
      let arrival : Occurrence.Answer (fun _ : Nat => .read p n) := ⟨c.position, answer⟩
      Occurrence.project index arrival = [.request, .response answer] ∧
      Occurrence.project index arrival ∈ callerTraces (dispatched service s) (.read p n) ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial (.read p n) old)
        [.com .caller .gateway (Value.command (.read p n)), .com .gateway .caller (Value.result (.read p n) answer)] final ∧
        final.store .caller () = .result (.read p n) answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨same, _, _, uri, method, parts⟩ := capture_route ok line
  obtain ⟨answer, t, _, _, called, returned, status, body, _⟩ := routed_detail service ctx s uri method parts old
  cases done.symm.trans returned
  let arrival : Occurrence.Answer (fun _ : Nat => .read p n) := ⟨c.position, answer⟩
  have seen := (Occurrence.project_iff index arrival answer).mpr (by rw [← same])
  have trace := Occurrence.session (fun _ => dispatched service s) arrival ⟨t, called⟩ index old
  exact ⟨answer, t, called, status, body, seen, trace.1, trace.2 _ seen⟩

/-- A noncanonical decimal run number never invokes the jobset service.
The input token is unchanged by the lookup. JSON preparation allocates
its own response after that point. -/
public theorem invalidRun (ok : check m index #["api", "v1", "jobsets", p, n, "runs", epoch, segment] c = some next)
    (line : req.line = c.line) (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    {id : Nat} (parsed : segment.toNat? = some id) (invalid : toString id ≠ segment) :
    ∃ payload, Historical.read service p n epoch segment s = .ok (.badRequest, payload) s ∧
      c.prepared.line.status = .badRequest ∧ StdHttpBridge.bodyData c.prepared.body = payload.compress.toUTF8 := by
  obtain ⟨_, _, _, uri, method, parts⟩ := capture_route ok line
  obtain ⟨_, _, _, _, _, read, returned, code, body⟩ := routed_history service ctx s uri method parts
  cases done.symm.trans returned
  have rejected : ∃ payload, Historical.read service p n epoch segment s =
      .ok (.badRequest, payload) s := by
    change id.repr ≠ segment at invalid; simp [Historical.read, parsed, invalid]
    exact ⟨_, Hydra.WP.EIO.pure_eq _ s⟩
  obtain ⟨reason, rejected⟩ := rejected
  cases rejected.symm.trans read; exact ⟨_, rejected, code, body⟩

section AttemptBindings

open Hydra.Jobset.AttemptLogs Hydra.Protocol.AuthorityCall

private theorem discoveryReturns (reader : Option Reader) (key : Discovery.StepKey) (s : Token) :
    ∃ answer t, Discovery.observe reader key s = .ok answer t := by
  cases reader with
  | none => exact ⟨.unsupported, s, Hydra.WP.EIO.pure_eq _ _⟩
  | some port =>
    unfold Discovery.observe; dsimp only
    cases call : port.bindings key.val s with
    | error err t =>
      exact ⟨.unavailable, t, by
        rw [Hydra.WP.EIO.bind_of_ok _ ((Hydra.WP.EIO.lift_BaseIO_eq _ s).trans (by rw [Hydra.WP.EIO.toBaseIO_eq_error.mpr call]))]
        exact Hydra.WP.EIO.pure_eq _ _⟩
    | ok rows t =>
      by_cases checked : Discovery.valid key rows
      · refine ⟨.found ⟨rows, checked⟩, t, ?_⟩
        rw [Hydra.WP.EIO.bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ s |>.trans
          (by rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr call]))]
        simp only [checked, ↓reduceDIte, Hydra.WP.EIO.pure_eq]
      · refine ⟨.unavailable, t, ?_⟩
        rw [Hydra.WP.EIO.bind_of_ok _ (Hydra.WP.EIO.lift_BaseIO_eq _ s |>.trans
          (by rw [Hydra.WP.EIO.toBaseIO_eq_ok.mpr call]))]
        simp only [checked, Bool.false_eq_true, ↓reduceDIte, Hydra.WP.EIO.pure_eq]

/-- Replay and the mounted callback agree on the observation at the exact
step. The position is recorded and the callback's evaluation is a premise. -/
public theorem attemptBindings {reader : Option Reader} {id selection step : String}
    {key : Discovery.StepKey}
    (ok : check m index #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step] c = some next)
    (line : req.line = c.line) (decoded : Attempt.stepKey? p n epoch id selection step = some key)
    (done : Server.Handler.onRequest (Attempt.attemptGateway service reader) req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    (old : Value Discovery.StepKey (Discovery.Result key)) :
    c.position = index ∧ ∃ answer t,
      Discovery.observe reader key s = .ok answer t ∧
      c.prepared.line.status = (Attempt.bindingsReply answer).1 ∧
      StdHttpBridge.bodyData c.prepared.body = (Attempt.bindingsReply answer).2.compress.toUTF8 ∧
      join c.written = join c.observed ∧
      (c.prepared.line.status = .ok → ∃ rows port, reader = some port ∧ answer = .found rows ∧
        port.bindings key.val s = .ok rows.val t) ∧
      (caller key (Attempt.Bindings.answers reader key)).MTr .ready [.call key, .response key answer] (.answered answer) ∧
      ∃ final, (serviceLts (Request := Discovery.StepKey) (Reply := Discovery.Result key)).MTr
        (Hydra.Protocol.AuthorityCall.initial (Attempt.Bindings.answers reader) key old)
        [.com .client .service (.request key : Value Discovery.StepKey (Discovery.Result key)),
         .com .service .client (.response key answer : Value Discovery.StepKey (Discovery.Result key))] final ∧
        final.store .client () = .response key answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨position, wire, _, uri, method, parts⟩ := capture_route ok line
  rw [Attempt.Bindings.routed service reader uri method parts decoded] at done
  obtain ⟨answer, t, seen⟩ := discoveryReturns reader key s
  obtain ⟨⟨_, _, returned, code, body⟩, localTrace, globalTrace⟩ := Attempt.Bindings.exchange ctx old seen
  cases done.symm.trans (catchOk returned _)
  refine ⟨position, answer, t, seen, code, body, wire, ?_, localTrace, globalTrace⟩
  intro successful; rcases answer with _ | _ | rows <;> rw [code] at successful <;> cases successful
  obtain ⟨port, mounted, read⟩ := Attempt.Bindings.found seen; exact ⟨rows, port, mounted, rfl, read⟩

end AttemptBindings

end Connection

section Response

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "State" => StdHttpBridge.ConnState Body.Full

variable {s t u v : World} {r : Response Body.Full} {m : Machine}

private def sent (m : Machine) (r : Response Body.Full) : Machine :=
  (m.setKnownSize (.fixed (Std.Http.Body.Full.data r.body).size)).send r.line

private theorem headApplied
    (size : Body.getKnownSize r.body s = ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), t⟩)
    (body : (sent m r).writer.omitBody = false) :
    Connection.applyResponse m r s = ⟨.pure (.ok (sent m r, some r.body)), t⟩ := by
  unfold Connection.applyResponse; rw [bindEAsync size]; simp only [sent] at body
  simp only [body, Bool.false_eq_true, ↓reduceIte]; exact easync_pure_eq _ t

private theorem drained
    (chunk : Body.tryRecv r.body s = ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), t⟩) :
    Connection.tryDrainBody m r.body s =
      ⟨.pure (.ok (m.sendData #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body)), t⟩ := by
  unfold Connection.tryDrainBody; rw [bindEAsync chunk]; exact easync_pure_eq _ t

variable {σ : Type} [Handler σ] {handler : σ} {config : Std.Http.Config} {st dated : State}

local notation "machineOf" => StdHttpBridge.ConnState.machine

/-- While a bodyless request awaits its task, polling retains the response
channel without reading another request. Cancellation remains possible. -/
public theorem waiting {α : Type} [Transport α] (socket : α) (ctx : CancellationContext)
    (wanted : Option (Option Nat)) (limit : Nat) {task : Task (Except IO.Error (Response Body.Full))}
    (running : StdHttpBridge.ConnState.handler st = StdHttpBridge.ConnHandlerState.running task)
    (bodyless : (machineOf st).canPullBody = false) (empty : StdHttpBridge.ConnState.respStream st = none)
    (unsent : (machineOf st).writer.sentMessage = false) :
    StdHttpBridge.buildPollSources socket ctx st wanted limit s =
      ⟨.pure (.ok (StdHttpBridge.ConnPollSources.mk none none wanted.join
        (some (StdHttpBridge.ConnState.response st)) none none ctx)), s⟩ := by
  unfold StdHttpBridge.ConnState at st
  unfold StdHttpBridge.ConnState.handler StdHttpBridge.ConnHandlerState.running at running
  unfold StdHttpBridge.ConnState.machine at bodyless unsent; unfold StdHttpBridge.ConnState.respStream at empty
  unfold StdHttpBridge.buildPollSources Connection.buildPollSources
  rw [ite_eq_right (by simp [bodyless]), bindEAsync (a := false) (t := s) (easync_pure_eq false s)]
  simp only [bodyless, running, empty, unsent, Connection.HandlerState.isRunning,
    Bool.false_eq_true, ↓reduceIte, and_false, false_and, or_false, Option.isSome_none, Bool.not_true]
  rw [bindEAsync (a := false) (t := s) (easync_pure_eq false s), bindEAsync (a := none) (t := s) (easync_pure_eq none s)]
  exact easync_pure_eq _ s

/-- Polling those sources races only cancellation and the response
channel. The winner and successful delivery are separate premises. -/
public theorem responsePoll {α : Type} [Transport α] (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (wanted : Option Nat)
    (channel : Std.Channel (Except IO.Error (Response Body.Full))) :
    StdHttpBridge.pollNextEvent config handler
      (StdHttpBridge.ConnPollSources.mk (α := α) none none wanted (some channel) none none ctx) =
      (do
        try
          Selectable.one #[
            .case ctx.doneSelector (fun _ => do
              match ← ctx.getCancellationReason with
              | some .deadline => pure StdHttpBridge.ConnRecv.timeout
              | _ => pure StdHttpBridge.ConnRecv.shutdown),
            .case channel.recvSelector (fun r => pure (StdHttpBridge.ConnRecv.response r))]
        catch e => StdHttpBridge.reportFailure handler e; pure StdHttpBridge.ConnRecv.close) := by
  unfold StdHttpBridge.pollNextEvent Connection.pollNextEvent; rfl

private noncomputable def withConnState (st : State) (machine := machineOf st)
    (respStream := StdHttpBridge.ConnState.respStream st) (handler := StdHttpBridge.ConnState.handler st) : State :=
  StdHttpBridge.ConnState.mk machine (StdHttpBridge.ConnState.requestStream st)
    (StdHttpBridge.ConnState.timer st) (StdHttpBridge.ConnState.response st) respStream
    (StdHttpBridge.ConnState.inputWanted st) handler (StdHttpBridge.ConnState.pendingHead st)
    (StdHttpBridge.ConnState.dateSecond st) (StdHttpBridge.ConnState.requestEnded st)

/-- The handler is idle before the selected final response is applied. -/
public noncomputable def idle (st : State) : State := withConnState st (handler := StdHttpBridge.ConnHandlerState.idle)

/-- State after applying the response head and draining its first chunk. -/
public noncomputable def drainedState (st : State) (r : Response Body.Full) : State :=
  withConnState st (machine := (sent (machineOf st) r).sendData #[Chunk.ofByteArray (StdHttpBridge.bodyData r.body)])
    (respStream := some r.body)

/-- Ordinary connection state immediately after a protocol step. -/
public noncomputable def stepped (st : State) : State := withConnState st (machine := (machineOf st).step.1)

private theorem responseEvent (handler : σ)
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : StdHttpBridge.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t = ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), u⟩)
    (body : (sent (machineOf dated) r).writer.omitBody = false)
    (chunk : Body.tryRecv r.body u = ⟨.pure (.ok (some (some (Chunk.ofByteArray (StdHttpBridge.bodyData r.body))))), v⟩) :
    StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.response (.ok r)) st s =
      ⟨.pure (.ok (drainedState dated r, false)), v⟩ := by
  unfold StdHttpBridge.ConnState at st dated; unfold StdHttpBridge.ConnState.machine at live body
  unfold StdHttpBridge.ConnRecv.response StdHttpBridge.handleRecvEvent Connection.handleRecvEvent
  simp only [live, final, Bool.false_eq_true, ↓reduceIte]
  unfold idle withConnState StdHttpBridge.refreshDate StdHttpBridge.ConnState.mk StdHttpBridge.ConnState.machine
    StdHttpBridge.ConnState.requestStream StdHttpBridge.ConnState.timer StdHttpBridge.ConnState.response
    StdHttpBridge.ConnState.respStream StdHttpBridge.ConnState.inputWanted StdHttpBridge.ConnHandlerState.idle
    StdHttpBridge.ConnState.pendingHead StdHttpBridge.ConnState.dateSecond StdHttpBridge.ConnState.requestEnded at date
  rw [bindEAsync (lift_io_async_of_ok date), bindEAsync (headApplied size body)]; dsimp only
  rw [bindEAsync (catchOk_async (x := ((sent (Connection.ConnectionState.machine dated) r).sendData
    #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body, false)) (t := v)
    (by rw [bindEAsync (drained chunk)]; exact easync_pure_eq _ v) _)]
  exact easync_pure_eq _ v

private theorem refreshed {fresh : State} (date : StdHttpBridge.refreshDate config st s = .ok fresh t) :
    machineOf fresh = { machineOf st with date := (machineOf fresh).date } ∧
    StdHttpBridge.ConnState.respStream fresh = StdHttpBridge.ConnState.respStream st ∧
    StdHttpBridge.ConnState.handler fresh = StdHttpBridge.ConnState.handler st ∧
    StdHttpBridge.ConnState.response fresh = StdHttpBridge.ConnState.response st := by
  unfold StdHttpBridge.ConnState at st fresh; unfold StdHttpBridge.refreshDate Connection.refreshDate at date
  split at date; · obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok date; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, rest⟩ := Hydra.WP.EIO.bind_ok date; dsimp only at rest
  split at rest <;> (obtain ⟨rfl, rfl⟩ := Hydra.WP.EIO.pure_ok rest; exact ⟨rfl, rfl, rfl, rfl⟩)

/-- The closeBody event ends request input. The selected response stream
is retained until its own EOF event. -/
public theorem endInput (handler : σ) (config : Std.Http.Config) (ctx : CancellationContext)
    (finished : StdHttpBridge.endRequestStream st
      "the request body was discarded after the response was written" s = ⟨.pure (.ok ()), t⟩) :
    ∃ after, StdHttpBridge.processH1Events handler config ctx #[.closeBody] st s =
      ⟨.pure (.ok after), t⟩ ∧ machineOf after = machineOf st ∧
      StdHttpBridge.ConnState.requestEnded after = true ∧
      StdHttpBridge.ConnState.respStream after = StdHttpBridge.ConnState.respStream st := by
  unfold StdHttpBridge.ConnState at st; unfold StdHttpBridge.endRequestStream at finished
  unfold StdHttpBridge.processH1Events Connection.processH1Events; rw [← Array.forIn_toList]; simp only [List.forIn_cons, List.forIn_nil]
  let ended : Connection.ConnectionState Body.Full := { (st : Connection.ConnectionState Body.Full) with requestEnded := true }
  refine ⟨ended, ?_, rfl, rfl, rfl⟩
  rw [bindEAsync (a := ended) (t := t) ?_]; · exact easync_pure_eq _ t
  rw [bindEAsync (a := ForInStep.yield ended) (t := t) ?_]; · exact easync_pure_eq _ t
  rw [bindEAsync finished]; exact easync_pure_eq _ t

/-- A separate selected EOF for the consumed full body advances the
writer and clears the response stream. -/
public theorem endOutput (handler : σ) (config : Std.Http.Config)
    (stream : StdHttpBridge.ConnState.respStream st = some r.body)
    (closed : Body.isClosed r.body s = ⟨.pure (.ok true), t⟩) :
    ∃ after, StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.responseBody none) st s =
      ⟨.pure (.ok (after, false)), t⟩ ∧ machineOf after = (machineOf st).userClosedBody ∧
      StdHttpBridge.ConnState.respStream after = none := by
  unfold StdHttpBridge.ConnState at st; unfold StdHttpBridge.ConnState.respStream at stream
  unfold StdHttpBridge.ConnRecv.responseBody StdHttpBridge.handleRecvEvent Connection.handleRecvEvent
  rw [stream]; dsimp only; rw [bindEAsync closed]; simp only [not_true_eq_false, ↓reduceIte]
  exact ⟨_, easync_pure_eq _ t, rfl, rfl⟩

/-- If the last date refresh leaves the date unchanged, the step after
the response EOF uses exactly the replayed writer state. -/
public theorem finalStep (handler : σ) {after fresh : State}
    (stream : StdHttpBridge.ConnState.respStream st = some r.body)
    (closed : Body.isClosed r.body s = ⟨.pure (.ok true), t⟩)
    (selected : StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.responseBody none) st s =
      ⟨.pure (.ok (after, false)), t⟩)
    (flush : StdHttpBridge.refreshDate config after t = .ok fresh u)
    (stable : (machineOf fresh).date = (machineOf st).userClosedBody.date) :
    (machineOf fresh).step = (machineOf st).userClosedBody.step ∧ StdHttpBridge.ConnState.respStream fresh = none := by
  obtain ⟨_, reached, machine, cleared⟩ := endOutput handler config stream closed
  rw [selected] at reached; cases reached
  obtain ⟨changed, retained, _⟩ := refreshed flush
  unfold StdHttpBridge.ConnState.machine at machine stable changed
  rw [machine, stable] at changed; exact ⟨congrArg (·.step) changed, retained.trans cleared⟩

/-- Assume the loop selects the callback’s full response.
The two date observations are distinct. Replay begins with the machine
dated before applying the head and uses the second date at the write. -/
public theorem responseFrame (handler : σ) {fresh : State} {w : World} {frame : ByteArray} {next : Machine}
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : StdHttpBridge.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t = ⟨.pure (.ok (some (.fixed (StdHttpBridge.bodyData r.body).size))), u⟩)
    (chunk : Body.tryRecv r.body u = ⟨.pure (.ok (some (some (Chunk.ofByteArray (StdHttpBridge.bodyData r.body))))), v⟩)
    (flush : StdHttpBridge.refreshDate config (drainedState dated r) v = .ok fresh w)
    (frameOk : emit (machineOf dated) r (machineOf fresh).date = some (frame, next)) :
    StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.response (.ok r)) st s =
      ⟨.pure (.ok (drainedState dated r, false)), v⟩ ∧
    machineOf dated = { machineOf st with date := (machineOf dated).date } ∧
    StdHttpBridge.ConnState.handler fresh = StdHttpBridge.ConnHandlerState.idle ∧
    StdHttpBridge.ConnState.response fresh = StdHttpBridge.ConnState.response st ∧
    StdHttpBridge.ConnState.respStream fresh = some r.body ∧
    (machineOf fresh).step.2.events = #[.closeBody] ∧
    (machineOf (stepped fresh)).userClosedBody.step.2.events = #[.next] ∧
    frame = (machineOf fresh).step.2.output.toByteArray ++
      (machineOf (stepped fresh)).userClosedBody.step.2.output.toByteArray ∧
    next = (machineOf (stepped fresh)).userClosedBody.step.1 := by
  obtain ⟨initial, _, idleHandler, same⟩ := refreshed date
  obtain ⟨changed, stream, idle', same'⟩ := refreshed flush
  let first := (machineOf fresh).step; let last := first.1.userClosedBody.step
  have output : (do
      guard (!(Body.Full.data r.body).isEmpty)
      guard (!(sent (machineOf dated) r).writer.omitBody)
      let [.closeBody] := first.2.events.toList | none
      let [.next] := last.2.events.toList | none
      return (first.2.output.toByteArray ++ last.2.output.toByteArray, last.1)) = some (frame, next) := by
    have transition : machineOf fresh = ({ sent (machineOf dated) r with date := (machineOf fresh).date } : Machine).sendData
      #[Chunk.ofByteArray (Body.Full.data r.body)] := changed
    unfold last first; rw [transition]; exact frameOk
  cases valid : (Body.Full.data r.body).isEmpty <;> rw [valid] at output; swap; · contradiction
  cases omitted : (sent (machineOf dated) r).writer.omitBody <;> rw [omitted] at output; swap; · contradiction
  simp only [Bool.not_false, guard, pure_bind, ↓reduceIte] at output
  split at output <;> [rename_i headStep; contradiction]
  split at output <;> [rename_i tailStep; contradiction]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj output)
  exact ⟨responseEvent handler live final date size omitted chunk, initial, idle'.trans idleHandler,
    same'.trans same, stream, Array.toList_inj.mp headStep, Array.toList_inj.mp tailStep, rfl, rfl⟩

end Response

end Hydra.Web.Http.Observation.Serial

namespace Hydra.Web.Http.Observation.Pipeline

open Std Async Std.Http Std.Http.Protocol Std.Http.Server Std.Http.Internal Hydra.Web.Http.AsyncBridge

local notation "World" => ST.Internal.Void IO.RealWorld
variable {α σ : Type} [Handler σ]
local notation "State" => StdHttpBridge.ConnState (Handler.ResponseBody σ)

/-- Decision after pushing a step’s output and before processing its events. -/
public noncomputable def gate (handler : σ) (outbox : Outbox α) (events : Array (H1.Event .receiving))
    (state : State) (resume : Unit → Async (ForInStep State)) : Async (ForInStep State) := do
  if events.any StdHttpBridge.needsWrittenOutput then
    if ← outbox.awaitWritten then resume ()
    else StdHttpBridge.reportWriteFailure handler outbox; return .done state
  else resume ()

/-- Exact factorization of the installed loop. The later poll and cleanup
continuations are abstracted, with the ordering through dispatch exposed. -/
public theorem installed [Transport α] (connection : Connection α) (config : Std.Http.Config)
    (ctx : CancellationContext) (handler : σ) :
    let _ : Body (Handler.ResponseBody σ) := Handler.responseBodyInstance
    ∃ (poll : Outbox α → State → Async (ForInStep State)) (cleanup : Outbox α → State → Async Unit),
      StdHttpBridge.connectionHandle connection config ctx handler = (do
        let stream ← Body.mkStream
        let channel ← Std.Channel.new
        let initial : State := StdHttpBridge.ConnState.mk connection.machine stream
          (StdHttpBridge.ConnTimer.keepAlive config.keepAliveTimeout.val) channel none none StdHttpBridge.ConnHandlerState.idle none none true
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
              gate handler outbox step.events state fun _ => do
                let pending ← StdHttpBridge.processH1Events handler config ctx step.events state
                let active ← StdHttpBridge.dispatchPendingRequest handler connection.extensions ctx pending
                poll outbox active
            else StdHttpBridge.reportWriteFailure handler outbox; return .done state
          else return .done st
        cleanup outbox last) := by
  unfold StdHttpBridge.connectionHandle Connection.handle gate; with_reducible exact ⟨_, _, rfl⟩

variable (handler : σ) {head : Request.Head}

/-- A safe head alone followed by needAnswer bypasses the write wait. -/
public theorem safe (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = true) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = resume () := by
  have clear : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      StdHttpBridge.needsWrittenOutput = false := by simp [StdHttpBridge.needsWrittenOutput, Connection.needsWrittenOutput, method]
  unfold gate; rw [clear]; rfl

/-- On the same event shape, an unsafe method requires the write wait. -/
public theorem unsafeHead (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = false) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = (do
      if ← outbox.awaitWritten then resume ()
      else StdHttpBridge.reportWriteFailure handler outbox; pure (ForInStep.done state)) := by
  have wait : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      StdHttpBridge.needsWrittenOutput = true := by simp [StdHttpBridge.needsWrittenOutput, Connection.needsWrittenOutput, method]
  unfold gate; rw [wait]; rfl

local notation "FullState" => StdHttpBridge.ConnState Body.Full

/-- With the response stream cleared, successful next processing installs
the allocated request stream and response channel and abandons the old handler. -/
public theorem reset {s t u v : World} {st : FullState} (config : Std.Http.Config)
    (ctx : CancellationContext) {stream : Body.Stream}
    {channel : Std.Channel (Except IO.Error (Response Body.Full))}
    (clear : StdHttpBridge.ConnState.respStream st = none)
    (finished : StdHttpBridge.endRequestStream st
      "the request body was discarded after the response was written" s = ⟨.pure (.ok ()), t⟩)
    (created : Body.mkStream t = ⟨.pure (.ok stream), u⟩)
    (allocated : (liftM Std.Channel.new : Async _) u = ⟨.pure (.ok channel), v⟩) :
    StdHttpBridge.processH1Events handler config ctx #[.next] st s =
      ⟨.pure (.ok (StdHttpBridge.ConnState.mk (StdHttpBridge.ConnState.machine st)
        stream (StdHttpBridge.ConnTimer.keepAlive config.keepAliveTimeout.val) channel none
        (StdHttpBridge.ConnState.inputWanted st)
        (StdHttpBridge.ConnHandlerState.abandon (StdHttpBridge.ConnState.handler st))
        (StdHttpBridge.ConnState.pendingHead st) (StdHttpBridge.ConnState.dateSecond st)
        (StdHttpBridge.ConnState.requestEnded st))), v⟩ := by
  unfold StdHttpBridge.ConnState at st; unfold StdHttpBridge.ConnState.respStream at clear
  unfold StdHttpBridge.endRequestStream at finished; unfold StdHttpBridge.processH1Events Connection.processH1Events
  rw [← Array.forIn_toList]; simp only [List.forIn_cons, List.forIn_nil]
  let next : Connection.ConnectionState Body.Full := Connection.ConnectionState.mk
    (Connection.ConnectionState.machine st) stream (Connection.Timer.keepAlive config.keepAliveTimeout.val) channel none
    (Connection.ConnectionState.inputWanted st) (Connection.HandlerState.abandon (Connection.ConnectionState.handler st))
    (Connection.ConnectionState.pendingHead st) (Connection.ConnectionState.dateSecond st) (Connection.ConnectionState.requestEnded st)
  rw [bindEAsync (a := next) (t := v) ?_]; · exact easync_pure_eq _ v
  rw [bindEAsync (a := ForInStep.yield next) (t := v) ?_]; · exact easync_pure_eq _ v
  rw [bindEAsync finished, clear]; dsimp only; rw [bindEAsync created, bindEAsync allocated]; exact easync_pure_eq _ v

open Serial

/-- Replay two request heads from one input, with a response in between. -/
public def buffered (bytes : ByteArray) (response : Response Body.Full) (date : Option Header.Value) :
    Option (Request.Head × ByteArray × Machine × Request.Head) := do
  let [.needMoreData _] := start.step.2.events.toList | none
  let (first, events) := (start.step.1.feed bytes).step
  let [.endHeaders head, .needAnswer] := events.events.toList | none
  guard (0 < first.reader.input.remainingBytes)
  let (frame, next) ← emit first response date
  let [.endHeaders second, .needAnswer] := next.step.2.events.toList | none
  return (head, frame, next, second)

/-- The second head is emitted by the successor without feeding more bytes. -/
public theorem pair {bytes frame : ByteArray} {response : Response Body.Full} {date : Option Header.Value}
    {next : Machine} {second : Request.Head} (ok : buffered bytes response date = some (head, frame, next, second)) :
    let before := start.step.1.feed bytes
    before.step.2.events = #[.endHeaders head, .needAnswer] ∧ 0 < before.step.1.reader.input.remainingBytes ∧
    emit before.step.1 response date = some (frame, next) ∧ next.step.2.events = #[.endHeaders second, .needAnswer] := by
  unfold buffered at ok; split at ok; swap; · contradiction
  dsimp only at ok; split at ok; swap; · contradiction
  rename_i first
  simp only [guard] at ok; split at ok; swap; · contradiction
  rename_i tail
  cases sent : emit (start.step.1.feed bytes).step.1 response date <;> rw [sent] at ok; · contradiction
  simp only [bind, Option.bind, pure] at ok; split at ok; swap; · contradiction
  rename_i last
  cases ok; exact ⟨Array.toList_inj.mp first, tail, sent, Array.toList_inj.mp last⟩

end Hydra.Web.Http.Observation.Pipeline
