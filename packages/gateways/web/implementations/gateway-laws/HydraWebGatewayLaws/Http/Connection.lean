module

public import HydraJobsetLaws.Protocol.JobsetGateway.Occurrence
public import HydraWebGatewayLaws.Http.AttemptLogs
public import HydraWebGatewayLaws.Http.Historical
public import HydraWebGatewayLaws.Http.StdHttpBridge
import HydraFoundationProof.WP
import all HydraJobsetApi.Protocol.JobsetGateway.Core
import all HydraSessions.AuthorityCall
import all HydraWebLocal.Http
import all HydraWebGatewayLaws.Http.AttemptLogs
import all HydraWebGatewayLaws.Http.Endpoint
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Lean.Data.Json.Printer
import all Std.Async.Basic
import all Std.Http.Data.Body.Full
import all Std.Http.Data.Body.Stream
import all Std.Http.Data.Response
import all Std.Http.Server.Connection

/-! Serial GET observations on one HTTP/1 connection. Replay uses the installed
machine on recorded reads and the full response from the installed callback.
Channel completion, socket writes and caller reads are separate observations. -/

namespace Hydra.Web.Http.Observation.Serial

open Lean Std Async Std.Http Std.Http.Protocol Std.Http.Server
open Hydra.Protocol.JobsetGateway

local notation "Token" => ST.Internal.Void IO.RealWorld

public abbrev Machine := H1.Machine .receiving

public def start : Machine := { config := Config.toH1Config { maxBodySize := maxRequestBytes } }

/-- Retain the machine just before the step that emits the request head.
Do not admit pipeline tails or expect/continue exchanges. -/
public def receive (m : Machine) : List ByteArray → Option (Machine × Request.Head)
  | [] =>
    match m.step.2.events.toList with
    | [.endHeaders head, .needAnswer] =>
      if m.step.1.reader.input.remainingBytes = 0 then some (m, head) else none
    | _ => none
  | bytes :: rest =>
    match m.step.2.events.toList with
    | [.needMoreData _] => receive (m.step.1.feed bytes) rest
    | _ => none

variable {m before next : Machine} {chunks : List ByteArray} {head : Request.Head}

public theorem received (got : receive m chunks = some (before, head)) :
    Ingress.Reads m chunks head ∧ before.step.2.events = #[.endHeaders head, .needAnswer] := by
  induction chunks generalizing m with
  | nil =>
    rw [receive] at got
    split at got
    · rename_i line events
      split at got
      · cases got
        exact ⟨.ready events (by assumption), Array.toList_inj.mp events⟩
      · contradiction
    · contradiction
  | cons b bs ih =>
    rw [receive] at got
    split at got
    · obtain ⟨read, events⟩ := ih got
      exact ⟨.more (by assumption) read, events⟩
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
  dsimp only
  rw [(received got).2]
  obtain ⟨pending, t, done, found, stream, channel⟩ :=
    Ingress.pending_event (Attempt.attemptGateway service attempts)
      config ctx state head s
  refine ⟨pending, t, done, ?_, ?_⟩
  · exact (Ingress.pending_event_machine (Attempt.attemptGateway service attempts)
      config ctx state head done).trans advanced
  rw [Ingress.dispatch_pending (Attempt.attemptGateway service attempts)
    extensions ctx pending head found, stream, channel]

/-- One nonempty full JSON body, with the date at head generation supplied
by the connection. The response must still have been fresh at the drain. -/
public def emit (machine : Machine) (response : Response Body.Full) (date : Option Header.Value) :
    Option (ByteArray × Machine) := do
  let data := StdHttpBridge.bodyData response.body
  guard (!data.isEmpty)
  let sized := machine.setKnownSize (.fixed data.size)
  let sent := sized.send response.line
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
    decide (line.method = .get ∧ path.absolute = true ∧
      path.segments.mapM URI.EncodedSegment.decode = some parts)
  | _ => false

public def check (m : Machine) (index : Nat) (parts : Array String) (c : Capture) :
    Option Machine := do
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
  simp [check, Option.bind_eq_some_iff] at ok
  simpa only [and_assoc] using ok

private theorem selected {line : Request.Head} {parts : Array String}
    (ok : target line parts) :
    ∃ path, line.uri = .originForm path none ∧ line.method = .get ∧
      path.segments.mapM URI.EncodedSegment.decode = some parts := by
  unfold target at ok
  split at ok
  · obtain ⟨method, _, decoded⟩ := of_decide_eq_true ok
    exact ⟨_, by assumption, method, decoded⟩
  · contradiction

variable {service : Jobset.Service} {ctx : CancellationContext} {s u : Token}
    {req : Request Body.Stream} {c : Capture} {index : Nat} {p n epoch segment : String}

/-- The replayed detail request and the callback select the same command.
The invocation is identified by callback entry, even for repeated absence.
Receipt of the complete emitted bytes is checked independently of the
application exchange. No general task progress is required. -/
public theorem detail (ok : check m index #["api", "v1", "jobsets", p, n] c = some next)
    (line : req.line = c.line)
    (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    (old : Value) :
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
        final.store .caller () = .result (.read p n) answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨same, _, _, _, _, routed, _⟩ := checked ok
  rw [← line] at routed
  obtain ⟨_, uri, method, parts⟩ := selected routed
  obtain ⟨answer, t, response, v, called, returned, status, body, _⟩ :=
    routed_detail service ctx s uri method parts old
  cases done.symm.trans returned
  let arrival : Occurrence.Answer (fun _ : Nat => .read p n) := ⟨c.position, answer⟩
  have seen := (Occurrence.project_iff index arrival answer).mpr (by rw [← same])
  have trace := Occurrence.session (fun _ => dispatched service s) arrival ⟨t, called⟩ index old
  exact ⟨answer, t, called, status, body, seen, trace.1, trace.2 _ seen⟩

/-- A noncanonical decimal run number never invokes the jobset service.
The input token is unchanged by the lookup. JSON preparation allocates
its own response after that point. -/
public theorem invalidRun (ok : check m index #["api", "v1", "jobsets", p, n, "runs", epoch, segment] c =
      some next)
    (line : req.line = c.line)
    (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    {id : Nat} (parsed : segment.toNat? = some id) (invalid : toString id ≠ segment) :
    ∃ payload, Historical.read service p n epoch segment s = .ok (.badRequest, payload) s ∧
      c.prepared.line.status = .badRequest ∧
      StdHttpBridge.bodyData c.prepared.body = payload.compress.toUTF8 := by
  obtain ⟨_, _, _, _, _, routed, _⟩ := checked ok
  rw [← line] at routed
  obtain ⟨_, uri, method, parts⟩ := selected routed
  obtain ⟨status, payload, t, response, v, read, returned, code, body⟩ :=
    routed_history service ctx s uri method parts
  cases done.symm.trans returned
  have rejected : ∃ payload, Historical.read service p n epoch segment s =
      .ok (.badRequest, payload) s := by
    change id.repr ≠ segment at invalid
    simp [Historical.read, parsed, invalid]
    exact ⟨_, Hydra.WP.EIO.pure_eq _ s⟩
  obtain ⟨reason, rejected⟩ := rejected
  cases rejected.symm.trans read
  exact ⟨_, rejected, code, body⟩

section AttemptBindings

open Hydra.Jobset.AttemptLogs Hydra.Protocol.AuthorityCall

private theorem baseAsync_pure_eq {α : Type} (a : α) (s : Token) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ := by
  unfold BaseAsync.pure
  exact Hydra.WP.BaseIO.pure_eq _ s

private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α} {s t : Token}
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

private theorem catchOk {α : Type} {action : ContextAsync α} {x : α} {ctx : CancellationContext}
    {s t : Token} (done : action ctx s = ⟨.pure (.ok x), t⟩) (f : IO.Error → ContextAsync α) :
    (tryCatch action f) ctx s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  exact baseAsync_pure_eq _ _

private theorem discoveryReturns (reader : Option Reader) (key : Discovery.StepKey) (s : Token) :
    ∃ answer t, Discovery.observe reader key s = .ok answer t := by
  open Hydra.WP Std.WP in
  cases reader with
  | none =>
    refine ⟨.unsupported, s, ?_⟩
    unfold Discovery.observe
    exact Triple.ok_of (by set_option experimental.vcgen true in vcgen)
  | some port =>
    unfold Discovery.observe
    dsimp only
    cases call : port.bindings key.val s with
    | error err t =>
      refine ⟨.unavailable, t, ?_⟩
      set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
        (first | (rename_i h _; rw [call] at h; cases h) | (rename_i h; rw [call] at h; cases h; rfl))
    | ok rows t =>
      by_cases checked : Discovery.valid key rows
      · refine ⟨.found ⟨rows, checked⟩, t, ?_⟩
        set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
          (first | (rename_i h _; rw [call] at h; cases h; first | rfl | contradiction) | (rename_i h; rw [call] at h; cases h))
      · refine ⟨.unavailable, t, ?_⟩
        set_option experimental.vcgen true in apply Triple.ok_of; vcgen <;>
          (first | (rename_i h _; rw [call] at h; cases h; first | rfl | exact absurd ‹_› checked) | (rename_i h; rw [call] at h; cases h))

/-- Replay and the mounted callback agree on the observation at the exact
step. The position is recorded and the callback's evaluation is a premise. -/
public theorem attemptBindings {reader : Option Reader} {id selection step : String}
    {key : Discovery.StepKey}
    (ok : check m index #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step] c =
      some next)
    (line : req.line = c.line)
    (decoded : Attempt.stepKey? p n epoch id selection step = some key)
    (done : Server.Handler.onRequest
      (Attempt.attemptGateway service reader) req ctx s =
        ⟨.pure (.ok c.prepared), u⟩)
    (old : Value Discovery.StepKey (Discovery.Result key)) :
    c.position = index ∧ ∃ answer t,
      Discovery.observe reader key s = .ok answer t ∧
      c.prepared.line.status = (Attempt.bindingsReply answer).1 ∧
      StdHttpBridge.bodyData c.prepared.body = (Attempt.bindingsReply answer).2.compress.toUTF8 ∧
      join c.written = join c.observed ∧
      (c.prepared.line.status = .ok → ∃ rows port, reader = some port ∧ answer = .found rows ∧
        port.bindings key.val s = .ok rows.val t) ∧
      (caller key (Attempt.Bindings.answers reader key)).MTr .ready
        [.call key, .response key answer] (.answered answer) ∧
      ∃ final, (serviceLts (Request := Discovery.StepKey) (Reply := Discovery.Result key)).MTr
        (Hydra.Protocol.AuthorityCall.initial (Attempt.Bindings.answers reader) key old)
        [.com .client .service (.request key : Value Discovery.StepKey (Discovery.Result key)),
         .com .service .client (.response key answer : Value Discovery.StepKey (Discovery.Result key))] final ∧
        final.store .client () = .response key answer ∧ ∀ role, final.net role = .nil := by
  obtain ⟨position, _, _, _, _, routed, _, wire⟩ := checked ok
  rw [← line] at routed
  obtain ⟨_, uri, method, parts⟩ := selected routed
  rw [Attempt.Bindings.routed service reader uri method parts decoded] at done
  obtain ⟨answer, t, seen⟩ := discoveryReturns reader key s
  obtain ⟨⟨response, v, returned, code, body⟩, localTrace, globalTrace⟩ :=
    Attempt.Bindings.exchange ctx old seen
  cases done.symm.trans (catchOk returned _)
  refine ⟨position, answer, t, seen, code, body, wire, ?_, localTrace, globalTrace⟩
  intro successful
  cases answer with
  | unsupported => rw [code] at successful; cases successful
  | unavailable => rw [code] at successful; cases successful
  | found rows =>
    obtain ⟨port, mounted, read⟩ := Attempt.Bindings.found seen
    exact ⟨rows, port, mounted, rfl, read⟩

end AttemptBindings

end Hydra.Web.Http.Observation.Serial
