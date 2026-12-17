import HydraJobsetLaws.Protocol.JobsetGateway.Occurrence
import HydraWebLaws.Http.AttemptLogs
import HydraWebLaws.Http.Historical

/-! Serial GET observations on one HTTP/1 connection. Replay uses the installed
machine on recorded reads and the full response from the installed callback.
Channel completion, socket writes and caller reads are separate observations. -/

namespace Hydra.Web.Http.Observation.Serial

open Lean Std Async Std.Http Std.Http.Protocol Std.Http.Server
open Hydra.Protocol.JobsetGateway
open private Gateway Gateway.mk Gateway.withAttempts instHandlerGateway maxRequestBytes in withServer
open private catchOk from HydraWebLaws.Http.Historical
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private Connection.processH1Events Connection.dispatchPendingRequest
  Connection.ConnectionState Connection.HandlerState.running from Std.Http.Server.Connection

local notation "Token" => ST.Internal.Void IO.RealWorld

abbrev Machine := H1.Machine .receiving

def start : Machine := { config := Config.toH1Config { maxBodySize := maxRequestBytes } }

/-- Retain the machine just before the step that emits the request head.
Do not admit pipeline tails or expect/continue exchanges. -/
def receive (m : Machine) : List ByteArray → Option (Machine × Request.Head)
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

theorem received (got : receive m chunks = some (before, head)) :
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
theorem schedule (got : receive m chunks = some (before, head))
    (service : Jobset.Service) (config : Std.Http.Config) (extensions : Extensions)
    (ctx : CancellationContext) (state : Connection.ConnectionState Body.Full)
    (advanced : Connection.ConnectionState.machine state = before.step.1) (s : Token)
    (attempts : Option Jobset.AttemptLogs.Reader := none) :
    let gateway := attempts.elim (Gateway.mk service) (Gateway.withAttempts service)
    ∃ pending t, Connection.processH1Events gateway config ctx
        before.step.2.events state s = ⟨.pure (.ok pending), t⟩ ∧
      Connection.ConnectionState.machine pending = before.step.1 ∧
      Connection.dispatchPendingRequest gateway extensions ctx pending = (do
        let task ← (Server.Handler.onRequest gateway
          { line := head, body := Connection.ConnectionState.requestStream state, extensions } ctx).asTask
        BaseIO.chainTask task (discard ∘ (Connection.ConnectionState.response state).send)
        return Connection.ConnectionState.mk
          (Connection.ConnectionState.machine pending) (Connection.ConnectionState.requestStream state)
          (Connection.ConnectionState.timer pending) (Connection.ConnectionState.response state)
          (Connection.ConnectionState.respStream pending) (Connection.ConnectionState.inputWanted pending)
          (Connection.HandlerState.running task) none (Connection.ConnectionState.dateSecond pending)
          (Connection.ConnectionState.requestEnded pending)) := by
  dsimp only
  rw [(received got).2]
  obtain ⟨pending, t, done, found, stream, channel⟩ :=
    Ingress.pending_event (attempts.elim (Gateway.mk service) (Gateway.withAttempts service))
      config ctx state head s
  refine ⟨pending, t, done, ?_, ?_⟩
  · unfold Connection.processH1Events at done
    rw [← Array.forIn_toList] at done
    simp only [List.forIn_cons, List.forIn_nil] at done
    cases size : H1.Message.Head.getSize (dir := .receiving) head true <;>
      rw [size] at done <;> cases done <;> exact advanced
  rw [Ingress.dispatch_pending (attempts.elim (Gateway.mk service) (Gateway.withAttempts service))
    extensions ctx pending head found, stream, channel]

/-- One nonempty full JSON body, with the date at head generation supplied
by the connection. The response must still have been fresh at the drain. -/
def emit (machine : Machine) (response : Response Body.Full) (date : Option Header.Value) :
    Option (ByteArray × Machine) := do
  let data := Std.Http.Body.Full.data response.body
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
structure Capture where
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

def join (chunks : List ByteArray) : ByteArray := chunks.foldl (· ++ ·) .empty

/-- Check the absolute GET path at both the replay and the callback.
Restrict the correspondence to query-free requests. -/
def target (line : Request.Head) (parts : Array String) : Bool :=
  match line.uri with
  | .originForm path none =>
    decide (line.method = .get ∧ path.absolute = true ∧
      path.segments.mapM URI.EncodedSegment.decode = some parts)
  | _ => false

def check (m : Machine) (index : Nat) (parts : Array String) (c : Capture) :
    Option Machine := do
  guard (c.position == index)
  let (before, head) ← receive m c.reads
  guard (target head parts && target c.line parts)
  let (frame, next) ← emit before.step.1 c.prepared c.date
  guard (join c.written == frame && join c.observed == frame)
  return next

theorem checked {index : Nat} {parts : Array String} {c : Capture}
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
theorem detail (ok : check m index #["api", "v1", "jobsets", p, n] c = some next)
    (line : req.line = c.line)
    (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    (old : Value) :
    ∃ answer t,
      dispatch service (.read p n) s = .ok answer t ∧
      c.prepared.line.status = (detailReply answer).1 ∧
      Std.Http.Body.Full.data c.prepared.body = (detailReply answer).2.compress.toUTF8 ∧
      let arrival : Occurrence.Answer (fun _ : Nat => .read p n) := ⟨c.position, answer⟩
      Occurrence.project index arrival = [.request, .response answer] ∧
      Occurrence.project index arrival ∈ callerTraces (dispatched service s) (.read p n) ∧
      ∃ final, (endpointLts (dispatched service s)).MTr (initial (.read p n) old)
        [.com .caller .gateway (.command (.read p n)),
         .com .gateway .caller (.result (.read p n) answer)] final ∧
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
theorem invalidRun (ok : check m index #["api", "v1", "jobsets", p, n, "runs", epoch, segment] c =
      some next)
    (line : req.line = c.line)
    (done : handleRequest service req ctx s = ⟨.pure (.ok c.prepared), u⟩)
    {id : Nat} (parsed : segment.toNat? = some id) (invalid : toString id ≠ segment) :
    ∃ payload, Historical.read service p n epoch segment s = .ok (.badRequest, payload) s ∧
      c.prepared.line.status = .badRequest ∧
      Std.Http.Body.Full.data c.prepared.body = payload.compress.toUTF8 := by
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
    exact ⟨_, rfl⟩
  obtain ⟨reason, rejected⟩ := rejected
  cases rejected.symm.trans read
  exact ⟨_, rejected, code, body⟩

section AttemptBindings

open Hydra.Jobset.AttemptLogs Hydra.Protocol.AuthorityCall

private theorem discoveryReturns (reader : Option Reader) (key : Discovery.StepKey) (s : Token) :
    ∃ answer t, Discovery.observe reader key s = .ok answer t := by
  cases reader with
  | none => exact ⟨.unsupported, s, rfl⟩
  | some port =>
    simp only [Discovery.observe]
    erw [Hydra.EST.bind_apply]
    have h : (liftM (port.bindings key.val).toBaseIO : IO _) s =
        .ok ((port.bindings key.val).toBaseIO s).val ((port.bindings key.val).toBaseIO s).state := rfl
    erw [h]
    cases call : port.bindings key.val s with
    | error err t =>
      simp only [EIO.toBaseIO, call]
      exact ⟨.unavailable, t, rfl⟩
    | ok rows t =>
      simp only [EIO.toBaseIO, call]
      by_cases checked : Discovery.valid key rows
      · exact ⟨.found ⟨rows, checked⟩, t, by simp only [dite_eq_left checked]; rfl⟩
      · exact ⟨.unavailable, t, by simp only [dite_eq_right checked]; rfl⟩

/-- Replay and the mounted callback agree on the observation at the exact
step. The position is recorded and the callback's evaluation is a premise. -/
theorem attemptBindings {reader : Option Reader} {id selection step : String}
    {key : Discovery.StepKey}
    (ok : check m index #["api", "v2", "jobsets", p, n, "attempt-logs", epoch, id, selection, step] c =
      some next)
    (line : req.line = c.line)
    (decoded : Attempt.stepKey? p n epoch id selection step = some key)
    (done : Server.Handler.onRequest
      (reader.elim (Gateway.mk service) (Gateway.withAttempts service)) req ctx s =
        ⟨.pure (.ok c.prepared), u⟩)
    (old : Value Discovery.StepKey (Discovery.Result key)) :
    c.position = index ∧ ∃ answer t,
      Discovery.observe reader key s = .ok answer t ∧
      c.prepared.line.status = (Attempt.bindingsReply answer).1 ∧
      Std.Http.Body.Full.data c.prepared.body = (Attempt.bindingsReply answer).2.compress.toUTF8 ∧
      join c.written = join c.observed ∧
      (c.prepared.line.status = .ok → ∃ rows port, reader = some port ∧ answer = .found rows ∧
        port.bindings key.val s = .ok rows.val t) ∧
      (caller key (Attempt.Bindings.answers reader key)).MTr .ready
        [.call key, .response key answer] (.answered answer) ∧
      ∃ final, (serviceLts (Attempt.Bindings.answers reader)).MTr
        (Hydra.Protocol.AuthorityCall.initial key old)
        [.com .client .service (.request key), .com .service .client (.response key answer)] final ∧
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
