module

public import HydraWebGatewayLaws.Http.Response
public import HydraWebGatewayLaws.Http.StdHttpBridge
import HydraFoundationProof.WP
import all HydraWebGatewayLaws.Http.Response
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Std.Async.Basic
import all Std.Http.Data.Body.Stream
import all Std.Http.Protocol.H1
import all Std.Http.Server.Connection

namespace Hydra.Web.Http.Observation.Pipeline

open Std Async Std.Http Std.Http.Protocol Std.Http.Server Std.Http.Internal

local notation "World" => ST.Internal.Void IO.RealWorld

private theorem baseAsync_pure_eq {α : Type} (a : α) (s : World) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ := by
  unfold BaseAsync.pure
  exact Hydra.WP.BaseIO.pure_eq _ s

private theorem easync_pure_eq {α : Type} (a : α) (s : World) :
    (pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

private theorem bindBase {α β : Type} {action : BaseAsync α} {x : α} {s t : World}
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

private theorem ready {α β : Type} {action : Async α} {x : α} {s t : World}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : α → Async β) :
    (action >>= f) s = f x t := by
  change EAsync.bind action f s = _
  unfold EAsync.bind BaseAsync.mk
  exact bindBase done _

variable {α σ : Type} [Handler σ]

local notation "State" => StdHttpBridge.ConnState (Handler.ResponseBody σ)

/-- Decision after pushing a step’s output and before processing its events. -/
public noncomputable def gate (handler : σ) (outbox : Outbox α) (events : Array (H1.Event .receiving))
    (state : State) (resume : Unit → Async (ForInStep State)) : Async (ForInStep State) := do
  if events.any StdHttpBridge.needsWrittenOutput then
    if ← outbox.awaitWritten then resume ()
    else
      StdHttpBridge.reportWriteFailure handler outbox
      return .done state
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
            else
              StdHttpBridge.reportWriteFailure handler outbox
              return .done state
          else return .done st
        cleanup outbox last) := by
  unfold StdHttpBridge.connectionHandle Connection.handle gate
  with_reducible exact ⟨_, _, rfl⟩

variable (handler : σ) {head : Request.Head}

/-- A safe head alone followed by needAnswer bypasses the write wait. -/
public theorem safe (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = true) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = resume () := by
  have clear : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      StdHttpBridge.needsWrittenOutput = false := by
    simp [StdHttpBridge.needsWrittenOutput, Connection.needsWrittenOutput, method]
  unfold gate
  rw [clear]
  rfl

/-- On the same event shape, an unsafe method requires the write wait. -/
public theorem unsafeHead (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = false) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = (do
      if ← outbox.awaitWritten then resume ()
      else
        StdHttpBridge.reportWriteFailure handler outbox
        pure (ForInStep.done state)) := by
  have wait : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      StdHttpBridge.needsWrittenOutput = true := by
    simp [StdHttpBridge.needsWrittenOutput, Connection.needsWrittenOutput, method]
  unfold gate
  rw [wait]
  rfl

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
  unfold StdHttpBridge.ConnState at st
  unfold StdHttpBridge.ConnState.respStream at clear
  unfold StdHttpBridge.endRequestStream at finished
  unfold StdHttpBridge.processH1Events Connection.processH1Events
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  let next : Connection.ConnectionState Body.Full := Connection.ConnectionState.mk
    (Connection.ConnectionState.machine st)
    stream (Connection.Timer.keepAlive config.keepAliveTimeout.val) channel none
    (Connection.ConnectionState.inputWanted st)
    (Connection.HandlerState.abandon (Connection.ConnectionState.handler st))
    (Connection.ConnectionState.pendingHead st) (Connection.ConnectionState.dateSecond st)
    (Connection.ConnectionState.requestEnded st)
  rw [ready (x := next) (t := v) ?_]
  · exact easync_pure_eq _ v
  rw [ready (x := ForInStep.yield next) (t := v) ?_]
  · exact easync_pure_eq _ v
  rw [ready finished, clear]
  dsimp only
  rw [ready created, ready allocated]
  exact easync_pure_eq _ v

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
    {next : Machine} {second : Request.Head}
    (ok : buffered bytes response date = some (head, frame, next, second)) :
    let before := start.step.1.feed bytes
    before.step.2.events = #[.endHeaders head, .needAnswer] ∧
    0 < before.step.1.reader.input.remainingBytes ∧
    emit before.step.1 response date = some (frame, next) ∧
    next.step.2.events = #[.endHeaders second, .needAnswer] := by
  unfold buffered at ok
  split at ok
  case h_2 => contradiction
  dsimp only at ok
  split at ok
  case h_2 => contradiction
  rename_i first
  simp only [guard] at ok
  split at ok
  case isFalse => contradiction
  rename_i tail
  cases sent : emit (start.step.1.feed bytes).step.1 response date <;> rw [sent] at ok
  case none => contradiction
  rename_i result
  obtain ⟨frame₀, next₀⟩ := result
  simp only [bind, Option.bind, pure] at ok
  split at ok
  case h_2 => contradiction
  rename_i last
  cases ok
  exact ⟨Array.toList_inj.mp first, tail, sent, Array.toList_inj.mp last⟩

end Hydra.Web.Http.Observation.Pipeline
