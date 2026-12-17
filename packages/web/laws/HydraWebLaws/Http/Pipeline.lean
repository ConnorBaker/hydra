import HydraWebLaws.Http.Response

namespace Hydra.Web.Http.Observation.Pipeline

open Std Async Std.Http Std.Http.Protocol Std.Http.Server Std.Http.Internal
open private Connection.handle Connection.ConnectionState Connection.Timer.keepAlive
  Connection.HandlerState.idle Connection.refreshDate Connection.needsWrittenOutput
  Connection.reportWriteFailure Connection.processH1Events Connection.dispatchPendingRequest
  Connection.HandlerState.abandon Connection.endRequestStream from Std.Http.Server.Connection
open private ready from HydraWebLaws.Http.Response

variable {α σ : Type} [Handler σ]

local notation "State" => Connection.ConnectionState (Handler.ResponseBody σ)

/-- Decision after pushing a step’s output and before processing its events. -/
def gate (handler : σ) (outbox : Outbox α) (events : Array (H1.Event .receiving))
    (state : State) (resume : Unit → Async (ForInStep State)) : Async (ForInStep State) := do
  if events.any Connection.needsWrittenOutput then
    if ← outbox.awaitWritten then resume ()
    else
      Connection.reportWriteFailure handler outbox
      return .done state
  else resume ()

/-- Exact factorization of the installed loop. The later poll and cleanup
continuations are abstracted, with the ordering through dispatch exposed. -/
theorem installed [Transport α] (connection : Connection α) (config : Std.Http.Config)
    (ctx : CancellationContext) (handler : σ) :
    let _ : Body (Handler.ResponseBody σ) := Handler.responseBodyInstance
    ∃ (poll : Outbox α → State → Async (ForInStep State)) (cleanup : Outbox α → State → Async Unit),
      Connection.handle connection config ctx handler = (do
        let stream ← Body.mkStream
        let channel ← Std.Channel.new
        let initial : State := Connection.ConnectionState.mk connection.machine stream
          (Connection.Timer.keepAlive config.keepAliveTimeout.val) channel none none Connection.HandlerState.idle none none true
        let outbox ← Outbox.new connection.socket config.writeTimeout.toInt.toNat
        let last ← forIn Lean.Loop.mk initial fun _ st => do
          if ¬(Connection.ConnectionState.machine st).halted then
            let dated ← Connection.refreshDate config st
            let (m, step) := (Connection.ConnectionState.machine dated).step
            let state := Connection.ConnectionState.mk m (Connection.ConnectionState.requestStream dated)
              (Connection.ConnectionState.timer dated) (Connection.ConnectionState.response dated)
              (Connection.ConnectionState.respStream dated) (Connection.ConnectionState.inputWanted dated)
              (Connection.ConnectionState.handler dated) (Connection.ConnectionState.pendingHead dated)
              (Connection.ConnectionState.dateSecond dated) (Connection.ConnectionState.requestEnded dated)
            if ← outbox.push step.output then
              gate handler outbox step.events state fun _ => do
                let pending ← Connection.processH1Events handler config ctx step.events state
                let active ← Connection.dispatchPendingRequest handler connection.extensions ctx pending
                poll outbox active
            else
              Connection.reportWriteFailure handler outbox
              return .done state
          else return .done st
        cleanup outbox last) := by
  unfold Connection.handle gate
  with_reducible exact ⟨_, _, rfl⟩

variable (handler : σ) {head : Request.Head}

/-- A safe head alone followed by needAnswer bypasses the write wait. -/
theorem safe (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = true) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = resume () := by
  have clear : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      Connection.needsWrittenOutput = false := by
    simp [Connection.needsWrittenOutput, method]
  unfold gate
  rw [clear]
  rfl

/-- On the same event shape, an unsafe method requires the write wait. -/
theorem unsafeHead (outbox : Outbox α) (state : State) (resume : Unit → Async (ForInStep State))
    (method : head.method.isSafe = false) :
    gate handler outbox #[.endHeaders head, .needAnswer] state resume = (do
      if ← outbox.awaitWritten then resume ()
      else
        Connection.reportWriteFailure handler outbox
        pure (ForInStep.done state)) := by
  have wait : (#[.endHeaders head, .needAnswer] : Array (H1.Event .receiving)).any
      Connection.needsWrittenOutput = true := by
    simp [Connection.needsWrittenOutput, method]
  unfold gate
  rw [wait]
  rfl

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "FullState" => Connection.ConnectionState Body.Full

/-- With the response stream cleared, successful next processing installs
the allocated request stream and response channel and abandons the old handler. -/
theorem reset {s t u v : World} {st : FullState} (config : Std.Http.Config)
    (ctx : CancellationContext) {stream : Body.Stream}
    {channel : Std.Channel (Except IO.Error (Response Body.Full))}
    (clear : Connection.ConnectionState.respStream st = none)
    (finished : Connection.endRequestStream st
      "the request body was discarded after the response was written" s = ⟨.pure (.ok ()), t⟩)
    (created : Body.mkStream t = ⟨.pure (.ok stream), u⟩)
    (allocated : (liftM Std.Channel.new : Async _) u = ⟨.pure (.ok channel), v⟩) :
    Connection.processH1Events handler config ctx #[.next] st s =
      ⟨.pure (.ok (Connection.ConnectionState.mk (Connection.ConnectionState.machine st)
        stream (Connection.Timer.keepAlive config.keepAliveTimeout.val) channel none
        (Connection.ConnectionState.inputWanted st)
        (Connection.HandlerState.abandon (Connection.ConnectionState.handler st))
        (Connection.ConnectionState.pendingHead st) (Connection.ConnectionState.dateSecond st)
        (Connection.ConnectionState.requestEnded st))), v⟩ := by
  unfold Connection.processH1Events
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  let next := Connection.ConnectionState.mk (Connection.ConnectionState.machine st)
    stream (Connection.Timer.keepAlive config.keepAliveTimeout.val) channel none
    (Connection.ConnectionState.inputWanted st)
    (Connection.HandlerState.abandon (Connection.ConnectionState.handler st))
    (Connection.ConnectionState.pendingHead st) (Connection.ConnectionState.dateSecond st)
    (Connection.ConnectionState.requestEnded st)
  rw [ready (x := next) (t := v) ?_]
  · rfl
  rw [ready (x := ForInStep.yield next) (t := v) ?_]
  · rfl
  rw [ready finished, clear]
  dsimp only
  rw [ready created, ready allocated]
  rfl

open Serial

/-- Replay two request heads from one input, with a response in between. -/
def buffered (bytes : ByteArray) (response : Response Body.Full) (date : Option Header.Value) :
    Option (Request.Head × ByteArray × Machine × Request.Head) := do
  let [.needMoreData _] := start.step.2.events.toList | none
  let (first, events) := (start.step.1.feed bytes).step
  let [.endHeaders head, .needAnswer] := events.events.toList | none
  guard (0 < first.reader.input.remainingBytes)
  let (frame, next) ← emit first response date
  let [.endHeaders second, .needAnswer] := next.step.2.events.toList | none
  return (head, frame, next, second)

/-- The second head is emitted by the successor without feeding more bytes. -/
theorem pair {bytes frame : ByteArray} {response : Response Body.Full} {date : Option Header.Value}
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
