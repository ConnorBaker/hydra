import HydraWebLaws.Http.Connection

/-! A selected gateway reply at the HTTP/1 connection loop. Model the
installed response event separately from successful transport delivery. -/

namespace Hydra.Web.Http.Observation.Serial

open Std Async Std.Http Std.Http.Protocol Std.Http.Server
open private Std.Http.Body.Full.data from Std.Http.Data.Body.Full
open private bindBase from HydraWebLaws.Http.Historical
open private Connection.ConnectionState Connection.HandlerState.idle Connection.Recv.response
  Connection.Recv.responseBody Connection.handleRecvEvent Connection.applyResponse
  Connection.refreshDate Connection.tryDrainBody Connection.processH1Events
  Connection.endRequestStream Connection.HandlerState.running Connection.HandlerState.isRunning
  Connection.buildPollSources Connection.PollSources Connection.pollNextEvent
  Connection.Recv Connection.Recv.timeout Connection.Recv.shutdown Connection.Recv.close
  Connection.reportFailure from Std.Http.Server.Connection

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "State" => Connection.ConnectionState Body.Full

variable {s t u v : World} {r : Response Body.Full} {m : Machine}

private theorem ready {α β : Type} {action : Async α} {x : α}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : α → Async β) :
    (action >>= f) s = f x t := by
  change EAsync.bind action f s = _
  unfold EAsync.bind BaseAsync.mk
  rw [bindBase done]

private theorem guarded {α : Type} {action : Async α} {x : α}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : IO.Error → Async α) :
    (tryCatch action f) s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  rfl

private def sent (m : Machine) (r : Response Body.Full) : Machine :=
  (m.setKnownSize (.fixed (Std.Http.Body.Full.data r.body).size)).send r.line

private theorem headApplied
    (size : Body.getKnownSize r.body s =
      ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), t⟩)
    (body : (sent m r).writer.omitBody = false) :
    Connection.applyResponse m r s = ⟨.pure (.ok (sent m r, some r.body)), t⟩ := by
  unfold Connection.applyResponse
  rw [ready size]
  simp only [sent] at body
  simp only [body, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem drained
    (chunk : Body.tryRecv r.body s =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), t⟩) :
    Connection.tryDrainBody m r.body s =
      ⟨.pure (.ok (m.sendData #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body)), t⟩ := by
  unfold Connection.tryDrainBody
  rw [ready chunk]
  rfl

variable {σ : Type} [Handler σ] {handler : σ} {config : Std.Http.Config}
  {st dated : State}

local notation "machineOf" => Connection.ConnectionState.machine

/-- While a bodyless request awaits its task, polling retains the response
channel without reading another request. Cancellation remains possible. -/
theorem waiting {α : Type} [Transport α] (socket : α) (ctx : CancellationContext)
    (wanted : Option (Option Nat)) (limit : Nat) {task : Task (Except IO.Error (Response Body.Full))}
    (running : Connection.ConnectionState.handler st = Connection.HandlerState.running task)
    (bodyless : (machineOf st).canPullBody = false)
    (empty : Connection.ConnectionState.respStream st = none)
    (unsent : (machineOf st).writer.sentMessage = false) :
    Connection.buildPollSources socket ctx st wanted limit s =
      ⟨.pure (.ok (Connection.PollSources.mk none none wanted.join
        (some (Connection.ConnectionState.response st)) none none ctx)), s⟩ := by
  unfold Connection.buildPollSources
  rw [ite_eq_right (by simp [bodyless]), ready (x := false) (t := s) (by rfl)]
  simp only [bodyless, running, empty, unsent, Connection.HandlerState.isRunning,
    Bool.false_eq_true, ↓reduceIte, and_false, false_and, or_false,
    Option.isSome_none, Bool.not_true]
  rfl

/-- Polling those sources races only cancellation and the response
channel. The winner and successful delivery are separate premises. -/
theorem responsePoll {α : Type} [Transport α] (handler : σ) (config : Std.Http.Config)
    (ctx : CancellationContext) (wanted : Option Nat)
    (channel : Std.Channel (Except IO.Error (Response Body.Full))) :
    Connection.pollNextEvent config handler
      (Connection.PollSources.mk (α := α) none none wanted (some channel) none none ctx) =
      (do
        try
          Selectable.one #[
            .case ctx.doneSelector (fun _ => do
              match ← ctx.getCancellationReason with
              | some .deadline => pure Connection.Recv.timeout
              | _ => pure Connection.Recv.shutdown),
            .case channel.recvSelector (fun r => pure (Connection.Recv.response r))]
        catch e =>
          Connection.reportFailure handler e
          pure Connection.Recv.close) := by
  rfl

/-- The handler is idle before the selected final response is applied. -/
def idle (st : State) : State :=
  Connection.ConnectionState.mk (machineOf st) (Connection.ConnectionState.requestStream st)
    (Connection.ConnectionState.timer st) (Connection.ConnectionState.response st)
    (Connection.ConnectionState.respStream st) (Connection.ConnectionState.inputWanted st)
    Connection.HandlerState.idle (Connection.ConnectionState.pendingHead st)
    (Connection.ConnectionState.dateSecond st) (Connection.ConnectionState.requestEnded st)

/-- State after applying the response head and draining its first chunk. -/
def drainedState (st : State) (r : Response Body.Full) : State :=
  Connection.ConnectionState.mk
    ((sent (machineOf st) r).sendData #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)])
    (Connection.ConnectionState.requestStream st) (Connection.ConnectionState.timer st)
    (Connection.ConnectionState.response st) (some r.body) (Connection.ConnectionState.inputWanted st)
    (Connection.ConnectionState.handler st) (Connection.ConnectionState.pendingHead st)
    (Connection.ConnectionState.dateSecond st) (Connection.ConnectionState.requestEnded st)

private theorem lifted {α : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) :
    (liftM action : Async α) s = ⟨.pure (.ok x), t⟩ := by
  change ST.Out.mk (MaybeTask.pure (action.toBaseIO s).val) (action.toBaseIO s).state = _
  simp only [EIO.toBaseIO, done]

private theorem responseEvent (handler : σ)
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : Connection.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t =
      ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), u⟩)
    (body : (sent (machineOf dated) r).writer.omitBody = false)
    (chunk : Body.tryRecv r.body u =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), v⟩) :
    Connection.handleRecvEvent handler config (Connection.Recv.response (.ok r)) st s =
      ⟨.pure (.ok (drainedState dated r, false)), v⟩ := by
  unfold Connection.handleRecvEvent
  simp only [live, final, Bool.false_eq_true, ↓reduceIte]
  unfold idle at date
  rw [ready (lifted date), ready (headApplied size body)]
  dsimp only
  rw [ready (guarded (x := ((sent (machineOf dated) r).sendData
    #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body, false)) (t := v) ?_ _)]
  · rfl
  rw [ready (drained chunk)]
  rfl

private theorem refreshed {fresh : State}
    (date : Connection.refreshDate config st s = .ok fresh t) :
    machineOf fresh = { machineOf st with date := (machineOf fresh).date } ∧
    Connection.ConnectionState.respStream fresh = Connection.ConnectionState.respStream st ∧
    Connection.ConnectionState.handler fresh = Connection.ConnectionState.handler st ∧
    Connection.ConnectionState.response fresh = Connection.ConnectionState.response st := by
  unfold Connection.refreshDate at date
  split at date
  · cases date; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, rest⟩ := Hydra.EST.bind_ok.mp date
  split at rest <;> cases rest <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Ordinary connection state immediately after a protocol step. -/
def stepped (st : State) : State :=
  Connection.ConnectionState.mk (machineOf st).step.1
    (Connection.ConnectionState.requestStream st) (Connection.ConnectionState.timer st)
    (Connection.ConnectionState.response st) (Connection.ConnectionState.respStream st)
    (Connection.ConnectionState.inputWanted st) (Connection.ConnectionState.handler st)
    (Connection.ConnectionState.pendingHead st) (Connection.ConnectionState.dateSecond st)
    (Connection.ConnectionState.requestEnded st)

/-- The closeBody event ends request input. The selected response stream
is retained until its own EOF event. -/
theorem endInput (handler : σ) (config : Std.Http.Config) (ctx : CancellationContext)
    (finished : Connection.endRequestStream st
      "the request body was discarded after the response was written" s = ⟨.pure (.ok ()), t⟩) :
    ∃ after, Connection.processH1Events handler config ctx #[.closeBody] st s =
      ⟨.pure (.ok after), t⟩ ∧ machineOf after = machineOf st ∧
      Connection.ConnectionState.requestEnded after = true ∧
      Connection.ConnectionState.respStream after = Connection.ConnectionState.respStream st := by
  unfold Connection.processH1Events
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  let ended := Connection.ConnectionState.mk (machineOf st) (Connection.ConnectionState.requestStream st)
    (Connection.ConnectionState.timer st) (Connection.ConnectionState.response st)
    (Connection.ConnectionState.respStream st) (Connection.ConnectionState.inputWanted st)
    (Connection.ConnectionState.handler st) (Connection.ConnectionState.pendingHead st)
    (Connection.ConnectionState.dateSecond st) true
  refine ⟨ended, ?_, rfl, rfl, rfl⟩
  rw [ready (x := ended) (t := t) ?_]
  · rfl
  rw [ready (x := ForInStep.yield ended) (t := t) ?_]
  · rfl
  rw [ready finished]
  rfl

/-- A separate selected EOF for the consumed full body advances the
writer and clears the response stream. -/
theorem endOutput (handler : σ) (config : Std.Http.Config)
    (stream : Connection.ConnectionState.respStream st = some r.body)
    (closed : Body.isClosed r.body s = ⟨.pure (.ok true), t⟩) :
    ∃ after, Connection.handleRecvEvent handler config (Connection.Recv.responseBody none) st s =
      ⟨.pure (.ok (after, false)), t⟩ ∧ machineOf after = (machineOf st).userClosedBody ∧
      Connection.ConnectionState.respStream after = none := by
  unfold Connection.handleRecvEvent
  rw [stream]
  dsimp only
  rw [ready closed]
  simp only [not_true_eq_false, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

/-- If the last date refresh leaves the date unchanged, the step after
the response EOF uses exactly the replayed writer state. -/
theorem finalStep (handler : σ) {after fresh : State}
    (stream : Connection.ConnectionState.respStream st = some r.body)
    (closed : Body.isClosed r.body s = ⟨.pure (.ok true), t⟩)
    (selected : Connection.handleRecvEvent handler config (Connection.Recv.responseBody none) st s =
      ⟨.pure (.ok (after, false)), t⟩)
    (flush : Connection.refreshDate config after t = .ok fresh u)
    (stable : (machineOf fresh).date = (machineOf st).userClosedBody.date) :
    (machineOf fresh).step = (machineOf st).userClosedBody.step ∧
    Connection.ConnectionState.respStream fresh = none := by
  obtain ⟨_, reached, machine, cleared⟩ := endOutput handler config stream closed
  rw [selected] at reached
  cases reached
  obtain ⟨changed, retained, _⟩ := refreshed flush
  rw [machine, stable] at changed
  exact ⟨congrArg (·.step) changed, retained.trans cleared⟩

/-- Assume the loop selects the callback’s full response.
The two date observations are distinct. Replay begins with the machine
dated before applying the head and uses the second date at the write. -/
theorem responseFrame (handler : σ) {fresh : State} {w : World}
    {frame : ByteArray} {next : Machine}
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : Connection.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t =
      ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), u⟩)
    (chunk : Body.tryRecv r.body u =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), v⟩)
    (flush : Connection.refreshDate config (drainedState dated r) v = .ok fresh w)
    (frameOk : emit (machineOf dated) r (machineOf fresh).date = some (frame, next)) :
    Connection.handleRecvEvent handler config (Connection.Recv.response (.ok r)) st s =
      ⟨.pure (.ok (drainedState dated r, false)), v⟩ ∧
    machineOf dated = { machineOf st with date := (machineOf dated).date } ∧
    Connection.ConnectionState.handler fresh = Connection.HandlerState.idle ∧
    Connection.ConnectionState.response fresh = Connection.ConnectionState.response st ∧
    Connection.ConnectionState.respStream fresh = some r.body ∧
    (machineOf fresh).step.2.events = #[.closeBody] ∧
    (machineOf (stepped fresh)).userClosedBody.step.2.events = #[.next] ∧
    frame = (machineOf fresh).step.2.output.toByteArray ++
      (machineOf (stepped fresh)).userClosedBody.step.2.output.toByteArray ∧
    next = (machineOf (stepped fresh)).userClosedBody.step.1 := by
  obtain ⟨initial, _, idleHandler, same⟩ := refreshed date
  obtain ⟨changed, stream, idle', same'⟩ := refreshed flush
  let first := (machineOf fresh).step
  let last := first.1.userClosedBody.step
  have output : (do
      guard (!(Std.Http.Body.Full.data r.body).isEmpty)
      guard (!(sent (machineOf dated) r).writer.omitBody)
      let [.closeBody] := first.2.events.toList | none
      let [.next] := last.2.events.toList | none
      return (first.2.output.toByteArray ++ last.2.output.toByteArray, last.1)) =
        some (frame, next) := by
    let A := (({sent (machineOf dated) r with date := (machineOf fresh).date} : Machine).sendData
      #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)])
    have transition : machineOf fresh = A := changed
    unfold last first
    rw [transition]
    exact frameOk
  cases valid : (Std.Http.Body.Full.data r.body).isEmpty <;> rw [valid] at output
  case true => contradiction
  cases omitted : (sent (machineOf dated) r).writer.omitBody <;> rw [omitted] at output
  case true => contradiction
  simp only [Bool.not_false, guard, pure_bind, ↓reduceIte] at output
  split at output
  case h_2 => contradiction
  rename_i headStep
  split at output
  case h_2 => contradiction
  rename_i tailStep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj output)
  exact ⟨responseEvent handler live final date size omitted chunk, initial, idle'.trans idleHandler,
    same'.trans same, stream, Array.toList_inj.mp headStep, Array.toList_inj.mp tailStep, rfl, rfl⟩

end Hydra.Web.Http.Observation.Serial
