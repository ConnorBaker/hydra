module

public import HydraWebGatewayLaws.Http.Connection
public import HydraWebGatewayLaws.Http.StdHttpBridge
import HydraFoundationProof.WP
import all HydraWebGatewayLaws.Http.Connection
import all HydraWebGatewayLaws.Http.Historical
import all HydraWebGatewayLaws.Http.StdHttpBridge
import all Std.Async.Basic
import all Std.Http.Data.Body.Full
import all Std.Http.Protocol.H1
import all Std.Http.Server.Connection

/-! A selected gateway reply at the HTTP/1 connection loop. Model the
installed response event separately from successful transport delivery. -/

namespace Hydra.Web.Http.Observation.Serial

open Std Async Std.Http Std.Http.Protocol Std.Http.Server

local notation "World" => ST.Internal.Void IO.RealWorld
local notation "State" => StdHttpBridge.ConnState Body.Full

variable {s t u v : World} {r : Response Body.Full} {m : Machine}

private theorem baseAsync_pure_eq {α : Type} (a : α) (s : World) :
    BaseAsync.pure a s = ⟨.pure a, s⟩ := by
  unfold BaseAsync.pure
  exact Hydra.WP.BaseIO.pure_eq _ s

private theorem easync_pure_eq {α : Type} (a : α) (s : World) :
    (pure a : Async α) s = ⟨.pure (.ok a), s⟩ :=
  baseAsync_pure_eq _ s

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

private theorem ready {α β : Type} {action : Async α} {x : α}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : α → Async β) :
    (action >>= f) s = f x t := by
  change EAsync.bind action f s = _
  unfold EAsync.bind BaseAsync.mk
  exact bindBase done _

private theorem guarded {α : Type} {action : Async α} {x : α}
    (done : action s = ⟨.pure (.ok x), t⟩) (f : IO.Error → Async α) :
    (tryCatch action f) s = ⟨.pure (.ok x), t⟩ := by
  change BaseAsync.bind _ _ .default false s = _
  rw [bindBase done]
  exact baseAsync_pure_eq _ _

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
  exact easync_pure_eq _ t

private theorem drained
    (chunk : Body.tryRecv r.body s =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), t⟩) :
    Connection.tryDrainBody m r.body s =
      ⟨.pure (.ok (m.sendData #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body)), t⟩ := by
  unfold Connection.tryDrainBody
  rw [ready chunk]
  exact easync_pure_eq _ t

variable {σ : Type} [Handler σ] {handler : σ} {config : Std.Http.Config}
  {st dated : State}

local notation "machineOf" => StdHttpBridge.ConnState.machine

/-- While a bodyless request awaits its task, polling retains the response
channel without reading another request. Cancellation remains possible. -/
public theorem waiting {α : Type} [Transport α] (socket : α) (ctx : CancellationContext)
    (wanted : Option (Option Nat)) (limit : Nat) {task : Task (Except IO.Error (Response Body.Full))}
    (running : StdHttpBridge.ConnState.handler st = StdHttpBridge.ConnHandlerState.running task)
    (bodyless : (machineOf st).canPullBody = false)
    (empty : StdHttpBridge.ConnState.respStream st = none)
    (unsent : (machineOf st).writer.sentMessage = false) :
    StdHttpBridge.buildPollSources socket ctx st wanted limit s =
      ⟨.pure (.ok (StdHttpBridge.ConnPollSources.mk none none wanted.join
        (some (StdHttpBridge.ConnState.response st)) none none ctx)), s⟩ := by
  unfold StdHttpBridge.ConnState at st
  unfold StdHttpBridge.ConnState.handler StdHttpBridge.ConnHandlerState.running at running
  unfold StdHttpBridge.ConnState.machine at bodyless unsent
  unfold StdHttpBridge.ConnState.respStream at empty
  unfold StdHttpBridge.buildPollSources Connection.buildPollSources
  rw [ite_eq_right (by simp [bodyless]), ready (x := false) (t := s) (easync_pure_eq false s)]
  simp only [bodyless, running, empty, unsent, Connection.HandlerState.isRunning,
    Bool.false_eq_true, ↓reduceIte, and_false, false_and, or_false,
    Option.isSome_none, Bool.not_true]
  rw [ready (x := false) (t := s) (easync_pure_eq false s),
    ready (x := none) (t := s) (easync_pure_eq none s)]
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
        catch e =>
          StdHttpBridge.reportFailure handler e
          pure StdHttpBridge.ConnRecv.close) := by
  rfl

/-- The handler is idle before the selected final response is applied. -/
public noncomputable def idle (st : State) : State :=
  StdHttpBridge.ConnState.mk (machineOf st) (StdHttpBridge.ConnState.requestStream st)
    (StdHttpBridge.ConnState.timer st) (StdHttpBridge.ConnState.response st)
    (StdHttpBridge.ConnState.respStream st) (StdHttpBridge.ConnState.inputWanted st)
    StdHttpBridge.ConnHandlerState.idle (StdHttpBridge.ConnState.pendingHead st)
    (StdHttpBridge.ConnState.dateSecond st) (StdHttpBridge.ConnState.requestEnded st)

/-- State after applying the response head and draining its first chunk. -/
public noncomputable def drainedState (st : State) (r : Response Body.Full) : State :=
  StdHttpBridge.ConnState.mk
    ((sent (machineOf st) r).sendData #[Chunk.ofByteArray (StdHttpBridge.bodyData r.body)])
    (StdHttpBridge.ConnState.requestStream st) (StdHttpBridge.ConnState.timer st)
    (StdHttpBridge.ConnState.response st) (some r.body) (StdHttpBridge.ConnState.inputWanted st)
    (StdHttpBridge.ConnState.handler st) (StdHttpBridge.ConnState.pendingHead st)
    (StdHttpBridge.ConnState.dateSecond st) (StdHttpBridge.ConnState.requestEnded st)

private theorem lifted {α : Type} {action : IO α} {x : α}
    (done : action s = .ok x t) :
    (liftM action : Async α) s = ⟨.pure (.ok x), t⟩ := by
  have hlift : (liftM action : Async α) = EAsync.lift action := rfl
  unfold EAsync.lift BaseAsync.lift at hlift
  change (action.toBaseIO >>= (pure ∘ pure : _ → BaseIO _)) s = _
  rw [Hydra.WP.BaseIO.bind_eq, Hydra.WP.EIO.toBaseIO_eq_ok.mpr done]
  exact Hydra.WP.BaseIO.pure_eq _ _

private theorem responseEvent (handler : σ)
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : StdHttpBridge.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t =
      ⟨.pure (.ok (some (.fixed (Std.Http.Body.Full.data r.body).size))), u⟩)
    (body : (sent (machineOf dated) r).writer.omitBody = false)
    (chunk : Body.tryRecv r.body u =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (Std.Http.Body.Full.data r.body))))), v⟩) :
    StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.response (.ok r)) st s =
      ⟨.pure (.ok (drainedState dated r, false)), v⟩ := by
  unfold StdHttpBridge.ConnState at st dated
  unfold StdHttpBridge.ConnState.machine at live
  unfold StdHttpBridge.ConnRecv.response
  unfold StdHttpBridge.handleRecvEvent Connection.handleRecvEvent
  simp only [live, final, Bool.false_eq_true, ↓reduceIte]
  unfold idle at date
  unfold StdHttpBridge.refreshDate StdHttpBridge.ConnState.mk StdHttpBridge.ConnState.machine
    StdHttpBridge.ConnState.requestStream StdHttpBridge.ConnState.timer StdHttpBridge.ConnState.response
    StdHttpBridge.ConnState.respStream StdHttpBridge.ConnState.inputWanted StdHttpBridge.ConnHandlerState.idle
    StdHttpBridge.ConnState.pendingHead StdHttpBridge.ConnState.dateSecond StdHttpBridge.ConnState.requestEnded at date
  unfold StdHttpBridge.ConnState.machine at body
  rw [ready (lifted date), ready (headApplied size body)]
  dsimp only
  rw [ready (guarded (x := ((sent (Connection.ConnectionState.machine dated) r).sendData
    #[Chunk.ofByteArray (Std.Http.Body.Full.data r.body)], some r.body, false)) (t := v) ?_ _)]
  · exact easync_pure_eq _ v
  rw [ready (drained chunk)]
  exact easync_pure_eq _ v

private theorem refreshed {fresh : State}
    (date : StdHttpBridge.refreshDate config st s = .ok fresh t) :
    machineOf fresh = { machineOf st with date := (machineOf fresh).date } ∧
    StdHttpBridge.ConnState.respStream fresh = StdHttpBridge.ConnState.respStream st ∧
    StdHttpBridge.ConnState.handler fresh = StdHttpBridge.ConnState.handler st ∧
    StdHttpBridge.ConnState.response fresh = StdHttpBridge.ConnState.response st := by
  unfold StdHttpBridge.ConnState at st fresh
  unfold StdHttpBridge.refreshDate Connection.refreshDate at date
  split at date
  · open Hydra.WP Std.WP in
    set_option experimental.vcgen true in
    apply Triple.of_ok date; vcgen <;> (subst_vars; rfl)
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : World}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in
    set_option experimental.vcgen true in
    apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨_, _, _, rest⟩ := step date
  dsimp only at rest
  split at rest <;>
    (open Hydra.WP Std.WP in set_option experimental.vcgen true in
      apply Triple.of_ok rest; vcgen <;> (subst_vars; rfl))

/-- Ordinary connection state immediately after a protocol step. -/
public noncomputable def stepped (st : State) : State :=
  StdHttpBridge.ConnState.mk (machineOf st).step.1
    (StdHttpBridge.ConnState.requestStream st) (StdHttpBridge.ConnState.timer st)
    (StdHttpBridge.ConnState.response st) (StdHttpBridge.ConnState.respStream st)
    (StdHttpBridge.ConnState.inputWanted st) (StdHttpBridge.ConnState.handler st)
    (StdHttpBridge.ConnState.pendingHead st) (StdHttpBridge.ConnState.dateSecond st)
    (StdHttpBridge.ConnState.requestEnded st)

/-- The closeBody event ends request input. The selected response stream
is retained until its own EOF event. -/
public theorem endInput (handler : σ) (config : Std.Http.Config) (ctx : CancellationContext)
    (finished : StdHttpBridge.endRequestStream st
      "the request body was discarded after the response was written" s = ⟨.pure (.ok ()), t⟩) :
    ∃ after, StdHttpBridge.processH1Events handler config ctx #[.closeBody] st s =
      ⟨.pure (.ok after), t⟩ ∧ machineOf after = machineOf st ∧
      StdHttpBridge.ConnState.requestEnded after = true ∧
      StdHttpBridge.ConnState.respStream after = StdHttpBridge.ConnState.respStream st := by
  unfold StdHttpBridge.ConnState at st
  unfold StdHttpBridge.endRequestStream at finished
  unfold StdHttpBridge.processH1Events Connection.processH1Events
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  let ended : Connection.ConnectionState Body.Full := Connection.ConnectionState.mk
    (Connection.ConnectionState.machine st) (Connection.ConnectionState.requestStream st)
    (Connection.ConnectionState.timer st) (Connection.ConnectionState.response st)
    (Connection.ConnectionState.respStream st) (Connection.ConnectionState.inputWanted st)
    (Connection.ConnectionState.handler st) (Connection.ConnectionState.pendingHead st)
    (Connection.ConnectionState.dateSecond st) true
  refine ⟨ended, ?_, rfl, rfl, rfl⟩
  rw [ready (x := ended) (t := t) ?_]
  · exact easync_pure_eq _ t
  rw [ready (x := ForInStep.yield ended) (t := t) ?_]
  · exact easync_pure_eq _ t
  rw [ready finished]
  exact easync_pure_eq _ t

/-- A separate selected EOF for the consumed full body advances the
writer and clears the response stream. -/
public theorem endOutput (handler : σ) (config : Std.Http.Config)
    (stream : StdHttpBridge.ConnState.respStream st = some r.body)
    (closed : Body.isClosed r.body s = ⟨.pure (.ok true), t⟩) :
    ∃ after, StdHttpBridge.handleRecvEvent handler config (StdHttpBridge.ConnRecv.responseBody none) st s =
      ⟨.pure (.ok (after, false)), t⟩ ∧ machineOf after = (machineOf st).userClosedBody ∧
      StdHttpBridge.ConnState.respStream after = none := by
  unfold StdHttpBridge.ConnState at st
  unfold StdHttpBridge.ConnState.respStream at stream
  unfold StdHttpBridge.ConnRecv.responseBody
  unfold StdHttpBridge.handleRecvEvent Connection.handleRecvEvent
  rw [stream]
  dsimp only
  rw [ready closed]
  simp only [not_true_eq_false, ↓reduceIte]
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
    (machineOf fresh).step = (machineOf st).userClosedBody.step ∧
    StdHttpBridge.ConnState.respStream fresh = none := by
  obtain ⟨_, reached, machine, cleared⟩ := endOutput handler config stream closed
  rw [selected] at reached
  cases reached
  obtain ⟨changed, retained, _⟩ := refreshed flush
  unfold StdHttpBridge.ConnState.machine at machine stable changed
  rw [machine, stable] at changed
  exact ⟨congrArg (·.step) changed, retained.trans cleared⟩

/-- Assume the loop selects the callback’s full response.
The two date observations are distinct. Replay begins with the machine
dated before applying the head and uses the second date at the write. -/
public theorem responseFrame (handler : σ) {fresh : State} {w : World}
    {frame : ByteArray} {next : Machine}
    (live : (machineOf st).failed = false) (final : r.line.status.isInformational = false)
    (date : StdHttpBridge.refreshDate config (idle st) s = .ok dated t)
    (size : Body.getKnownSize r.body t =
      ⟨.pure (.ok (some (.fixed (StdHttpBridge.bodyData r.body).size))), u⟩)
    (chunk : Body.tryRecv r.body u =
      ⟨.pure (.ok (some (some (Chunk.ofByteArray (StdHttpBridge.bodyData r.body))))), v⟩)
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
    have transition : machineOf fresh = A := by
      unfold StdHttpBridge.ConnState.machine drainedState StdHttpBridge.ConnState.mk
        StdHttpBridge.bodyData at changed
      unfold StdHttpBridge.ConnState.machine
      exact changed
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
