module

public import Std.Http
import all Std.Http.Data.Body.Full
import all Std.Http.Server.Connection

/-! Public non-exposed wrappers around private `Std.Http` declarations so
that `public` theorem signatures in gateway and system law modules do not
expose private `Std.Http` constants across module interfaces. -/

namespace Hydra.Web.Http.StdHttpBridge

open Std Async Std.Http Std.Http.Protocol Std.Http.Server Std.Http.Internal

@[noinline] public def bodyData (b : Body.Full) : ByteArray :=
  Body.Full.data b

public noncomputable def ConnTimer : Type :=
  Connection.Timer

public noncomputable def ConnTimer.keepAlive (timeout : Std.Time.Millisecond.Offset) : ConnTimer :=
  Connection.Timer.keepAlive timeout

public noncomputable def ConnHandlerState (β : Type) : Type :=
  Connection.HandlerState β

public noncomputable def ConnHandlerState.idle {β : Type} : ConnHandlerState β :=
  Connection.HandlerState.idle

public noncomputable def ConnHandlerState.running {β : Type}
    (task : Task (Except IO.Error (Response β))) : ConnHandlerState β :=
  Connection.HandlerState.running task

public noncomputable def ConnHandlerState.abandoned {β : Type}
    (task : Task (Except IO.Error (Response β))) : ConnHandlerState β :=
  Connection.HandlerState.abandoned task

public noncomputable def ConnHandlerState.abandon {β : Type}
    (state : ConnHandlerState β) : ConnHandlerState β :=
  Connection.HandlerState.abandon state

public noncomputable def ConnHandlerState.isRunning {β : Type}
    (state : ConnHandlerState β) : Bool :=
  Connection.HandlerState.isRunning state

public noncomputable def ConnState (β : Type) : Type :=
  Connection.ConnectionState β

public noncomputable def ConnState.mk {β : Type}
    (machine : H1.Machine .receiving)
    (requestStream : Body.Stream)
    (timer : ConnTimer)
    (response : Std.Channel (Except IO.Error (Response β)))
    (respStream : Option β)
    (inputWanted : Option (Option Nat))
    (handler : ConnHandlerState β)
    (pendingHead : Option Request.Head)
    (dateSecond : Option Int)
    (requestEnded : Bool) : ConnState β :=
  Connection.ConnectionState.mk machine requestStream timer response respStream
    inputWanted handler pendingHead dateSecond requestEnded

public noncomputable def ConnState.machine {β : Type} (s : ConnState β) : H1.Machine .receiving :=
  Connection.ConnectionState.machine s

public noncomputable def ConnState.requestStream {β : Type} (s : ConnState β) : Body.Stream :=
  Connection.ConnectionState.requestStream s

public noncomputable def ConnState.timer {β : Type} (s : ConnState β) : ConnTimer :=
  Connection.ConnectionState.timer s

public noncomputable def ConnState.response {β : Type}
    (s : ConnState β) : Std.Channel (Except IO.Error (Response β)) :=
  Connection.ConnectionState.response s

public noncomputable def ConnState.respStream {β : Type} (s : ConnState β) : Option β :=
  Connection.ConnectionState.respStream s

public noncomputable def ConnState.inputWanted {β : Type} (s : ConnState β) : Option (Option Nat) :=
  Connection.ConnectionState.inputWanted s

public noncomputable def ConnState.handler {β : Type} (s : ConnState β) : ConnHandlerState β :=
  Connection.ConnectionState.handler s

public noncomputable def ConnState.pendingHead {β : Type} (s : ConnState β) : Option Request.Head :=
  Connection.ConnectionState.pendingHead s

public noncomputable def ConnState.dateSecond {β : Type} (s : ConnState β) : Option Int :=
  Connection.ConnectionState.dateSecond s

public noncomputable def ConnState.requestEnded {β : Type} (s : ConnState β) : Bool :=
  Connection.ConnectionState.requestEnded s

public noncomputable def ConnPollSources (α β : Type) : Type :=
  Connection.PollSources α β

public noncomputable def ConnPollSources.mk {α β : Type}
    (socket : Option α)
    (timer : Option ConnTimer)
    (expect : Option Nat)
    (response : Option (Std.Channel (Except IO.Error (Response β))))
    (responseBody : Option β)
    (requestBody : Option Body.Stream)
    (connectionContext : CancellationContext) : ConnPollSources α β :=
  Connection.PollSources.mk socket timer expect response responseBody requestBody connectionContext

public noncomputable def ConnRecv (β : Type) : Type :=
  Connection.Recv β

public noncomputable def ConnRecv.responseBody {β : Type} (chunk : Option Chunk) : ConnRecv β :=
  Connection.Recv.responseBody chunk

public noncomputable def ConnRecv.response {β : Type}
    (res : Except IO.Error (Response β)) : ConnRecv β :=
  Connection.Recv.response res

public noncomputable def ConnRecv.timeout {β : Type} : ConnRecv β :=
  Connection.Recv.timeout

public noncomputable def ConnRecv.shutdown {β : Type} : ConnRecv β :=
  Connection.Recv.shutdown

public noncomputable def ConnRecv.close {β : Type} : ConnRecv β :=
  Connection.Recv.close

public noncomputable def processH1Events {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config) (ctx : CancellationContext)
    (events : Array (H1.Event .receiving)) (state : ConnState β) : Async (ConnState β) :=
  Connection.processH1Events handler config ctx events state

public noncomputable def dispatchPendingRequest {σ : Type} [Handler σ]
    (handler : σ) (extensions : Extensions) (ctx : CancellationContext)
    (state : ConnState (Handler.ResponseBody σ)) : Async (ConnState (Handler.ResponseBody σ)) :=
  Connection.dispatchPendingRequest handler extensions ctx state

public noncomputable def connectionHandle {α σ : Type} [Transport α] [Handler σ]
    (connection : Connection α) (config : Std.Http.Config) (ctx : CancellationContext)
    (handler : σ) : Async Unit :=
  Connection.handle connection config ctx handler

public noncomputable def refreshDate {β : Type}
    (config : Std.Http.Config) (state : ConnState β) : IO (ConnState β) :=
  Connection.refreshDate config state

public noncomputable def needsWrittenOutput (event : H1.Event .receiving) : Bool :=
  Connection.needsWrittenOutput event

public noncomputable def reportWriteFailure {σ α : Type} [Handler σ]
    (handler : σ) (outbox : Outbox α) : Async Unit :=
  Connection.reportWriteFailure handler outbox

public noncomputable def reportFailure {σ : Type} [Handler σ]
    (handler : σ) (err : IO.Error) : Async Unit :=
  Connection.reportFailure handler err

public noncomputable def pollNextEvent {α σ β : Type} [Transport α] [Handler σ] [Body β]
    (config : Std.Http.Config) (handler : σ) (sources : ConnPollSources α β) : Async (ConnRecv β) :=
  Connection.pollNextEvent config handler sources

public noncomputable def buildPollSources {α β : Type} [Transport α]
    (socket : α) (ctx : CancellationContext) (state : ConnState β)
    (wanted : Option (Option Nat)) (limit : Nat) : Async (ConnPollSources α β) :=
  Connection.buildPollSources socket ctx state wanted limit

public noncomputable def endRequestStream {β : Type}
    (state : ConnState β) (reason : String) : Async Unit :=
  Connection.endRequestStream state reason

public noncomputable def handleRecvEvent {σ β : Type} [Handler σ] [Body β]
    (handler : σ) (config : Std.Http.Config) (event : ConnRecv β)
    (state : ConnState β) : Async (ConnState β × Bool) :=
  Connection.handleRecvEvent handler config event state

public noncomputable def applyResponse {β : Type} [Body β]
    (machine : H1.Machine .receiving) (response : Response β) :
    Async (H1.Machine .receiving × Option β) :=
  Connection.applyResponse machine response

public noncomputable def tryDrainBody {β : Type} [Body β]
    (machine : H1.Machine .receiving) (body : β) :
    Async (H1.Machine .receiving × Option β) :=
  Connection.tryDrainBody machine body

end Hydra.Web.Http.StdHttpBridge
