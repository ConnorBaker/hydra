module

public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.Upload.Response
public import HydraPlacementRpc.Grpc.Upload.Lifetime

/-! Read the acknowledged result of a positional upload. The trace witnesses
are logical only. The client retains the request lookup and accumulated selections, not the trace.
The call supplied by the adapter owns deadlines and transport errors. -/

open Hydra.Transport.Grpc (CallError)

public section

namespace Hydra.Scheduler.Grpc.Upload.Read

open hydra_scheduler_v1 (UploadAck UploadOutputPage UploadPosition)
open Hydra.Transport.Proto.ProtoSchema (denseKinds)

/-- One unary call at the configured endpoint. -/
abbrev Call := String → ByteArray → IO (Except CallError ByteArray)

/-- Decode the returned range and leave its selection payload untouched
until the range has been checked against the caller's cursor. -/
def decode (payload : ByteArray) : Except String (UploadAck × ByteArray) := do
  Grpc.checkFields payload (denseKinds UploadOutputPage.schema)
  let page ← UploadOutputPage.decode payload
  Grpc.checkFields page.range (denseKinds UploadAck.schema)
  let range ← UploadAck.decode page.range
  return (range, page.selected)

/-- Shared caller configuration threaded through positional upload and read steps. -/
structure UploadEnv where
  call : Call
  limits : Hydra.Scheduler.Envelope.Limits := .default
  token : String := ""
  snapshot : Snapshot

/-- Shared upload/read monad over `UploadEnv` and `CallError`. -/
abbrev UploadM := ReaderT UploadEnv (ExceptT CallError IO)

/-- Generic specification of a contiguous, offset-tracked paged unary exchange.
Unifies input page sending (`InItem`) and output page assembly (`OutItem`) over
a common `call` / `ack` envelope. -/
structure PagedUnaryExchange (Item Acc : Type) where
  /-- Method name used for each page exchange. -/
  method : String
  /-- Build the wire request for a page starting at `offset`. -/
  encodePage : Nat → Item → ByteArray
  /-- Validate the reply bytes and advance the accumulator. -/
  acceptPage : Nat → Acc → ByteArray → Except CallError Acc

def callMethod (method : String) (bytes : ByteArray) : UploadM ByteArray := fun env =>
  ExceptT.mk (env.call method bytes)

/-- Execute one step of a `PagedUnaryExchange`, advancing from `offset` and
returning the updated accumulator. -/
def PagedUnaryExchange.step {Item Acc : Type} (ex : PagedUnaryExchange Item Acc)
    (offset : Nat) (item : Item) (acc : Acc) : UploadM Acc := do
  let payload ← callMethod ex.method (ex.encodePage offset item)
  MonadExcept.ofExcept (ex.acceptPage offset acc payload)

def done (snapshot : Snapshot) (extent : Nat) (selected : Response.Rows) :
    UploadM Snapshot.Plan := fun _ =>
  ExceptT.mk (pure ((Response.complete snapshot extent selected).mapError CallError.invalidReply))

def loop (requests : Array.KeyLookup String Snapshot.Request) (extent : Nat)
    (selected : Response.Rows) : Nat → UploadM Snapshot.Plan
  | 0 => fun env => done env.snapshot extent selected env
  | fuel + 1 => fun env =>
    if selected.size = extent then done env.snapshot extent selected env
    else (do
      let request : UploadPosition := ⟨env.token, toString selected.size⟩
      let payload ← callMethod "Read" request.encode
      let (range, bytes) ← MonadExcept.ofExcept ((decode payload).mapError CallError.invalidReply)
      let next ← MonadExcept.ofExcept
        ((Response.push env.token env.snapshot extent selected range
          (fun _ => Grpc.decodePage env.snapshot extent requests bytes)).mapError CallError.invalidReply)
      loop requests extent next fuel) env

/-- Read at most one page per declared selection, starting from zero. -/
def readPlan (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat) :
    IO (Except CallError Snapshot.Plan) :=
  (loop (snapshot.requestLookup extent) extent #[] extent { call, token, snapshot }).run

end Hydra.Scheduler.Grpc.Upload.Read

/-! From the server's retained encoding to the caller's observation. The
caller checks the count on every Read. An empty result has no such evidence.
The generation and successful codec assumptions are explicit. -/

@[expose] public section

namespace Hydra.Scheduler.Grpc.Upload.Delivery

/-- Encode each selection as the repeated field retained by the server. -/
def encodeRows (plan : Snapshot.Plan) : Array ByteArray :=
  plan.selected.map fun selection =>
    Proto.Wire.encodeBytes ByteArray.empty 1 (Grpc.encodeSelection selection)

def gather (rows : Array ByteArray) (overhead limit offset : Nat)
    (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | fuel + 1 =>
    if h : offset < rows.size then
      let row := rows[offset]
      if overhead + Grpc.fieldBytes 2 (acc.size + row.size) > limit then acc
      else gather rows overhead limit (offset + 1) (acc ++ row) fuel
    else acc

/-- The server packs complete rows up to the caller's reply envelope. -/
def pack (rows : Array ByteArray) (offset overhead limit : Nat) : ByteArray :=
  gather rows overhead limit offset ByteArray.empty (rows.size - offset)

end Hydra.Scheduler.Grpc.Upload.Delivery
