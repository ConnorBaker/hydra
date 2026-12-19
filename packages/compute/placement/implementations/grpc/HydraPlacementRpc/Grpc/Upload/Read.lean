module

public import HydraPlacementRpc.Grpc
public import HydraPlacementRpc.Grpc.Upload.Response

/-! Read the acknowledged result of a positional upload. The trace witnesses
are logical only. The running client keeps just its accumulated selections.
The call supplied by the adapter owns deadlines and transport errors. -/

public section

namespace Hydra.Scheduler.Grpc.Upload.Read

open hydra_scheduler_v1 (UploadAck UploadOutputPage UploadPosition)
open Proto.Wire (WireType)

/-- One unary call at the configured endpoint. -/
abbrev Call := String → ByteArray → IO (Except PlanError ByteArray)

private def text : WireType × Bool := (.lengthDelimited, true)
private def nested : WireType × Bool := (.lengthDelimited, false)

/-- Decode the returned range and leave its selection payload untouched
until the range has been checked against the caller's cursor. -/
def decode (payload : ByteArray) : Except String (UploadAck × ByteArray) := do
  Grpc.checkFields payload #[nested, nested]
  let page ← UploadOutputPage.decode payload
  Grpc.checkFields page.range #[text, text, text, text]
  let range ← UploadAck.decode page.range
  return (range, page.selected)

/-- Shared caller configuration threaded through positional upload and read steps. -/
structure UploadEnv where
  call : Call
  limits : Hydra.Scheduler.Envelope.Limits := .default
  token : String := ""
  snapshot : Snapshot

/-- Shared upload/read monad over `UploadEnv` and `PlanError`. -/
abbrev UploadM := ReaderT UploadEnv (ExceptT PlanError IO)

def callMethod (method : String) (bytes : ByteArray) : UploadM ByteArray := fun env =>
  ExceptT.mk (env.call method bytes)

def done (snapshot : Snapshot) (extent : Nat) (selected : Response.Rows) :
    UploadM Snapshot.Plan := fun _ =>
  ExceptT.mk (pure ((Response.complete snapshot extent selected).mapError PlanError.invalidReply))

def loop (extent : Nat) (selected : Response.Rows) : Nat → UploadM Snapshot.Plan
  | 0 => fun env => done env.snapshot extent selected env
  | fuel + 1 => fun env =>
    if selected.size = extent then done env.snapshot extent selected env
    else (do
      let request : UploadPosition := ⟨env.token, toString selected.size⟩
      let payload ← callMethod "Read" request.encode
      let (range, bytes) ← MonadExcept.ofExcept ((decode payload).mapError PlanError.invalidReply)
      let next ← MonadExcept.ofExcept
        ((Response.push env.token env.snapshot extent selected range
          (fun _ => Grpc.decodeSelectionBatch env.snapshot bytes)).mapError PlanError.invalidReply)
      loop extent next fuel) env

/-- Read at most one page per declared selection, starting from zero. -/
def readPlan (call : Call) (token : String) (snapshot : Snapshot) (extent : Nat) :
    IO (Except PlanError Snapshot.Plan) :=
  (loop extent #[] extent { call, token, snapshot }).run

end Hydra.Scheduler.Grpc.Upload.Read
