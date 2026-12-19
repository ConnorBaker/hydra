module

public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationRpc.Grpc.Start.Client
public import HydraEvaluationNixCache.Profiles

/-! Install Start and Prelaunch at the configured evaluator. Callers that
only submit work can import `HydraEvaluationRpc.Grpc.Start.Client`. -/

public section

namespace Hydra.Evaluator.Grpc.Start

open Hydra.Evaluator.Profiles (Admission Request Service)

private def beginReply (worker : Service) (request : Request) (expectedBinding operation : Option ByteArray)
    (encode : Admission → ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  match ← (worker.start request expectedBinding operation).toBaseIO with
  | .ok (.ok observed) => return (encode observed, .ok)
  | .ok (.error .unknownProfile) =>
    return (ByteArray.empty, { code := .notFound, message := "unknown evaluation profile" })
  | .ok (.error .bindingMismatch) =>
    let status : _root_.Grpc.Status := {
      code := .failedPrecondition
      message := "expected evaluation binding differs from the configured profile"
    }
    return (ByteArray.empty, status)
  | .ok (.error .invalidOperation) =>
    return (ByteArray.empty, .invalidArgument "invalid evaluation operation")
  | .ok (.error .bindingConflict) =>
    let status : _root_.Grpc.Status := {
      code := .failedPrecondition
      message := "attempt is bound to another evaluation operation or profile configuration"
    }
    return (ByteArray.empty, status)
  | .error _ => return (ByteArray.empty, .unavailable "evaluation begin could not be confirmed")

/-- Apply one Start payload to the configured service. -/
def Legacy.handleOne (worker : Service) (bytes : ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  let .ok (request, expectedBinding, operation) := Legacy.decodeRequest bytes
    | return (ByteArray.empty, .invalidArgument "invalid evaluation start request")
  -- A key-only Start places no bound on the configured profile. Refuse
  -- bindings that cannot fit even an empty unsealed page. Report ranges
  -- repeat the source and have a smaller metadata budget.
  if expectedBinding.isNone then
    if let .ok (some binding) := worker.profileBinding? request.profile then
      if maxPageBytes < PageWire.sourcePageBytes request.attempt 0 binding.size then
        return (ByteArray.empty, .resourceExhausted "evaluation binding exceeds the page budget")
  beginReply worker request expectedBinding operation (fun answer => Legacy.encodeReply request answer operation)

/-- Legacy Start accepts exactly one request before invoking the service. -/
def Legacy.handle (worker : Service) (frames : Array ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  let #[bytes] := frames
    | return (ByteArray.empty, .invalidArgument "expected one evaluator request")
  Legacy.handleOne worker bytes

private def registerStart (server : _root_.Grpc.Server) (worker : Service) : _root_.Grpc.Server :=
  server.registerClientStream Wire.serviceName Wire.methodName (Legacy.handle worker)

/-- Check the submitted identity and current profile before a journal mutation. -/
def handleMutation (worker : Service) (authority : String)
    (decode : ByteArray → Except String (String × Prelaunch.Request))
    (apply : Prelaunch.Request → IO (ByteArray × _root_.Grpc.Status))
    (frames : Array ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  -- The pinned unary handler discards all but the first request frame.
  -- Check the entire half-closed request before touching the journal.
  let #[bytes] := frames
    | return (ByteArray.empty, .invalidArgument "expected one evaluator request")
  unless bytes.size ≤ Wire.maxAuthorityRequestBytes do
    return (ByteArray.empty, .resourceExhausted "oversized evaluator request")
  let .ok (expected, request) := decode bytes
    | return (ByteArray.empty, .invalidArgument "invalid evaluator request")
  unless validAuthority expected && request.validate.isOk do
    return (ByteArray.empty, .invalidArgument "invalid evaluator identity")
  unless expected == authority do
    return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator authority" })
  let .ok (some binding) := worker.profileBinding? request.profile
    | return (ByteArray.empty, { code := .notFound, message := "unknown evaluation profile" })
  unless binding == request.profileBinding do
    return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator profile binding" })
  apply request

/-- The callback registered for StartAtAuthority. -/
def Authority.handle (worker : Service) (id : JournalAuthority.Id) :=
  handleMutation worker id.val Authority.decodeRequest fun request =>
    beginReply worker ⟨request.attempt, request.profile⟩ (some request.profileBinding) (some request.operation)
      (Authority.encodeReply id.val request)

/-- Install exactly one Start policy. A provisioned authority requires the
authority-qualified method for every start and serves Prelaunch at the same
journal. Keep its original profiles available and restrict the listener to
trusted controllers. An ordinary listener serves only the legacy Start. -/
def register (server : _root_.Grpc.Server) (worker : Service)
    (prelaunch : Option (JournalAuthority.Id × Journal.Prelaunch ByteArray ByteArray) := none) : _root_.Grpc.Server :=
  -- The library dispatches to the first matching registration.
  let server := { server with methods := server.methods.filter fun entry =>
    entry.service != Wire.serviceName || ![Wire.methodName, Wire.authorityMethod, Wire.prelaunchMethod].contains entry.method }
  match prelaunch with
  | none => registerStart server worker
  | some (id, decideUnused) =>
    let authority := id.val
    let server := server.registerClientStream Wire.serviceName Wire.authorityMethod (Authority.handle worker id)
    server.registerClientStream Wire.serviceName Wire.prelaunchMethod <|
      handleMutation worker authority Wire.decodePrelaunch fun request => do
        match ← (Prelaunch.apply decideUnused request).toBaseIO with
        | .ok result => return (Wire.encodePrelaunchReply authority request result, .ok)
        | .error _ => return (ByteArray.empty, .unavailable "prelaunch decision could not be confirmed")

/-- Serve the evaluator through this handler to check raw framing before
the library decodes requests. Each Start or Prelaunch mutation accepts
one uncompressed message.
Other methods retain their own framing and compression policies. -/
def handlerFor (server : _root_.Grpc.Server) : H2.StreamHandler :=
  let path := _root_.Grpc.Metadata.path Wire.serviceName Wire.prelaunchMethod
  let startPath := _root_.Grpc.Metadata.path Wire.serviceName Wire.authorityMethod
  let legacy := _root_.Grpc.Metadata.path Wire.serviceName Wire.methodName
  let handler : H2.StreamHandler := server.handlerFor
  let checked := Hydra.Transport.Grpc.limitUnaryRequest Wire.maxAuthorityRequestBytes fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless (Bytes.BE.readU32 frame 1).any (fun n => n.toNat + 5 == data.size) && frame.get! 0 == 0 do
        let status := _root_.Grpc.Status.invalidArgument "expected one uncompressed evaluator request"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    handler stream headers data ended sent
  fun stream headers data ended sent => do
    let paths := headers.filterMap fun field => if field.name == path.name then some field.value else none
    if paths.contains path.value || paths.contains startPath.value || paths.contains legacy.value then
      unless paths.size == 1 do
        let status := _root_.Grpc.Status.invalidArgument "ambiguous evaluator method"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
      checked stream headers data ended sent
    else handler stream headers data ended sent

end Hydra.Evaluator.Grpc.Start
