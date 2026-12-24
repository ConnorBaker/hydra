module

public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationRpc.Grpc.Start.Client
public import HydraEvaluationNixCache.Profiles

/-! Install Start and Prelaunch at the configured evaluator. Callers that
only submit work can import `HydraEvaluationRpc.Grpc.Start.Client`. -/

public section

namespace Hydra.Evaluator.Grpc.Start

open Hydra.Evaluator.Profiles (Admission Request Service)

/-- Identity metadata bound to one evaluator listener process for safe scale-down. -/
structure ListenerContext where
  listenerInstance : String
  epoch : Option UInt64 := none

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
def Legacy.handle (worker : Service) : _root_.Grpc.Stream.ClientStreamHandler :=
  Hydra.Transport.Grpc.oneRequest (Legacy.handleOne worker)

private def withDrainFence (worker : Service) (handler : _root_.Grpc.UnaryHandler) :
    _root_.Grpc.UnaryHandler := fun bytes => do
  match ← worker.withStartSlot (handler bytes) with
  | some reply => return reply
  | none => return (ByteArray.empty, .unavailable "evaluator listener is draining")

private def registerStart (server : _root_.Grpc.Server) (worker : Service) : _root_.Grpc.Server :=
  Hydra.Transport.Grpc.registerUnary server Wire.serviceName Wire.methodName
    (withDrainFence worker (Legacy.handleOne worker))

/-- Check the submitted identity and current profile before a journal mutation. -/
def handleMutationOne (worker : Service) (authority : String)
    (decode : ByteArray → Except String (String × Prelaunch.Request))
    (apply : Prelaunch.Request → IO (ByteArray × _root_.Grpc.Status)) :
    _root_.Grpc.UnaryHandler := fun bytes => do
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

/-- Check the submitted identity and current profile before a journal mutation. -/
def handleMutation (worker : Service) (authority : String)
    (decode : ByteArray → Except String (String × Prelaunch.Request))
    (apply : Prelaunch.Request → IO (ByteArray × _root_.Grpc.Status)) :
    _root_.Grpc.Stream.ClientStreamHandler :=
  Hydra.Transport.Grpc.oneRequest (handleMutationOne worker authority decode apply)

/-- The unary callback registered for StartAtAuthority. -/
def Authority.handleOne (worker : Service) (id : JournalAuthority.Id) : _root_.Grpc.UnaryHandler :=
  handleMutationOne worker id.val Authority.decodeRequest fun request =>
    beginReply worker ⟨request.attempt, request.profile⟩ (some request.profileBinding) (some request.operation)
      (Authority.encodeReply id.val request)

/-- The callback registered for StartAtAuthority. -/
def Authority.handle (worker : Service) (id : JournalAuthority.Id) :
    _root_.Grpc.Stream.ClientStreamHandler :=
  Hydra.Transport.Grpc.oneRequest (Authority.handleOne worker id)

private def handleListenerControl (worker : Service) (authority : Option String)
    (ctx : ListenerContext) (drain : Bool) : _root_.Grpc.UnaryHandler := fun bytes => do
  unless bytes.size ≤ Wire.maxAuthorityRequestBytes do
    return (ByteArray.empty, .resourceExhausted "oversized listener control request")
  let .ok (reqAuth, reqEpoch, expectedInstance) := Wire.decodeListenerControl bytes
    | return (ByteArray.empty, .invalidArgument "invalid listener control request")
  unless reqAuth == authority do
    return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator authority" })
  unless reqEpoch == ctx.epoch do
    return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator journal epoch" })
  if let some exp := expectedInstance then
    unless exp == ctx.listenerInstance do
      return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator listener instance" })
  let obs ← if drain then worker.beginDrain else worker.inspectLifecycle
  let report : ListenerReport :=
    ⟨authority, ctx.epoch, ctx.listenerInstance, obs.draining, obs.pendingStarts, obs.activeAttempts⟩
  return (Wire.encodeListenerStatus report, .ok)

/-- Install exactly one Start policy. A provisioned authority requires the
authority-qualified method for every start and serves Prelaunch at the same
journal. Keep its original profiles available and restrict the listener to
trusted controllers. An ordinary listener serves only the legacy Start.
When `listener` is supplied, also registers `InspectListener` and `DrainListener`
bound to `(authority, epoch, listenerInstance)`. -/
def register (server : _root_.Grpc.Server) (worker : Service)
    (prelaunch : Option (JournalAuthority.Id × Journal.Prelaunch ByteArray ByteArray) := none)
    (listener : Option ListenerContext := none) : _root_.Grpc.Server :=
  -- The library dispatches to the first matching registration.
  let server := { server with methods := server.methods.filter fun entry =>
    entry.service != Wire.serviceName ||
      ![Wire.methodName, Wire.authorityMethod, Wire.prelaunchMethod,
        Wire.inspectListenerMethod, Wire.drainListenerMethod].contains entry.method }
  let server := match prelaunch with
    | none => registerStart server worker
    | some (id, decideUnused) =>
      let authority := id.val
      let server := Hydra.Transport.Grpc.registerUnary server Wire.serviceName Wire.authorityMethod
        (withDrainFence worker (Authority.handleOne worker id))
      Hydra.Transport.Grpc.registerUnary server Wire.serviceName Wire.prelaunchMethod <|
        handleMutationOne worker authority Wire.decodePrelaunch fun request => do
          match ← (Prelaunch.apply decideUnused request).toBaseIO with
          | .ok result => return (Wire.encodePrelaunchReply authority request result, .ok)
          | .error _ => return (ByteArray.empty, .unavailable "prelaunch decision could not be confirmed")
  match listener with
  | none => server
  | some ctx =>
    let authOpt := prelaunch.map (·.1.val)
    let server := Hydra.Transport.Grpc.registerUnary server Wire.serviceName Wire.inspectListenerMethod
      (handleListenerControl worker authOpt ctx false)
    Hydra.Transport.Grpc.registerUnary server Wire.serviceName Wire.drainListenerMethod
      (handleListenerControl worker authOpt ctx true)

/-- Serve the evaluator through this handler to check raw framing before
the library decodes requests. Each Start, Prelaunch, or listener control
mutation accepts one uncompressed message.
Other methods retain their own framing and compression policies. -/
def handlerFor (server : _root_.Grpc.Server) : H2.StreamHandler :=
  let path := _root_.Grpc.Metadata.path Wire.serviceName Wire.prelaunchMethod
  let startPath := _root_.Grpc.Metadata.path Wire.serviceName Wire.authorityMethod
  let legacy := _root_.Grpc.Metadata.path Wire.serviceName Wire.methodName
  let inspectPath := _root_.Grpc.Metadata.path Wire.serviceName Wire.inspectListenerMethod
  let drainPath := _root_.Grpc.Metadata.path Wire.serviceName Wire.drainListenerMethod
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
    if paths.contains path.value || paths.contains startPath.value || paths.contains legacy.value ||
        paths.contains inspectPath.value || paths.contains drainPath.value then
      unless paths.size == 1 do
        let status := _root_.Grpc.Status.invalidArgument "ambiguous evaluator method"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
      checked stream headers data ended sent
    else handler stream headers data ended sent

end Hydra.Evaluator.Grpc.Start
