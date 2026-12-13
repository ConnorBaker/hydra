import HydraEvaluationRpc.Grpc.Endpoint
import HydraEvaluationRpc.Grpc.StartWire
import HydraEvaluation.Prelaunch
import HydraEvaluation.Profiles
import HydraEvaluation.JournalAuthority.Wire

/-! Native unary transport for the static evaluator start service. Reports and
terminal observations remain available through the separate report-page RPC. -/

namespace Hydra.Evaluator.Grpc.Start

open Hydra.Evaluator.Profiles (Admission Request Service)
open Proto.Wire (Field WireType)
open hydra_evaluator_v1 (StartRequest StartReply PrelaunchRequest PrelaunchReply)
open hydra_evaluator_v1 (StartAtAuthorityRequest StartAtAuthorityReply)
open Journal (PrelaunchResult)

private def serviceName := "hydra.evaluator.v1.JobsetEvaluation"
private def methodName := "Start"
private def maxRequestBytes : Nat := 64 * 1024
private def maxReplyBytes : Nat := 512

/-- A failed call supplies no successful begin observation. -/
inductive Error where
  | invalidRequest (message : String)
  | transport (cause : IO.Error)
  | status (status : _root_.Grpc.Status)
  | invalidReply (message : String)

private def checkShape (bytes : ByteArray) (types : Array WireType) (optionalBytes : Array Nat) :
    Except String (Array Field) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := Array.replicate types.size false
  for field in fields do
    if field.number == 0 then throw "invalid evaluation start field number"
    let index := field.number - 1
    let some wireType := types[index]? | throw "unknown evaluation start field"
    unless field.wireType == wireType && !seen[index]! do
      throw "wrong wire type or repeated evaluation start field"
    seen := seen.set! index true
    if wireType == .lengthDelimited && !optionalBytes.contains field.number &&
        (String.fromUTF8? field.payload).isNone then
      throw "evaluation start text is not UTF-8"
    if wireType == .varint then
      let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
      unless value == 1 || value == 2 do throw "unknown start admission"
  for index in [:types.size] do
    unless seen[index]! || optionalBytes.contains (index + 1) do
      throw "missing required evaluation start field"
  return fields

private def identifier (value : String) : Except String UInt64 := do
  let some parsed := value.toNat? | throw "start identifiers must be unsigned decimal integers"
  unless toString parsed == value && parsed < UInt64.size do
    throw "start identifiers must be canonical uint64 decimals"
  return parsed.toUInt64

/-- Decode a single original Start request including its optional preconditions. -/
def Legacy.decodeRequest (bytes : ByteArray) : Except String (Request × Option ByteArray × Option ByteArray) := do
  unless bytes.size ≤ maxRequestBytes do throw "evaluation start request exceeds its size limit"
  let fields ← checkShape bytes
    #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .lengthDelimited, .lengthDelimited] #[4, 5]
  let wire ← StartRequest.decode bytes
  unless Profiles.validKey wire.profile do throw "invalid evaluation profile key"
  let request : Request := ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩, wire.profile⟩
  let expectedBinding := Proto.Wire.fieldBytes? fields 4
  let operation := Proto.Wire.fieldBytes? fields 5
  if let some token := operation then
    unless Profiles.validOperation token && expectedBinding.any (!·.isEmpty) do
      throw "attributed evaluation start requires a registration token and an expected profile binding"
  return (request, expectedBinding, operation)

/-- Encode the admission and the identifiers echoed by the original Start method. -/
def Legacy.encodeReply (request : Request) (admission : Admission) (operation : Option ByteArray) : ByteArray :=
  let code := match admission with | .admitted => 1 | .existing => 2
  StartReply.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, code, operation.getD ByteArray.empty⟩

/-- Check an admission against the original request and operation. -/
def Legacy.decodeReply (request : Request) (operation : Option ByteArray) (bytes : ByteArray) :
    Except String Admission := do
  unless bytes.size ≤ maxReplyBytes do throw "evaluation start reply exceeds its size limit"
  let fields ← checkShape bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .varint, .lengthDelimited] #[5]
  let wire ← StartReply.decode bytes
  unless wire.invocation == toString request.attempt.invocation &&
      wire.attempt == toString request.attempt.number && wire.profile == request.profile &&
      (Proto.Wire.fieldBytes? fields 5).map (·.data) == operation.map (·.data) do
    throw "reply identity differs from evaluation start request"
  match wire.admission with
  | 1 => return .admitted
  | 2 => return .existing
  | _ => throw "unknown start admission"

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
  beginReply worker request expectedBinding operation (fun answer => Legacy.encodeReply request answer operation)

/-- Legacy Start accepts exactly one request before invoking the service. -/
def Legacy.handle (worker : Service) (frames : Array ByteArray) :
    IO (ByteArray × _root_.Grpc.Status) := do
  let #[bytes] := frames
    | return (ByteArray.empty, .invalidArgument "expected one evaluator request")
  Legacy.handleOne worker bytes

private def registerStart (server : _root_.Grpc.Server) (worker : Service) : _root_.Grpc.Server :=
  server.registerClientStream serviceName methodName (Legacy.handle worker)

/-- The original protobuf encoding, including the optional binding and token. -/
def Legacy.encode (request : Request) (binding operation : Option ByteArray) : ByteArray :=
  StartRequest.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, binding.getD ByteArray.empty, operation.getD ByteArray.empty⟩

/-- Bound the complete response, allowing HTTP/2 framing overhead separately
from the 512-byte decoded payload. -/
def Legacy.receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :=
  endpoint.responseBefore deadline serviceName methodName bytes (2 * maxRequestBytes)

private def call (endpoint : Endpoint) (request : Request)
    (expectedBinding operation : Option ByteArray) :
    IO (Except Error Admission) := do
  unless Profiles.validKey request.profile do return .error (.invalidRequest "invalid evaluation profile key")
  let bytes := Legacy.encode request expectedBinding operation
  if bytes.size > maxRequestBytes then return .error (.invalidRequest "evaluation start request exceeds its size limit")
  let deadline ← endpoint.deadline
  match ← (Legacy.receive endpoint deadline bytes).toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok response =>
    let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
    unless status.code == .ok do return .error (.status status)
    match ← (Hydra.Transport.Grpc.unaryBody methodName maxReplyBytes response).toBaseIO with
    | .error cause => return .error (.invalidReply cause.toString)
    | .ok message => return (Legacy.decodeReply request operation message).mapError .invalidReply

/-- Request evaluation using the worker's current configured profile.
Successful replies match the profile and attempt and include explicit successful
gRPC trailers. The payload must contain exactly one complete reply. -/
def startOn (endpoint : Endpoint) (request : Request) : IO (Except Error Admission) :=
  call endpoint request none none

/-- Request an evaluation for an originally retained binding. Retry an
unconfirmed call with the same profile, attempt, and binding. -/
def startBoundOn (endpoint : Endpoint) (request : Request) (expectedBinding : ByteArray) :
    IO (Except Error Admission) := do
  if expectedBinding.isEmpty then return .error (.invalidRequest "expected evaluation binding is empty")
  call endpoint request (some expectedBinding) none

/-- Request the exact attempt retained by a durable registration. A successful
reply must echo its operation token. The worker separately verifies the
expected profile against its execution configuration. -/
def startAttributedOn (endpoint : Endpoint) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error Admission) := do
  unless !expectedBinding.isEmpty && Profiles.validOperation operation do
    return .error (.invalidRequest "attributed start requires the retained profile binding and operation token")
  call endpoint request (some expectedBinding) (some operation)

private def prelaunchMethod := "Prelaunch"
private def authorityMethod := "StartAtAuthority"
-- The authority field adds one tag and at most two length bytes.
private def maxAuthorityRequestBytes := maxRequestBytes + maxJournalLabelBytes + 3
/-- Allow the two-byte admission tag in addition to the full request. -/
def maxAuthorityReplyBytes := maxAuthorityRequestBytes + 2

/-- A provisioned logical journal label. Caller authorization and single-writer
continuity belong to the deployment. The label alone establishes neither. -/
def validAuthority (authority : String) : Bool :=
  validJournalLabel authority

/-- Decode the canonical authority-qualified Start request. -/
def Authority.decodeRequest (bytes : ByteArray) : Except String (String × Prelaunch.Request) := do
  let wire ← StartAtAuthorityRequest.decode bytes
  unless wire.encode == bytes do throw "noncanonical authority start request"
  return (wire.authority, ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩,
    wire.profile, wire.expected_binding, wire.operation⟩)

/-- Echo every field of the accepted request with its admission. -/
def Authority.encodeReply (authority : String) (request : Prelaunch.Request)
    (answer : Admission) : ByteArray :=
  let code := match answer with | .admitted => 1 | .existing => 2
  StartAtAuthorityReply.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, request.profileBinding, request.operation, authority, code⟩

/-- Check a canonical admission against the original request and authority. -/
def Authority.decodeReply (authority : JournalAuthority.Id) (request : Prelaunch.Request)
    (bytes : ByteArray) : Except String (JournalAuthority.Receipt authority Admission) := do
  let wire ← StartAtAuthorityReply.decode bytes
  let answer ← match wire.admission with
    | 1 => pure Admission.admitted
    | 2 => pure Admission.existing
    | _ => throw "unknown authority start admission"
  unless Authority.encodeReply authority.val request answer == bytes do
    throw "authority start reply does not match the exact request and canonical encoding"
  JournalAuthority.Wire.checked authority wire.authority answer

private def decodePrelaunch (bytes : ByteArray) : Except String (String × Prelaunch.Request) := do
  let wire ← PrelaunchRequest.decode bytes
  unless wire.encode == bytes do throw "noncanonical prelaunch request"
  let request : Prelaunch.Request := ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩,
    wire.profile, wire.expected_binding, wire.operation⟩
  return (wire.authority, request)

private def encodePrelaunchReply (authority : String) (request : Prelaunch.Request)
    (result : PrelaunchResult) : ByteArray :=
  let code := match result with
    | .created => 1
    | .replayed => 2
    | .occupied => 3
    | .conflict => 4
  PrelaunchReply.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, request.profileBinding, request.operation, code, authority⟩

private def decodePrelaunchReply (authority : JournalAuthority.Id) (request : Prelaunch.Request)
    (bytes : ByteArray) : Except String (JournalAuthority.Receipt authority PrelaunchResult) := do
  let wire ← PrelaunchReply.decode bytes
  -- The pinned decoder normalizes varints before exposing fields. In
  -- particular an overflowing integer must never truncate to CREATED.
  let result ← match wire.disposition with
    | 1 => pure PrelaunchResult.created
    | 2 => pure PrelaunchResult.replayed
    | 3 => pure PrelaunchResult.occupied
    | 4 => pure PrelaunchResult.conflict
    | _ => throw "unknown prelaunch disposition"
  unless encodePrelaunchReply authority.val request result == bytes do
    throw "prelaunch reply does not match the exact request and canonical encoding"
  JournalAuthority.Wire.checked authority wire.authority result

/-- Check the submitted identity and current profile before a journal mutation. -/
def handleMutation (worker : Service) (authority : String)
    (decode : ByteArray → Except String (String × Prelaunch.Request))
    (apply : Prelaunch.Request → IO (ByteArray × _root_.Grpc.Status))
    (frames : Array ByteArray) : IO (ByteArray × _root_.Grpc.Status) := do
  -- The pinned unary handler discards all but the first request frame.
  -- Check the entire half-closed request before touching the journal.
  let #[bytes] := frames
    | return (ByteArray.empty, .invalidArgument "expected one evaluator request")
  unless bytes.size ≤ maxAuthorityRequestBytes do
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
    entry.service != serviceName || ![methodName, authorityMethod, prelaunchMethod].contains entry.method }
  match prelaunch with
  | none => registerStart server worker
  | some (id, decideUnused) =>
    let authority := id.val
    let server := server.registerClientStream serviceName authorityMethod (Authority.handle worker id)
    server.registerClientStream serviceName prelaunchMethod <|
      handleMutation worker authority decodePrelaunch fun request => do
        match ← (Prelaunch.apply decideUnused request).toBaseIO with
        | .ok result => return (encodePrelaunchReply authority request result, .ok)
        | .error _ => return (ByteArray.empty, .unavailable "prelaunch decision could not be confirmed")

/-- Serve the evaluator through this handler to check raw framing before
the library decodes requests. Each Start or Prelaunch mutation accepts
one uncompressed message.
Other methods retain their own framing and compression policies. -/
def handlerFor (server : _root_.Grpc.Server) : H2.StreamHandler :=
  let path := _root_.Grpc.Metadata.path serviceName prelaunchMethod
  let startPath := _root_.Grpc.Metadata.path serviceName authorityMethod
  let legacy := _root_.Grpc.Metadata.path serviceName methodName
  let handler : H2.StreamHandler := server.handlerFor
  let checked := Hydra.Transport.Grpc.limitUnaryRequest maxAuthorityRequestBytes fun stream headers data ended sent => do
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

private def callMutation (endpoint : Endpoint) (authority : JournalAuthority.Id) (method : String) (request : Prelaunch.Request)
    (bytes : ByteArray) (decode : (id : JournalAuthority.Id) → Prelaunch.Request → ByteArray → Except String (JournalAuthority.Receipt id α)) :
    IO (Except Error (JournalAuthority.Receipt authority α)) := do
  if bytes.size > maxAuthorityRequestBytes then return .error (.invalidRequest "oversized evaluator request")
  if let .error cause := request.validate then return .error (.invalidRequest cause)
  let call := endpoint.responseBefore (← endpoint.deadline) serviceName method bytes (2 * maxAuthorityReplyBytes)
  let response ← match ← call.toBaseIO with
    | .error cause => return .error (.transport cause)
    | .ok response => pure response
  let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  unless status.code == .ok do return .error (.status status)
  match ← (Hydra.Transport.Grpc.unaryBody method maxAuthorityReplyBytes response).toBaseIO with
  | .error cause => return .error (.invalidReply cause.toString)
  | .ok message => return (decode authority request message).mapError .invalidReply

/-- Exact request body used at the selected authority. -/
def Authority.encode (id : JournalAuthority.Id) (q : Prelaunch.Request) : ByteArray :=
  StartAtAuthorityRequest.encode ⟨toString q.attempt.invocation, toString q.attempt.number,
    q.profile, q.profileBinding, q.operation, id.val⟩

/-- Start only at the selected journal, requiring the full attributed request
and authority in the receipt. A missing method never triggers legacy Start. -/
def startAtAuthorityOn (endpoint : Endpoint) (authority : JournalAuthority.Id) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error (JournalAuthority.Receipt authority Admission)) :=
  let identity : Prelaunch.Request := ⟨request.attempt, request.profile, expectedBinding, operation⟩
  callMutation endpoint authority authorityMethod identity (Authority.encode authority identity) Authority.decodeReply

/-- Ask the provisioned Start journal to bind and seal this unused attempt.
Only the dedicated created and replayed receipts identify that decision.
A failure gives no observation and must never fall back to Start. -/
def prelaunchOn (endpoint : Endpoint) (authority : JournalAuthority.Id) (request : Prelaunch.Request) :
    IO (Except Error (JournalAuthority.Receipt authority PrelaunchResult)) :=
  let bytes := PrelaunchRequest.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, request.profileBinding, request.operation, authority.val⟩
  callMutation endpoint authority prelaunchMethod request bytes decodePrelaunchReply

end Hydra.Evaluator.Grpc.Start
