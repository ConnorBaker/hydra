import Hydra.Evaluator.Grpc.StartWire
import Hydra.Evaluator.Profiles

/-! Native unary transport for the static evaluator start service. Reports and
terminal observations remain available through the separate report-page RPC. -/

namespace Hydra.Evaluator.Grpc.Start

open Hydra.Evaluator.Profiles (Admission Request Service)
open Proto.Wire (Field WireType)
open hydra_evaluator_v1 (StartRequest StartReply)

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

private def checkShape (bytes : ByteArray) (types : Array WireType) (optionalBytes : Option Nat := none) :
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
    if wireType == .lengthDelimited && some field.number != optionalBytes &&
        (String.fromUTF8? field.payload).isNone then
      throw "evaluation start text is not UTF-8"
    if wireType == .varint then
      let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
      unless value == 1 || value == 2 do throw "unknown start admission"
  for index in [:types.size] do
    unless seen[index]! || optionalBytes == some (index + 1) do
      throw "missing required evaluation start field"
  return fields

private def identifier (value : String) : Except String UInt64 := do
  let some parsed := value.toNat? | throw "start identifiers must be unsigned decimal integers"
  unless toString parsed == value && parsed < UInt64.size do
    throw "start identifiers must be canonical uint64 decimals"
  return parsed.toUInt64

private def decodeRequest (bytes : ByteArray) : Except String (Request × Option ByteArray) := do
  unless bytes.size ≤ maxRequestBytes do throw "evaluation start request exceeds its size limit"
  let fields ← checkShape bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .lengthDelimited]
    (optionalBytes := some 4)
  let wire ← StartRequest.decode bytes
  unless Profiles.validKey wire.profile do throw "invalid evaluation profile key"
  let request : Request := ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩, wire.profile⟩
  return (request, Proto.Wire.fieldBytes? fields 4)

private def encodeReply (request : Request) (admission : Admission) : ByteArray :=
  let code := match admission with | .admitted => 1 | .existing => 2
  StartReply.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, code⟩

private def decodeReply (request : Request) (bytes : ByteArray) : Except String Admission := do
  unless bytes.size ≤ maxReplyBytes do throw "evaluation start reply exceeds its size limit"
  discard <| checkShape bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .varint]
  let wire ← StartReply.decode bytes
  unless wire.invocation == toString request.attempt.invocation &&
      wire.attempt == toString request.attempt.number && wire.profile == request.profile do
    throw "reply identity differs from evaluation start request"
  match wire.admission with
  | 1 => return .admitted
  | 2 => return .existing
  | _ => throw "unknown start admission"

/-- Register the worker endpoint alongside the existing report-page endpoint. -/
def register (server : _root_.Grpc.Server) (worker : Service) : _root_.Grpc.Server :=
  _root_.Grpc.Server.register server serviceName methodName fun bytes => do
    let .ok (request, expectedBinding) := decodeRequest bytes
      | return (ByteArray.empty, .invalidArgument "invalid evaluation start request")
    match ← (worker.start request expectedBinding).toBaseIO with
    | .ok (.ok observed) => return (encodeReply request observed, .ok)
    | .ok (.error .unknownProfile) =>
      return (ByteArray.empty, { code := .notFound, message := "unknown evaluation profile" })
    | .ok (.error .bindingMismatch) =>
      let status : _root_.Grpc.Status := {
        code := .failedPrecondition
        message := "expected evaluation binding differs from the configured profile"
      }
      return (ByteArray.empty, status)
    | .ok (.error .bindingConflict) =>
      let status : _root_.Grpc.Status := {
        code := .failedPrecondition
        message := "attempt is bound to another evaluation profile configuration"
      }
      return (ByteArray.empty, status)
    | .error _ => return (ByteArray.empty, .unavailable "evaluation begin could not be confirmed")

private def confirmedSuccess (result : _root_.Grpc.CallResult) : Bool :=
  let name := _root_.Grpc.Metadata.ascii "grpc-status"
  let status := result.trailers.filterMap fun field => if field.name == name then some field.value else none
  status == #[_root_.Grpc.Metadata.ascii "0"]

private def call (channel : _root_.Grpc.Channel) (request : Request) (expectedBinding : Option ByteArray) :
    IO (Except Error Admission) := do
  unless Profiles.validKey request.profile do return .error (.invalidRequest "invalid evaluation profile key")
  let bytes := StartRequest.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, expectedBinding.getD ByteArray.empty⟩
  if bytes.size > maxRequestBytes then return .error (.invalidRequest "evaluation start request exceeds its size limit")
  match ← (_root_.Grpc.Channel.unary channel serviceName methodName bytes).toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok result =>
    unless result.status.code == .ok do return .error (.status result.status)
    unless confirmedSuccess result do return .error (.invalidReply "successful call requires grpc-status trailers")
    return (decodeReply request result.message).mapError .invalidReply

/-- Request evaluation using the worker's current configured profile.
Successful replies match the profile and attempt and include explicit successful
gRPC trailers. The pinned channel exposes the first message of a unary reply. -/
def startOn (channel : _root_.Grpc.Channel) (request : Request) : IO (Except Error Admission) :=
  call channel request none

/-- Request an evaluation for an originally retained binding. Retry an
unconfirmed call with the same profile, attempt, and binding. -/
def startBoundOn (channel : _root_.Grpc.Channel) (request : Request) (expectedBinding : ByteArray) :
    IO (Except Error Admission) := do
  if expectedBinding.isEmpty then return .error (.invalidRequest "expected evaluation binding is empty")
  call channel request (some expectedBinding)

end Hydra.Evaluator.Grpc.Start
