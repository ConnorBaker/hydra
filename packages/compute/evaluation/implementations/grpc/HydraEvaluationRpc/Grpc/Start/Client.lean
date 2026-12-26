module

public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraEvaluationRpc.Grpc.StartWire
public import HydraEvaluationApi.Prelaunch
public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.JournalAuthority.Wire
import HydraTransport.Proto.Strict

/-! Native unary calls to an evaluator. The client and serving callbacks
share the same wire names, payload limits and codecs. -/

public section

namespace Hydra.Evaluator.Grpc.Start

open Hydra.Evaluator.Profiles (Admission Request)
open Hydra.Transport.Proto
open hydra_evaluator_v1 (StartRequest StartReply PrelaunchRequest PrelaunchReply)
open hydra_evaluator_v1 (StartAtAuthorityRequest StartAtAuthorityReply)
open hydra_evaluator_v1 (ListenerControlRequest ListenerStatusReply)
open Journal (PrelaunchResult)

def Wire.serviceName := "hydra.evaluator.v1.JobsetEvaluation"
def Wire.methodName := "Start"
private def maxRequestBytes : Nat := 64 * 1024
private def maxReplyBytes : Nat := 512

/-- A failed call supplies no successful begin observation. -/
abbrev Error := Hydra.Transport.Grpc.CallError
@[match_pattern] abbrev Error.invalidRequest : String → Error := Hydra.Transport.Grpc.CallError.invalidRequest
@[match_pattern] abbrev Error.transport : IO.Error → Error := Hydra.Transport.Grpc.CallError.transport
@[match_pattern] abbrev Error.status : _root_.Grpc.Status → Error := Hydra.Transport.Grpc.CallError.status
@[match_pattern] abbrev Error.invalidReply : String → Error := Hydra.Transport.Grpc.CallError.invalidReply
abbrev Error.message : Error → String := Hydra.Transport.Grpc.CallError.message

private def identifier (value : String) : Except String UInt64 :=
  Strict.canonicalUInt64 value "start identifier"

/-- Decode a single original Start request including its optional preconditions. -/
def Legacy.decodeRequest (bytes : ByteArray) : Except String (Request × Option ByteArray × Option ByteArray) := do
  let fields ← Strict.decodeStrict bytes #[.text, .text, .text, .bytes, .bytes] (· ≤ 3)
    (some maxRequestBytes) "evaluation start"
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
  let fields ← Strict.decodeStrict bytes #[.text, .text, .text, .uint32, .bytes] (· ≤ 4)
    (some maxReplyBytes) "evaluation start"
  let wire ← StartReply.decode bytes
  unless wire.invocation == toString request.attempt.invocation &&
      wire.attempt == toString request.attempt.number && wire.profile == request.profile &&
      (Proto.Wire.fieldBytes? fields 5).map (·.data) == operation.map (·.data) do
    throw "reply identity differs from evaluation start request"
  match wire.admission with
  | 1 => return .admitted
  | 2 => return .existing
  | _ => throw "unknown start admission"

/-- The original protobuf encoding, including the optional binding and token. -/
def Legacy.encode (request : Request) (binding operation : Option ByteArray) : ByteArray :=
  StartRequest.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, binding.getD ByteArray.empty, operation.getD ByteArray.empty⟩

private def legacySpec : Hydra.Transport.Grpc.UnaryEndpoint :=
  ⟨Wire.serviceName, Wire.methodName, "evaluation start", maxReplyBytes, 2 * maxRequestBytes⟩

/-- Bound the complete response, allowing HTTP/2 framing overhead separately
from the 512-byte decoded payload. -/
def Legacy.receive (endpoint : Endpoint) (deadline : Nat) (bytes : ByteArray) :
    IO (Except String _root_.Grpc.CallResult) :=
  endpoint.callCheckedBefore legacySpec deadline bytes

private abbrev receiveChecked {α : Type} :=
  @Hydra.Transport.Grpc.receiveChecked α

private def send (endpoint : Endpoint) (request : Request)
    (bytes : ByteArray) (operation : Option ByteArray) :
    IO (Except Error Admission) := do
  let deadline ← endpoint.deadline
  receiveChecked (Legacy.receive endpoint deadline bytes) (Legacy.decodeReply request operation)

private def call (endpoint : Endpoint) (request : Request) (binding : Option ByteArray) :
    IO (Except Error Admission) := ExceptT.run do
  unless Profiles.validKey request.profile do throw (.invalidRequest "invalid evaluation profile key")
  let bytes := Legacy.encode request binding none
  if bytes.size > maxRequestBytes then throw (.invalidRequest "evaluation start request exceeds its size limit")
  ExceptT.mk (send endpoint request bytes none)

/-- Request evaluation using the worker's current configured profile.
Successful replies match the profile and attempt and include explicit successful
gRPC trailers. The payload must contain exactly one complete reply. -/
def startOn (endpoint : Endpoint) (request : Request) : IO (Except Error Admission) :=
  call endpoint request none

/-- Request an evaluation for an originally retained binding. Retry an
unconfirmed call with the same profile, attempt, and binding. -/
def startBoundOn (endpoint : Endpoint) (request : Request) (expectedBinding : ByteArray) :
    IO (Except Error Admission) := do
  if expectedBinding.isEmpty then return .error (.invalidRequest "expected evaluation binding is empty")
  call endpoint request (some expectedBinding)

/-- Request the exact attempt retained by a durable registration. A successful
reply must echo its operation token. The worker separately verifies the
expected profile against its execution configuration. -/
private def startAttributedImpl (endpoint : Endpoint) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error Admission) := do
  unless !expectedBinding.isEmpty && Profiles.validOperation operation do
    return .error (.invalidRequest "attributed start requires the retained profile binding and operation token")
  unless Profiles.validKey request.profile do return .error (.invalidRequest "invalid evaluation profile key")
  let bytes := Legacy.encode request (some expectedBinding) (some operation)
  if bytes.size > maxRequestBytes then return .error (.invalidRequest "evaluation start request exceeds its size limit")
  send endpoint request bytes (some operation)

def Wire.prelaunchMethod := "Prelaunch"
def Wire.authorityMethod := "StartAtAuthority"
-- The authority field adds one tag and at most two length bytes.
def Wire.maxAuthorityRequestBytes := maxRequestBytes + maxJournalLabelBytes + 3
/-- Allow the two-byte admission tag in addition to the full request. -/
def maxAuthorityReplyBytes := Wire.maxAuthorityRequestBytes + 2

/-- A provisioned logical journal label. Caller authorization and single-writer
continuity belong to the deployment. The label alone establishes neither. -/
def validAuthority (authority : String) : Bool :=
  validJournalLabel authority

/-- Decode the canonical authority-qualified Start request. -/
def Authority.decodeRequest (bytes : ByteArray) : Except String (String × Prelaunch.Request) := do
  let wire ← Strict.decodeCanonical StartAtAuthorityRequest.decode StartAtAuthorityRequest.encode bytes
    "noncanonical authority start request"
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

def Wire.decodePrelaunch (bytes : ByteArray) : Except String (String × Prelaunch.Request) := do
  let wire ← Strict.decodeCanonical PrelaunchRequest.decode PrelaunchRequest.encode bytes
    "noncanonical prelaunch request"
  let request : Prelaunch.Request := ⟨⟨← identifier wire.invocation, ← identifier wire.attempt⟩,
    wire.profile, wire.expected_binding, wire.operation⟩
  return (wire.authority, request)

def Wire.encodePrelaunchReply (authority : String) (request : Prelaunch.Request)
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
  unless Wire.encodePrelaunchReply authority.val request result == bytes do
    throw "prelaunch reply does not match the exact request and canonical encoding"
  JournalAuthority.Wire.checked authority wire.authority result

private def mutationSpec (method : String) : Hydra.Transport.Grpc.UnaryEndpoint :=
  ⟨Wire.serviceName, method, "evaluator", maxAuthorityReplyBytes, 2 * maxAuthorityReplyBytes⟩

private def callMutation (endpoint : Endpoint) (authority : JournalAuthority.Id) (method : String) (request : Prelaunch.Request)
    (bytes : ByteArray) (decode : (id : JournalAuthority.Id) → Prelaunch.Request → ByteArray → Except String (JournalAuthority.Receipt id α)) :
    IO (Except Error (JournalAuthority.Receipt authority α)) := do
  if bytes.size > Wire.maxAuthorityRequestBytes then return .error (.invalidRequest "oversized evaluator request")
  if let .error cause := request.validate then return .error (.invalidRequest cause)
  let deadline ← endpoint.deadline
  receiveChecked (endpoint.callCheckedBefore (mutationSpec method) deadline bytes)
    (decode authority request)

/-- Exact request body used at the selected authority. -/
def Authority.encode (id : JournalAuthority.Id) (q : Prelaunch.Request) : ByteArray :=
  StartAtAuthorityRequest.encode ⟨toString q.attempt.invocation, toString q.attempt.number,
    q.profile, q.profileBinding, q.operation, id.val⟩

/-- Start only at the selected journal, requiring the full attributed request
and authority in the receipt. A missing method never triggers legacy Start. -/
private def startAtAuthorityImpl (endpoint : Endpoint) (authority : JournalAuthority.Id) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error (JournalAuthority.Receipt authority Admission)) :=
  let identity : Prelaunch.Request := ⟨request.attempt, request.profile, expectedBinding, operation⟩
  callMutation endpoint authority Wire.authorityMethod identity (Authority.encode authority identity) Authority.decodeReply

/-- Ask the provisioned Start journal to bind and seal this unused attempt.
Only the dedicated created and replayed receipts identify that decision.
A failure gives no observation and must never fall back to Start. -/
def prelaunchOn (endpoint : Endpoint) (authority : JournalAuthority.Id) (request : Prelaunch.Request) :
    IO (Except Error (JournalAuthority.Receipt authority PrelaunchResult)) :=
  let bytes := PrelaunchRequest.encode ⟨toString request.attempt.invocation, toString request.attempt.number,
    request.profile, request.profileBinding, request.operation, authority.val⟩
  callMutation endpoint authority Wire.prelaunchMethod request bytes decodePrelaunchReply

/-- Reply type indexed by whether the Start call targets a named authority. -/
@[expose] def ModeReply : Option JournalAuthority.Id → Type
  | none => Admission
  | some id => JournalAuthority.Receipt id Admission

/-- Select the unary wire specification for legacy (`none`) or authority-qualified (`some id`) Start. -/
def specFor : Option JournalAuthority.Id → Hydra.Transport.Grpc.UnaryEndpoint
  | none => legacySpec
  | some _ => mutationSpec Wire.authorityMethod

/-- Encode a Start request for either legacy (`none`) or authority-qualified (`some id`) mode. -/
def encodeFor (mode : Option JournalAuthority.Id) (request : Request)
    (expectedBinding operation : Option ByteArray) : ByteArray :=
  match mode with
  | none => Legacy.encode request expectedBinding operation
  | some id =>
    Authority.encode id ⟨request.attempt, request.profile,
      expectedBinding.getD ByteArray.empty, operation.getD ByteArray.empty⟩

/-- Decode a Start request for either legacy (`none`) or authority-qualified (`some id`) mode. -/
def decodeRequestFor : (mode : Option JournalAuthority.Id) → ByteArray →
    Except String (Option String × Request × Option ByteArray × Option ByteArray)
  | none, bytes =>
    (Legacy.decodeRequest bytes).map fun (req, binding, op) => (none, req, binding, op)
  | some _, bytes =>
    (Authority.decodeRequest bytes).map fun (auth, req) =>
      (some auth, ⟨req.attempt, req.profile⟩, some req.profileBinding, some req.operation)

/-- Encode a Start reply for either legacy (`none`) or authority-qualified (`some id`) mode. -/
def encodeReplyFor (mode : Option JournalAuthority.Id) (request : Request)
    (expectedBinding operation : Option ByteArray) (admission : Admission) : ByteArray :=
  match mode with
  | none => Legacy.encodeReply request admission operation
  | some id =>
    Authority.encodeReply id.val ⟨request.attempt, request.profile,
      expectedBinding.getD ByteArray.empty, operation.getD ByteArray.empty⟩ admission

/-- Decode and validate a Start reply for either legacy (`none`) or authority-qualified (`some id`) mode. -/
def decodeReplyFor (mode : Option JournalAuthority.Id) (request : Request)
    (expectedBinding operation : Option ByteArray) (bytes : ByteArray) :
    Except String (ModeReply mode) :=
  match mode with
  | none => Legacy.decodeReply request operation bytes
  | some id => do
    let some binding := expectedBinding
      | .error "missing expectedBinding for authority-qualified Start"
    let some op := operation
      | .error "missing operation for authority-qualified Start"
    Authority.decodeReply id ⟨request.attempt, request.profile, binding, op⟩ bytes

/-- Send an attributed Start request in either legacy (`none`) or
authority-qualified (`some id`) mode. -/
def startModeOn (endpoint : Endpoint) (mode : Option JournalAuthority.Id)
    (request : Request) (expectedBinding operation : ByteArray) :
    IO (Except Error (ModeReply mode)) :=
  match mode with
  | none => startAttributedImpl endpoint request expectedBinding operation
  | some id => startAtAuthorityImpl endpoint id request expectedBinding operation

/-- Request the exact attempt retained by a durable registration. A successful
reply must echo its operation token. The worker separately verifies the
expected profile against its execution configuration. -/
def startAttributedOn (endpoint : Endpoint) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error Admission) :=
  startModeOn endpoint none request expectedBinding operation

/-- Start only at the selected journal, requiring the full attributed request
and authority in the receipt. A missing method never triggers legacy Start. -/
def startAtAuthorityOn (endpoint : Endpoint) (authority : JournalAuthority.Id) (request : Request)
    (expectedBinding operation : ByteArray) : IO (Except Error (JournalAuthority.Receipt authority Admission)) :=
  startModeOn endpoint (some authority) request expectedBinding operation

def Wire.inspectListenerMethod := "InspectListener"
def Wire.drainListenerMethod := "DrainListener"

/-- Validate a listener instance identifier (1..128 printable ASCII chars,
excluding whitespace and `:` so receipts are unambiguous). -/
def validListenerInstance (text : String) : Bool :=
  !text.isEmpty && text.utf8ByteSize ≤ 128 &&
    text.toList.all fun c => c.toNat > 32 && c.toNat < 127 && c != ':'

/-- Identity and quiescence report returned by `InspectListener` and `DrainListener`. -/
structure ListenerReport where
  authority : Option String
  epoch : Option UInt64
  listenerInstance : String
  draining : Bool
  pendingStarts : Nat
  activeAttempts : Array Journal.Attempt
  deriving DecidableEq, Repr

/-- True iff no Starts are pending and no local producer attempts remain active. -/
def ListenerReport.quiescent (r : ListenerReport) : Bool :=
  r.pendingStarts == 0 && r.activeAttempts.isEmpty

/-- True iff the listener is fenced against new Starts and quiescent. -/
def ListenerReport.safeToRemove (r : ListenerReport) : Bool :=
  r.draining && r.quiescent

/-- Immutable receipt string bound to `(authority, epoch, listenerInstance)`. -/
def ListenerReport.drainReceipt (r : ListenerReport) : Option String :=
  if r.safeToRemove then
    let auth := r.authority.getD "local"
    let ep := r.epoch.elim "local" toString
    some s!"listener-drained-v1:{auth}:{ep}:{r.listenerInstance}"
  else none

private def encodeAttemptsJson (attempts : Array Journal.Attempt) : String :=
  (Lean.Json.arr (attempts.map fun a =>
    Lean.Json.mkObj [("invocation", Lean.toJson (toString a.invocation)),
      ("attempt", Lean.toJson (toString a.number))])).compress

private def decodeAttemptsJson (raw : String) : Except String (Array Journal.Attempt) := do
  if raw.isEmpty then throw "missing active attempts JSON"
  let json ← Lean.Json.parse raw
  let arr ← json.getArr?
  arr.mapM fun item => do
    let inv ← identifier (← item.getObjValAs? String "invocation")
    let num ← identifier (← item.getObjValAs? String "attempt")
    return ⟨inv, num⟩

/-- Encode a canonical listener control request. -/
def Wire.encodeListenerControl (authority : Option String) (epoch : Option UInt64)
    (expectedInstance : Option String) : ByteArray :=
  ListenerControlRequest.encode {
    authority := authority.getD ""
    has_epoch := if epoch.isSome then 1 else 0
    epoch := epoch.elim "" toString
    expected_instance := expectedInstance.getD "" }

/-- Decode and canonically validate a listener control request. -/
def Wire.decodeListenerControl (bytes : ByteArray) :
    Except String (Option String × Option UInt64 × Option String) := do
  let wire ← Strict.decodeCanonical ListenerControlRequest.decode ListenerControlRequest.encode bytes
    "noncanonical listener control request"
  let authority ← if wire.authority.isEmpty then pure none else do
    unless validAuthority wire.authority do throw "invalid listener authority"
    pure (some wire.authority)
  let epoch ← match wire.has_epoch with
    | 0 =>
      unless wire.epoch.isEmpty do throw "unexpected listener epoch"
      pure none
    | 1 => pure (some (← identifier wire.epoch))
    | _ => throw "invalid listener epoch flag"
  let expectedInstance ← if wire.expected_instance.isEmpty then pure none else do
    unless validListenerInstance wire.expected_instance do throw "invalid expected listener instance"
    pure (some wire.expected_instance)
  return (authority, epoch, expectedInstance)

/-- Encode a canonical listener status reply. -/
def Wire.encodeListenerStatus (r : ListenerReport) : ByteArray :=
  ListenerStatusReply.encode {
    authority := r.authority.getD ""
    has_epoch := if r.epoch.isSome then 1 else 0
    epoch := r.epoch.elim "" toString
    listener_instance := r.listenerInstance
    draining := if r.draining then 1 else 0
    pending_starts := toString r.pendingStarts
    active_producers := toString r.activeAttempts.size
    active_attempts_json := encodeAttemptsJson r.activeAttempts }

/-- Decode and verify a canonical listener status reply against the requested
authority, epoch, and optional expected instance ID. -/
def Wire.decodeListenerStatus (expectedAuthority : Option String) (expectedEpoch : Option UInt64)
    (expectedInstance : Option String) (requireDraining : Bool) (bytes : ByteArray) :
    Except String ListenerReport := do
  let wire ← Strict.decodeCanonical ListenerStatusReply.decode ListenerStatusReply.encode bytes
    "noncanonical listener status reply"
  let authority ← if wire.authority.isEmpty then pure none else do
    unless validAuthority wire.authority do throw "invalid listener authority in reply"
    pure (some wire.authority)
  let epoch ← match wire.has_epoch with
    | 0 =>
      unless wire.epoch.isEmpty do throw "unexpected listener epoch in reply"
      pure none
    | 1 => pure (some (← identifier wire.epoch))
    | _ => throw "invalid listener epoch flag in reply"
  unless validListenerInstance wire.listener_instance do throw "invalid listener instance in reply"
  let draining ← match wire.draining with
    | 0 => pure false
    | 1 => pure true
    | _ => throw "invalid draining flag in reply"
  let pendingStarts ← (identifier wire.pending_starts).map (·.toNat)
  let activeCount ← (identifier wire.active_producers).map (·.toNat)
  let activeAttempts ← decodeAttemptsJson wire.active_attempts_json
  unless activeAttempts.size == activeCount do throw "active producer count mismatch"
  unless authority == expectedAuthority do throw "listener reply authority mismatch"
  unless epoch == expectedEpoch do throw "listener reply epoch mismatch"
  if let some exp := expectedInstance then
    unless wire.listener_instance == exp do throw "listener reply instance mismatch"
  if requireDraining then
    unless draining do throw "listener drain reply did not confirm draining state"
  return ⟨authority, epoch, wire.listener_instance, draining, pendingStarts, activeAttempts⟩

private def callListenerControl (endpoint : Endpoint) (method : String)
    (authority : Option String) (epoch : Option UInt64)
    (expectedInstance : Option String) (requireDraining : Bool) : IO (Except Error ListenerReport) := do
  let bytes := Wire.encodeListenerControl authority epoch expectedInstance
  if bytes.size > Wire.maxAuthorityRequestBytes then
    return .error (.invalidRequest "oversized listener control request")
  let spec : Hydra.Transport.Grpc.UnaryEndpoint :=
    ⟨Wire.serviceName, method, "evaluator listener", Wire.maxAuthorityRequestBytes, 2 * Wire.maxAuthorityRequestBytes⟩
  let deadline ← endpoint.deadline
  receiveChecked (endpoint.callCheckedBefore spec deadline bytes)
    (Wire.decodeListenerStatus authority epoch expectedInstance requireDraining)

/-- Read one evaluator listener's live drain and active-producer status without
fencing new Starts. -/
def inspectListenerOn (endpoint : Endpoint) (authority : Option String) (epoch : Option UInt64)
    (expectedInstance : Option String := none) : IO (Except Error ListenerReport) :=
  callListenerControl endpoint Wire.inspectListenerMethod authority epoch expectedInstance false

/-- Fence new Start requests on one evaluator listener instance (including
existing HTTP/2 connections) and return its quiescence status bound to
`(authority, epoch, listenerInstance)`. -/
def drainListenerOn (endpoint : Endpoint) (authority : Option String) (epoch : Option UInt64)
    (expectedInstance : Option String := none) : IO (Except Error ListenerReport) :=
  callListenerControl endpoint Wire.drainListenerMethod authority epoch expectedInstance true

end Hydra.Evaluator.Grpc.Start
