import Hydra.Controller.JobsetRunRegistry
import Hydra.Transport.Grpc
import Proto

/-! Native protobuf transport for an exact trigger registry. A listener serves
one configured logical authority. Recovery remains a property of the backend
history and its routing, including when listeners are replaced. -/

namespace Hydra.Controller.JobsetRunRegistry.Grpc

open Proto.Wire (Field WireType)

abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray
private abbrev Entry := ByteArray × Run ByteArray ByteArray

private def service := "hydra.registry.v1.JobsetRunRegistry"
private def maxRequestBytes := 64 * 1024
private def maxReplyBytes := 17 * 1024 * 1024
private def maxReceivedWireBytes := 20 * 1024 * 1024

/-- One physical listener for the configured registry authority. -/
structure Endpoint where
  host : String
  port : UInt16
  timeoutMs : Nat := 10000
  deriving Inhabited

private inductive Method
  | register | lookup | latest | page | inventory

private def Method.name : Method → String
  | .register => "Register"
  | .lookup => "Lookup"
  | .latest => "Latest"
  | .page => "Page"
  | .inventory => "Inventory"

private inductive Command
  | register (trigger request candidate : ByteArray)
  | lookup (trigger : ByteArray)
  | latest
  | page (after : UInt64) (limit : Nat)
  | inventory

private def Command.method : Command → Method
  | .register .. => .register
  | .lookup _ => .lookup
  | .latest => .latest
  | .page .. => .page
  | .inventory => .inventory

private inductive Result
  | observed | accepted | replayed | conflict | exhausted

private def Result.tag : Result → UInt64
  | .observed => 1
  | .accepted => 2
  | .replayed => 3
  | .conflict => 4
  | .exhausted => 5

private def Result.read : UInt64 → Except String Result
  | 1 => pure .observed
  | 2 => pure .accepted
  | 3 => pure .replayed
  | 4 => pure .conflict
  | 5 => pure .exhausted
  | _ => throw "unknown trigger registry result"

private def putNumber (bytes : ByteArray) (number : Nat) (value : UInt64) : ByteArray :=
  Proto.Wire.encodeVarint (Proto.Wire.encodeKey bytes number .varint) value

private def getNumber (fields : Array Field) (number : Nat) : Except String UInt64 := do
  let some field := fields.find? (·.number == number) | return 0
  let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
  unless Proto.Wire.encodeVarint ByteArray.empty value == field.payload do
    throw "noncanonical numeric field in trigger registry message"
  return value

private def getBytes (fields : Array Field) (number : Nat) : ByteArray :=
  (Proto.Wire.fieldBytes? fields number).getD ByteArray.empty

private abbrev Shape := Array (Nat × WireType)
private def bytesField (number : Nat) : Nat × WireType := (number, .lengthDelimited)
private def numberField (number : Nat) : Nat × WireType := (number, .varint)
private def scopeShape : Shape := #[bytesField 1, bytesField 2]

private def fieldsOf (bytes : ByteArray) (shape : Shape) (repeated : Option Nat := none) :
    Except String (Array Field) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := #[]
  for field in fields do
    unless shape.any (fun expected => expected.1 == field.number && expected.2 == field.wireType) do
      throw "unknown protobuf field or unexpected wire type in trigger registry message"
    if repeated != some field.number then
      if seen.contains field.number then throw "duplicate singular field in trigger registry message"
      seen := seen.push field.number
  return fields

private def encodeScope (authority scope : ByteArray) : ByteArray :=
  Proto.Wire.encodeBytes (Proto.Wire.encodeBytes ByteArray.empty 1 authority) 2 scope

private def encodeCommand (authority scope : ByteArray) (command : Command) : ByteArray :=
  let bytes := encodeScope authority scope
  match command with
  | .register trigger request candidate =>
    Proto.Wire.encodeBytes (Proto.Wire.encodeBytes (Proto.Wire.encodeBytes bytes 3 trigger) 4 request) 5 candidate
  | .lookup trigger => Proto.Wire.encodeBytes bytes 3 trigger
  | .latest | .inventory => bytes
  | .page after limit => putNumber (putNumber bytes 6 after) 7 (min limit maxPageSize).toUInt64

private def Method.decode (method : Method) (bytes : ByteArray) : Except String (ByteArray × ByteArray × Command) := do
  let shape := match method with
    | .register => scopeShape ++ #[bytesField 3, bytesField 4, bytesField 5]
    | .lookup => scopeShape.push (bytesField 3)
    | .latest | .inventory => scopeShape
    | .page => scopeShape ++ #[numberField 6, numberField 7]
  let fields ← fieldsOf bytes shape
  let command ← match method with
    | .register => pure (.register (getBytes fields 3) (getBytes fields 4) (getBytes fields 5))
    | .lookup => pure (.lookup (getBytes fields 3))
    | .latest => pure .latest
    | .inventory => pure .inventory
    | .page => pure (.page (← getNumber fields 6) (min (← getNumber fields 7).toNat maxPageSize))
  return (getBytes fields 1, getBytes fields 2, command)

private def encodeEntry (entry : Entry) : ByteArray := Id.run do
  let (trigger, run) := entry
  let bytes := Proto.Wire.encodeBytes ByteArray.empty 1 trigger
  let bytes := Proto.Wire.encodeBytes bytes 2 run.request
  let bytes := Proto.Wire.encodeBytes bytes 3 run.binding
  return putNumber (putNumber bytes 4 run.attempt.invocation) 5 run.attempt.number

private def decodeEntry (bytes : ByteArray) : Except String Entry := do
  let fields ← fieldsOf bytes #[bytesField 1, bytesField 2, bytesField 3, numberField 4, numberField 5]
  let invocation ← getNumber fields 4
  if invocation == 0 then throw "trigger receipt has no allocated invocation"
  return ⟨getBytes fields 1, ⟨getBytes fields 2, getBytes fields 3, ⟨invocation, ← getNumber fields 5⟩⟩⟩

private def encodeReply (authority scope : ByteArray) (result : Result) (entries : Array Entry) :
    Except String ByteArray := do
  let mut bytes := putNumber (encodeScope authority scope) 3 result.tag
  for entry in entries do
    let (trigger, run) := entry
    if bytes.size + trigger.size + run.request.size + run.binding.size > maxReplyBytes then
      throw "trigger registry reply exceeds its size limit"
    bytes := Proto.Wire.encodeBytes bytes 4 (encodeEntry entry)
    if bytes.size > maxReplyBytes then throw "trigger registry reply exceeds its size limit"
  return bytes

private def decodeReply (authority scope : ByteArray) (bytes : ByteArray) : Except String (Result × Array Entry) := do
  unless bytes.size ≤ maxReplyBytes do throw "trigger registry reply exceeds its size limit"
  let fields ← fieldsOf bytes (scopeShape ++ #[numberField 3, bytesField 4]) (some 4)
  unless getBytes fields 1 == authority && getBytes fields 2 == scope do
    throw "trigger registry reply names a different authority or scope"
  let result ← Result.read (← getNumber fields 3)
  let entries ← (fields.filter (·.number == 4)).mapM (decodeEntry ∘ Field.payload)
  return (result, entries)

private def execute (registry : ByteRegistry) (scope : ByteArray) : Command → IO (Result × Array Entry)
  | .register trigger request candidate => do
    match ← registry.ensure scope trigger request candidate with
    | .accepted run => return (.accepted, #[(trigger, run)])
    | .replayed run => return (.replayed, #[(trigger, run)])
    | .conflict => return (.conflict, #[])
    | .exhausted => return (.exhausted, #[])
  | .lookup trigger => return (.observed, (← registry.lookup scope trigger).toArray.map (trigger, ·))
  | .latest => return (.observed, (← registry.latest scope).toArray)
  | .inventory => return (.observed, ← registry.inventory scope)
  | .page after limit => return (.observed, ← registry.page scope after limit)

/-- Serve the supplied registry without adding storage policy. Failed
backend calls return an unavailable observation, including after an uncertain commit. -/
def register (server : _root_.Grpc.Server) (authority : ByteArray) (registry : ByteRegistry) : _root_.Grpc.Server :=
  (#[Method.register, .lookup, .latest, .page, .inventory]).foldl (init := server) fun listener method =>
    _root_.Grpc.Server.register listener service method.name fun bytes => do
      if bytes.size > maxRequestBytes then
        return (ByteArray.empty, .resourceExhausted "trigger registry request is too large")
      let .ok (requested, scope, command) := method.decode bytes
        | return (ByteArray.empty, .invalidArgument "invalid trigger registry request")
      unless !authority.isEmpty && requested == authority do
        return (ByteArray.empty, { code := .failedPrecondition, message := "different trigger registry authority" })
      match ← (execute registry scope command).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "trigger registry operation could not be confirmed")
      | .ok (result, entries) =>
        match encodeReply authority scope result entries with
        | .ok encoded => return (encoded, .ok)
        | .error message => return (ByteArray.empty, .resourceExhausted message)

/-- Apply the encoded receive budget before peer half-close, and require one
complete gRPC frame before handing the request to a unary operation. -/
def serveH2c (server : _root_.Grpc.Server) (config : H2.ServerConfig) : IO Unit :=
  let handler : H2.StreamHandler := server.handlerFor
  H2.Server.listen config <| Hydra.Transport.Grpc.limitUnaryRequest maxRequestBytes fun stream headers data ended sent => do
    if ended then
      let frame := Bytes.Slice.ofByteArray data
      unless (Bytes.BE.readU32 frame 1).any (fun size => size.toNat + 5 == data.size) && frame.get! 0 ≤ 1 do
        let status := _root_.Grpc.Status.invalidArgument "trigger registry requires one unary request"
        return { headers := _root_.Grpc.Metadata.trailersOnly status }
    handler stream headers data ended sent

private def headerValues (headers : Array Hpack.HeaderField) (name : String) : Array ByteArray :=
  let name := _root_.Grpc.Metadata.ascii name
  headers.filterMap fun field => if field.name == name then some field.value else none

private def unaryBody (response : H2.Response) : IO ByteArray := do
  let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
  unless status.code == .ok do
    throw (IO.userError s!"trigger registry observation unconfirmed: {status.code.toUInt32} {status.message}")
  let envelope : Except String _root_.Grpc.Compression.Algorithm := do
    unless headerValues response.headers ":status" == #[_root_.Grpc.Metadata.ascii "200"] &&
      (headerValues response.trailers ":status").isEmpty &&
      (headerValues response.headers "grpc-status").isEmpty &&
      headerValues response.trailers "grpc-status" == #[_root_.Grpc.Metadata.ascii "0"] do
      throw "trigger registry reply requires HTTP 200 and a successful grpc-status trailer"
    let #[content] := headerValues response.headers "content-type"
      | throw "trigger registry reply requires one gRPC protobuf content type"
    let some content := String.fromUTF8? content | throw "trigger registry content type is not UTF-8"
    let media := (content.takeWhile (· != ';')).trimAscii.toString.toLower
    unless media == "application/grpc" || media == "application/grpc+proto" do
      throw "trigger registry reply requires a gRPC protobuf content type"
    match headerValues response.headers "grpc-encoding" with
    | #[] => return _root_.Grpc.Compression.Algorithm.identity
    | #[value] =>
      let some encoding := String.fromUTF8? value >>= _root_.Grpc.Compression.Algorithm.parse?
        | throw "unsupported trigger registry response encoding"
      return encoding
    | _ => throw "multiple trigger registry response encodings"
  let encoding ← IO.ofExcept envelope
  let frame := Bytes.Slice.ofByteArray response.data
  unless !frame.isEmpty && frame.get! 0 ≤ 1 && (frame.get! 0 == 0 || encoding != .identity) do
    throw (IO.userError "invalid trigger registry response compression flag")
  let (payload, trailing) ← IO.ofExcept (← _root_.Grpc.Message.decodeOneIO frame true encoding maxReplyBytes)
  unless trailing.isEmpty do throw (IO.userError "trigger registry requires one unary reply")
  return payload

private def call (authority : ByteArray) (endpoint : IO Endpoint) (scope : ByteArray) (command : Command) :
    IO (Result × Array Entry) := do
  let request := encodeCommand authority scope command
  unless !authority.isEmpty && request.size ≤ maxRequestBytes do
    throw (IO.userError "empty trigger registry authority or oversized request")
  let ep ← endpoint
  let some address := Hydra.Transport.Grpc.ipv4Address? ep.host
    | throw (IO.userError "expected an IPv4 trigger registry address")
  let deadline := (← IO.monoMsNow) + ep.timeoutMs
  let response ← Hydra.Transport.Grpc.withConnectionBefore ⟨address, ep.port⟩ deadline
    (maxReceivedWireBytes := some maxReceivedWireBytes) fun connection => do
      let (stream, timeout) ← _root_.Grpc.Client.startUnaryAsync connection service command.method.name ep.host request
      let response ← H2.Client.awaitUnaryAsync connection stream timeout
      unaryBody response
  IO.ofExcept (decodeReply authority scope response)

private def validRegistration (trigger submission : ByteArray) (entry : Entry) : IO Unit := do
  unless entry.1 == trigger && entry.2.request == submission do
    throw (IO.userError "trigger registry reply changed the exact submission")

private def observed (call : IO (Result × Array Entry)) : IO (Array Entry) := do
  let (.observed, entries) ← call | throw (IO.userError "trigger registry read returned a write receipt")
  return entries

private def single (call : IO (Result × Array Entry)) : IO (Option Entry) := do
  match ← observed call with
  | #[] => return none
  | #[entry] => return some entry
  | _ => throw (IO.userError "trigger registry point read returned several receipts")

/-- Use the same backend-neutral registry interface over native gRPC. The
resolver chooses a physical listener of one trusted logical authority for
each call. Preserve that history across endpoint changes. An exception
supplies no registration result. Repeat the exact trigger to recover it. -/
def client (authority : ByteArray) (endpoint : IO Endpoint) : ByteRegistry :=
  let request := call authority endpoint
  {
    ensure := fun scope trigger submission candidate => do
      match ← request scope (.register trigger submission candidate) with
      | (.accepted, #[entry]) =>
        validRegistration trigger submission entry
        unless entry.2.binding == candidate do
          throw (IO.userError "fresh trigger registry reply changed the candidate binding")
        return .accepted entry.2
      | (.replayed, #[entry]) =>
        validRegistration trigger submission entry
        return .replayed entry.2
      | (.conflict, #[]) => return .conflict
      | (.exhausted, #[]) => return .exhausted
      | _ => throw (IO.userError "invalid trigger registry registration reply")
    lookup := fun scope trigger => do
      let entry ← single (request scope (.lookup trigger))
      entry.mapM fun (received, run) => do
        unless received == trigger do throw (IO.userError "trigger registry reply changed the trigger")
        return run
    latest := fun scope => single (request scope .latest)
    inventory := fun scope => observed (request scope .inventory)
    page := fun scope after limit => do
      let entries ← observed (request scope (.page after limit))
      unless entries.size ≤ min limit maxPageSize do
        throw (IO.userError "trigger registry returned more than the requested page")
      let mut cursor := after
      for (_, run) in entries do
        unless cursor < run.attempt.invocation do
          throw (IO.userError "trigger registry page is not ordered after the exclusive cursor")
        cursor := run.attempt.invocation
      return entries
  }

end Hydra.Controller.JobsetRunRegistry.Grpc
