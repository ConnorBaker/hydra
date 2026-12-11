import Grpc.Channel
import Grpc.Server
import Hydra.Evaluator.Journal
import Hydra.Evaluator.Grpc.Generated

/-! A unary gRPC adapter for a trusted evaluation report journal. -/

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult)
open hydra_evaluator_v1 (PageReply PageRequest)
open Proto.Wire (Field WireType)

private def service : String := "hydra.evaluator.v1.ReportPages"
private def method : String := "ReadPage"

/-- Maximum reports requested through this endpoint in one call. -/
def maxPageReports : Nat := 256

/-- Maximum size of an encoded reply in bytes. -/
def maxPageBytes : Nat := 4 * 1024 * 1024

private def maxRequestBytes : Nat := 1024

/-- Failures that supply no journal page or terminal observation. -/
inductive ReadError where
  | invalidRequest (message : String)
  | transport (cause : IO.Error)
  | status (status : _root_.Grpc.Status)
  | invalidReply (message : String)

/-- Describe a failed call without discarding its classification at the interface. -/
def ReadError.message : ReadError → String
  | .invalidRequest message => message
  | .transport cause => cause.toString
  | .status rpc => s!"gRPC status {rpc.code.toUInt32}: {rpc.message}"
  | .invalidReply message => message

private abbrev BytesResult := ReadResult ByteArray ByteArray ByteArray

private def natural (label value : String) : Except String Nat := do
  unless value.utf8ByteSize ≤ maxRequestBytes do throw s!"{label} is too long"
  let some n := value.toNat? | throw s!"{label} requires an unsigned decimal integer"
  unless toString n == value do throw s!"{label} requires canonical decimal notation"
  return n

private def uint64 (label value : String) : Except String UInt64 := do
  let n ← natural label value
  unless n < UInt64.size do throw s!"{label} exceeds the invocation identifier range"
  return n.toUInt64

/-- Validate singular envelope fields before using the generated scalar codecs.
Unknown field numbers remain available for protocol extensions. -/
private def singularFields (bytes : ByteArray) (types : Array WireType) : Except String (Array Field) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  let mut seen := Array.replicate types.size false
  for field in fields do
    unless field.number > 0 do throw "invalid protobuf field number"
    let index := field.number - 1
    if let some wireType := types[index]? then
      unless field.wireType == wireType do throw s!"wrong wire type for field {field.number}"
      if seen[index]! then throw s!"duplicate singular field {field.number}"
      seen := seen.set! index true
      if wireType == .varint then
        let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
        unless value.toNat < UInt32.size do throw s!"field {field.number} exceeds uint32"
  return fields

private def validateLimit (limit : Nat) : Except String Unit :=
  unless 0 < limit ∧ limit ≤ maxPageReports do
    throw s!"page limit must be in 1 through {maxPageReports}"

private def validateResult (attempt : Attempt) (start limit : Nat) : BytesResult → Except String Unit
  | .unknown => pure ()
  | .offsetAhead next => unless next < start do throw "offset-ahead boundary must precede start"
  | .expired first => unless start < first do throw "retained boundary must follow an expired start"
  | .page page => do
    unless page.attempt == attempt && page.start == start do throw "page identity or start differs from request"
    unless page.reports.size ≤ limit do throw "page exceeds the requested report limit"
    let mut ordinal := start
    for report in page.reports do
      unless report.ordinal == ordinal do throw "report ordinals are not contiguous"
      ordinal := ordinal + 1
    if let some terminal := page.terminal then
      unless ordinal ≤ terminal.reportCount do throw "page extends beyond terminal report count"
      if page.reports.isEmpty && start < terminal.reportCount then
        throw "empty terminal page leaves retained reports unread"

private def encodeRequest (attempt : Attempt) (start limit : Nat) : ByteArray :=
  PageRequest.encode ⟨toString attempt.invocation, toString attempt.number, toString start, limit.toUInt32⟩

private def decodeRequest (bytes : ByteArray) : Except String (Attempt × Nat × Nat) := do
  discard <| singularFields bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .varint]
  let wire ← PageRequest.decode bytes
  let invocation ← uint64 "invocation" wire.invocation
  let attempt ← uint64 "attempt" wire.attempt
  let start ← natural "start" wire.start
  let limit := wire.limit.toNat
  validateLimit limit
  return (⟨invocation, attempt⟩, start, limit)

/- The pinned generator supplies the scalar and nested-message codecs. `ReportBatch`
   has a repeated field, which the generator exposes as raw bytes in its parent. -/
private def encodeReports (reports : Array (Journal.ReportAt ByteArray)) : ByteArray :=
  reports.foldl (init := ByteArray.empty) fun bytes entry =>
    Proto.Wire.encodeBytes bytes 1 (hydra_evaluator_v1.ReportAt.encode ⟨toString entry.ordinal, entry.report⟩)

private def decodeReports (bytes : ByteArray) (limit : Nat) : Except String (Array (Journal.ReportAt ByteArray)) := do
  let fields ← Proto.Wire.decodeFields (Bytes.Slice.ofByteArray bytes)
  if fields.any (fun field => field.number == 0 ||
      (field.number == 1 && field.wireType != .lengthDelimited)) then
    throw "invalid report batch entry"
  let reports := Proto.Wire.fieldBytesMany fields 1
  unless reports.size ≤ limit do throw "page exceeds the requested report limit"
  reports.mapM fun entry => do
    discard <| singularFields entry #[.lengthDelimited, .lengthDelimited]
    let wire ← hydra_evaluator_v1.ReportAt.decode entry
    return ⟨← natural "report ordinal" wire.ordinal, wire.payload⟩

private def encodeReply (attempt : Attempt) (start : Nat) (result : BytesResult) : ByteArray :=
  let common : PageReply := {
    invocation := toString attempt.invocation
    attempt := toString attempt.number
    start := toString start
  }
  PageReply.encode <| match result with
  | .unknown => { common with disposition := 1 }
  | .offsetAhead next => { common with disposition := 2, boundary := toString next }
  | .expired first => { common with disposition := 3, boundary := toString first }
  | .page page =>
    { common with
      disposition := 4
      source := page.source
      reports := encodeReports page.reports
      terminal := page.terminal.elim ByteArray.empty fun terminal =>
        hydra_evaluator_v1.Terminal.encode ⟨toString terminal.reportCount, terminal.outcome⟩ }

private def decodeReply (attempt : Attempt) (start limit : Nat) (bytes : ByteArray) : Except String BytesResult := do
  let fields ← singularFields bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited, .varint,
    .lengthDelimited, .lengthDelimited, .lengthDelimited, .lengthDelimited]
  let reply ← PageReply.decode bytes
  unless reply.invocation == toString attempt.invocation && reply.attempt == toString attempt.number &&
      reply.start == toString start do
    throw "reply identity or start differs from request"
  let hasField := fun number => fields.any (fun field => field.number == number)
  if reply.disposition != 4 && (hasField 6 || hasField 7 || hasField 8) then
    throw "non-page reply contains report, source, or terminal fields"
  let result ← match reply.disposition.toNat with
    | 1 =>
      if hasField 5 then throw "unknown invocation reply contains a boundary"
      else pure .unknown
    | 2 => pure (.offsetAhead (← natural "retained next ordinal" reply.boundary))
    | 3 => pure (.expired (← natural "first retained ordinal" reply.boundary))
    | 4 => do
      if hasField 5 then throw "page reply contains a non-page boundary"
      let terminal ← if hasField 8 then do
        discard <| singularFields reply.terminal #[.lengthDelimited, .lengthDelimited]
        let wire ← hydra_evaluator_v1.Terminal.decode reply.terminal
        pure (some (⟨← natural "terminal report count" wire.report_count, wire.outcome⟩))
      else pure none
      pure (.page { attempt, source := reply.source, start, reports := ← decodeReports reply.reports limit, terminal })
    | _ => throw "unrecognized page disposition"
  validateResult attempt start limit result
  return result

private def payloadBytes : BytesResult → Nat
  | .page page => page.reports.foldl (fun n report => n + report.report.size)
      (page.source.size + (page.terminal.elim 0 (·.outcome.size)))
  | _ => 0

/-- Serve reusable page reads from an already-authorized journal. A page can
contain a terminal marker while more committed reports remain beyond this range.
The peer must send one request message for a unary call. The pinned server
exposes only the first decoded request to this adapter. -/
def register (base : _root_.Grpc.Server) (reader : Reader ByteArray ByteArray ByteArray) :
    _root_.Grpc.Server :=
  _root_.Grpc.Server.register base service method fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "page request is too large")
    match decodeRequest request with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, start, limit) =>
      match ← (reader.readPage attempt start limit).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "journal read failed")
      | .ok result =>
        match validateResult attempt start limit result with
        | .error message => return (ByteArray.empty, .internal message)
        | .ok () =>
          if payloadBytes result > maxPageBytes then
            return (ByteArray.empty, .resourceExhausted "page reply is too large")
          let bytes := encodeReply attempt start result
          if bytes.size > maxPageBytes then
            return (ByteArray.empty, .resourceExhausted "page reply is too large")
          return (bytes, .ok)

private def confirmedSuccess (result : _root_.Grpc.CallResult) : Bool :=
  let name := _root_.Grpc.Metadata.ascii "grpc-status"
  let status := result.trailers.filterMap fun field => if field.name == name then some field.value else none
  status == #[_root_.Grpc.Metadata.ascii "0"]

/-- Read one page over a native Lean channel. The journal source is returned
for binding checks by the caller. A failed call supplies no page or offset change.
The peer must send one response message for a successful unary call. The pinned
channel exposes only the first decoded message to this adapter. -/
def readPage (channel : _root_.Grpc.Channel) (attempt : Attempt) (start limit : Nat) :
    IO (Except ReadError (ReadResult ByteArray ByteArray ByteArray)) := do
  match validateLimit limit with
  | .error message => return .error (.invalidRequest message)
  | .ok () =>
    let request := encodeRequest attempt start limit
    if request.size > maxRequestBytes then return .error (.invalidRequest "page request is too large")
    match ← (_root_.Grpc.Channel.unary channel service method request).toBaseIO with
    | .error cause => return .error (.transport cause)
    | .ok result =>
      unless result.status.code == .ok do return .error (.status result.status)
      unless confirmedSuccess result do return .error (.invalidReply "successful call requires grpc-status trailers")
      if result.message.size > maxPageBytes then return .error (.invalidReply "page reply is too large")
      return (decodeReply attempt start limit result.message).mapError .invalidReply

end Hydra.Evaluator.Grpc
