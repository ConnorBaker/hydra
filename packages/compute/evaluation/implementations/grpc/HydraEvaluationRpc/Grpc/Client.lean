module

public import HydraTransport.Grpc
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluationApi.Journal
public import HydraEvaluation.JournalAuthority.Wire
public import HydraEvaluationRpc.Grpc.Generated

/-! Read a trusted journal using native unary calls. The reader and server share
the page and range codecs, method names and frame limits. Each side
independently bounds the report length and the combined source and outcome length for range reconstruction. -/

public section

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult ReportChunk)
open hydra_evaluator_v1 (PageReply PageRequest ReportChunkReply ReportChunkRequest)
open hydra_evaluator_v1 (AuthorityPageRequest AuthorityPageReply AuthorityChunkRequest AuthorityChunkReply)
open hydra_evaluator_v1 (TerminalChunkRequest TerminalChunkReply AuthorityTerminalRequest AuthorityTerminalReply)
open hydra_evaluator_v1 (RecordChunkRequest RecordChunkReply AuthorityRecordRequest AuthorityRecordReply)
open hydra_evaluator_v1 (OpenSourceChunkRequest OpenSourceChunkReply AuthorityOpenSourceRequest AuthorityOpenSourceReply)
open Proto.Wire (Field WireType)

/-- Maximum reports requested through this endpoint in one call. -/
def maxPageReports : Nat := 256

/-- Maximum size of an encoded reply in bytes. -/
def maxPageBytes : Nat := 4 * 1024 * 1024

/-- Default byte budget for reconstructing one report or the combined source
and outcome at any position. Client
and server enforce their own budgets. Neither changes ordinary page, metadata
or frame limits. A larger budget permits more range calls under one deadline. -/
def maxReportBytes : Nat := 16 * 1024 * 1024

/-- Maximum report bytes requested through one fallback call. -/
def maxChunkBytes : Nat := 1024 * 1024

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

namespace PageWire

def service : String := "hydra.evaluator.v1.ReportPages"
private def method : String := "ReadPage"
private def chunkMethod : String := "ReadReportChunk"

def maxMetadataBytes := 2 * 1024 * 1024
def maxRequestBytes : Nat := 1024

abbrev BytesResult := ReadResult ByteArray ByteArray ByteArray
abbrev BytesChunk := ReportChunk ByteArray ByteArray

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
      if seen.getD index false then throw s!"duplicate singular field {field.number}"
      seen := seen.setIfInBounds index true
      if wireType == .varint then
        let (value, _) ← Proto.Wire.decodeVarint (Bytes.Slice.ofByteArray field.payload) 0
        unless value.toNat < UInt32.size do throw s!"field {field.number} exceeds uint32"
  return fields

private def validateLimit (limit : Nat) : Except String Unit :=
  unless 0 < limit ∧ limit ≤ maxPageReports do
    throw s!"page limit must be in 1 through {maxPageReports}"

private def validateRangePosition {Header Seal : Type} (attempt : Attempt) (ordinal offset : Nat)
    (c : Journal.BlobChunk Header Seal) (message : String) : Except String Unit := do
  unless c.attempt == attempt && c.ordinal == ordinal && c.offset == offset do
    throw message

private def validRangeSlice (offset limit size : Nat) (bytes : ByteArray) : Bool :=
  offset ≤ size && bytes.size == min limit (size - offset)

private def validSnapshot (snapshot : ByteArray) : Bool :=
  0 < snapshot.size && snapshot.size ≤ 128

private def validateBoundedRange {Header Seal : Type} (attempt : Attempt) (ordinal offset limit size budget : Nat)
    (c : Journal.BlobChunk Header Seal) (snapshot : ByteArray)
    (positionMsg lengthMsg : String) : Except String Unit := do
  validateRangePosition attempt ordinal offset c positionMsg
  unless validSnapshot snapshot && size ≤ budget && validRangeSlice offset limit size c.bytes do
    throw lengthMsg

private def validateRangeWindow (offset limit budget : Nat) (message : String) : Except String Unit :=
  unless offset ≤ budget && 0 < limit && limit ≤ maxChunkBytes do
    throw message

def validateChunk (attempt : Attempt) (ordinal offset limit : Nat) (chunk : BytesChunk)
    (reconstructionBytes : Nat := maxReportBytes) :
    Except String Unit := do
  validateRangePosition attempt ordinal offset chunk
    "chunk invocation, report ordinal, or offset differs from request"
  unless chunk.size ≤ reconstructionBytes && validRangeSlice offset limit chunk.size chunk.bytes do
    throw "chunk does not supply its complete bounded byte range"
  unless chunk.source.size + chunk.terminal.elim 0 (·.outcome.size) ≤ maxMetadataBytes do
    throw "chunk source and terminal exceed their combined bound"
  if let some terminal := chunk.terminal then
    unless ordinal < terminal.reportCount do throw "report ordinal is outside the terminal count"

def validateResult (attempt : Attempt) (start limit : Nat) : BytesResult → Except String Unit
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

def decodeRequest (bytes : ByteArray) : Except String (Attempt × Nat × Nat) := do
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

def encodeReply (attempt : Attempt) (start : Nat) (result : BytesResult) : ByteArray :=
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

-- The generated encoders omit empty byte fields. Size nested entries before
-- copying any of their payloads into an encoded reply.
def fieldBytes (field length : Nat) : Nat :=
  if length == 0 then 0 else
    let key := Proto.Wire.encodeKey ByteArray.empty field .lengthDelimited
    (Proto.Wire.encodeVarint key length.toUInt64).size + length

/-- Exact size of a page carrying only the source binding. This is the
smallest page an unbound legacy Start can produce at ordinal zero. -/
def sourcePageBytes (attempt : Attempt) (start sourceBytes : Nat) : Nat :=
  (encodeReply attempt start (.page ⟨attempt, ByteArray.empty, start, #[], none⟩)).size +
    fieldBytes 6 sourceBytes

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

-- Keep ordinary page and chunk encodings inside disjoint envelopes.
inductive ReadMethod where
  | page
  | chunk
  | terminal
  | record
  | openSource

def ReadMethod.name : ReadMethod → String
  | .page => method
  | .chunk => chunkMethod
  | .terminal => "ReadTerminalChunk"
  | .record => "ReadRecordChunk"
  | .openSource => "ReadOpenSourceChunk"

def ReadMethod.qualified (kind : ReadMethod) := kind.name ++ "AtAuthority"

def ReadMethod.wrap (kind : ReadMethod) (authority : String) (request : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageRequest.encode ⟨authority, request⟩
  | .chunk => AuthorityChunkRequest.encode ⟨authority, request⟩
  | .terminal => AuthorityTerminalRequest.encode ⟨authority, request⟩
  | .record => AuthorityRecordRequest.encode ⟨authority, request⟩
  | .openSource => AuthorityOpenSourceRequest.encode ⟨authority, request⟩

def ReadMethod.unwrap (kind : ReadMethod) (bytes : ByteArray) : Except String (String × ByteArray) := do
  let (authority, request) ← match kind with
    | .page => do
      let envelope ← AuthorityPageRequest.decode bytes
      pure (envelope.authority, (← PageRequest.decode envelope.request).encode)
    | .chunk => do
      let envelope ← AuthorityChunkRequest.decode bytes
      pure (envelope.authority, (← ReportChunkRequest.decode envelope.request).encode)
    | .terminal => do
      let envelope ← AuthorityTerminalRequest.decode bytes
      pure (envelope.authority, (← TerminalChunkRequest.decode envelope.request).encode)
    | .record => do
      let envelope ← AuthorityRecordRequest.decode bytes
      pure (envelope.authority, (← RecordChunkRequest.decode envelope.request).encode)
    | .openSource => do
      let envelope ← AuthorityOpenSourceRequest.decode bytes
      pure (envelope.authority, (← OpenSourceChunkRequest.decode envelope.request).encode)
  unless validJournalLabel authority && kind.wrap authority request == bytes do
    throw "invalid authority read request"
  return (authority, request)

def ReadMethod.echo (kind : ReadMethod) (authority : String) (reply : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageReply.encode ⟨authority, reply⟩
  | .chunk => AuthorityChunkReply.encode ⟨authority, reply⟩
  | .terminal => AuthorityTerminalReply.encode ⟨authority, reply⟩
  | .record => AuthorityRecordReply.encode ⟨authority, reply⟩
  | .openSource => AuthorityOpenSourceReply.encode ⟨authority, reply⟩

private def ReadMethod.extract (kind : ReadMethod) (id : JournalAuthority.Id) (bytes : ByteArray) :
    Except String (Option String × ByteArray) := do
  let (echo, reply) ← match kind with
    | .page => do
      let wire ← AuthorityPageReply.decode bytes
      pure (wire.authority, wire.reply)
    | .chunk => do
      let wire ← AuthorityChunkReply.decode bytes
      pure (wire.authority, wire.reply)
    | .terminal => do
      let wire ← AuthorityTerminalReply.decode bytes
      pure (wire.authority, wire.reply)
    | .record => do
      let wire ← AuthorityRecordReply.decode bytes
      pure (wire.authority, wire.reply)
    | .openSource => do
      let wire ← AuthorityOpenSourceReply.decode bytes
      pure (wire.authority, wire.reply)
  unless reply.size ≤ maxPageBytes && kind.echo id.val reply == bytes do
    throw "read reply does not match the requested method and journal authority"
  return (some echo, reply)

-- Two tags, a two-byte label length and up to four bytes for the payload length.
def envelopeBytes := maxJournalLabelBytes + 8

-- Record and open source envelopes have a two-byte tag for the nested message.
def ReadMethod.allowance : ReadMethod → Nat
  | .record | .openSource => envelopeBytes + 1
  | _ => envelopeBytes

def decodeChunkRequest (bytes : ByteArray)
    (reconstructionBytes : Nat := maxReportBytes) : Except String (Attempt × Nat × Nat × Nat) := do
  discard <| singularFields bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited,
    .lengthDelimited, .varint]
  let wire ← ReportChunkRequest.decode bytes
  let attempt ← Prod.mk <$> uint64 "invocation" wire.invocation <*> uint64 "attempt" wire.attempt
  let ordinal ← natural "report ordinal" wire.ordinal
  let offset ← natural "chunk offset" wire.offset
  let limit := wire.limit.toNat
  validateRangeWindow offset limit reconstructionBytes "invalid report chunk offset or byte limit"
  return (⟨attempt.1, attempt.2⟩, ordinal, offset, limit)

def encodeChunk (chunk : BytesChunk) : ByteArray :=
  ReportChunkReply.encode ⟨toString chunk.attempt.invocation, toString chunk.attempt.number,
    toString chunk.ordinal, toString chunk.offset, toString chunk.size, chunk.source, chunk.bytes,
    chunk.terminal.elim ByteArray.empty fun terminal =>
      hydra_evaluator_v1.Terminal.encode ⟨toString terminal.reportCount, terminal.outcome⟩⟩

def decodeTerminalRequest (bytes : ByteArray) (budget : Nat) :
    Except String (Attempt × Nat × Nat × Nat) := do
  let wire ← TerminalChunkRequest.decode bytes
  unless wire.encode == bytes do throw "noncanonical terminal range request"
  let attempt : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let count ← natural "report count" wire.report_count
  let offset ← natural "terminal offset" wire.offset
  let limit := wire.limit.toNat
  validateRangeWindow offset limit budget "invalid terminal offset or byte limit"
  return (attempt, count, offset, limit)

def encodeTerminalChunk (c : Journal.TerminalChunk) : ByteArray :=
  TerminalChunkReply.encode ⟨toString c.attempt.invocation, toString c.attempt.number,
    toString c.reportCount, toString c.offset, toString c.sourceSize, toString c.outcomeSize,
    c.snapshot, c.bytes⟩

def validateTerminalChunk (attempt : Attempt) (count offset limit budget : Nat)
    (c : Journal.TerminalChunk) : Except String Unit := do
  let total := c.sourceSize + c.outcomeSize
  validateBoundedRange attempt count offset limit total budget c c.snapshot
    "terminal range position differs from request"
    "invalid terminal range length or snapshot identity"

private def decodeTerminalChunk (attempt : Attempt) (count offset budget : Nat) (bytes : ByteArray) :
    Except String Journal.TerminalChunk := do
  let wire ← TerminalChunkReply.decode bytes
  let c : Journal.TerminalChunk :=
    ⟨⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩,
      ← natural "report count" wire.report_count, ← natural "terminal offset" wire.offset,
      ⟨← natural "source size" wire.source_size, ← natural "outcome size" wire.outcome_size,
        wire.snapshot⟩, none, wire.payload⟩
  validateTerminalChunk attempt count offset maxChunkBytes budget c
  unless encodeTerminalChunk c == bytes do throw "noncanonical terminal range"
  return c

private def component : Journal.RecordField → UInt32
  | .source => 1
  | .report => 2
  | .outcome => 3

private def recordField : UInt32 → Except String Journal.RecordField
  | 1 => pure .source
  | 2 => pure .report
  | 3 => pure .outcome
  | _ => throw "invalid record component"

def decodeRecordRequest (bytes : ByteArray) (budget : Nat) :
    Except String (Attempt × Nat × Journal.RecordField × Nat × Nat) := do
  let wire ← RecordChunkRequest.decode bytes
  unless wire.encode == bytes do throw "noncanonical record range request"
  let attempt : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let ordinal ← natural "report ordinal" wire.ordinal
  let offset ← natural "record component offset" wire.offset
  let limit := wire.limit.toNat
  validateRangeWindow offset limit budget "invalid record offset or byte limit"
  return (attempt, ordinal, ← recordField wire.component, offset, limit)

def encodeRecordChunk (c : Journal.RecordChunk) : ByteArray :=
  RecordChunkReply.encode ⟨toString c.attempt.invocation, toString c.attempt.number,
    toString c.ordinal, component c.field, toString c.offset, toString c.sourceSize,
    toString c.reportSize, c.snapshot, c.terminal.elim "" (toString ·.reportCount),
    c.terminal.elim "" (toString ·.outcomeSize), c.terminal.elim ByteArray.empty (·.snapshot), c.bytes⟩

def validateRecordChunk (attempt : Attempt) (ordinal : Nat) (field : Journal.RecordField)
    (offset limit budget : Nat) (c : Journal.RecordChunk) : Except String Unit := do
  validateRangePosition attempt ordinal offset c "record range position differs from request"
  unless c.field == field do
    throw "record range position differs from request"
  let some size := c.size? | throw "missing record outcome"
  unless validSnapshot c.snapshot && c.reportSize ≤ budget &&
      c.sourceSize + c.terminal.elim 0 (·.outcomeSize) ≤ budget &&
      validRangeSlice offset limit size c.bytes do
    throw "invalid record range length or snapshot identity"
  if let some marker := c.terminal then
    unless ordinal < marker.reportCount && validSnapshot marker.snapshot do
      throw "invalid record terminal"

private def decodeRecordChunk (attempt : Attempt) (ordinal : Nat) (field : Journal.RecordField)
    (offset budget : Nat) (bytes : ByteArray) : Except String Journal.RecordChunk := do
  let wire ← RecordChunkReply.decode bytes
  let terminal ← if wire.report_count.isEmpty then pure none else do
    pure (some (⟨← natural "report count" wire.report_count, ← natural "outcome size" wire.outcome_size,
      wire.outcome_snapshot⟩ : Journal.RecordSeal))
  let c : Journal.RecordChunk :=
    ⟨⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩,
      ← natural "report ordinal" wire.ordinal, ← natural "record offset" wire.offset,
      ⟨← recordField wire.component, ← natural "source size" wire.source_size,
        ← natural "report size" wire.report_size, wire.snapshot⟩, terminal, wire.payload⟩
  validateRecordChunk attempt ordinal field offset maxChunkBytes budget c
  unless encodeRecordChunk c == bytes do throw "noncanonical record range"
  return c

def decodeOpenSourceRequest (bytes : ByteArray) (budget : Nat) :
    Except String (Attempt × Nat × Nat × Nat) := do
  let wire ← OpenSourceChunkRequest.decode bytes
  unless wire.encode == bytes do throw "noncanonical open source request"
  let attempt : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let next ← natural "next ordinal" wire.next_ordinal
  let offset ← natural "source offset" wire.offset
  let limit := wire.limit.toNat
  validateRangeWindow offset limit budget "invalid open source offset or byte limit"
  return (attempt, next, offset, limit)

def encodeOpenSourceChunk (c : Journal.OpenSourceChunk) : ByteArray :=
  OpenSourceChunkReply.encode ⟨toString c.attempt.invocation, toString c.attempt.number,
    toString c.nextOrdinal, toString c.offset, toString c.sourceSize, c.snapshot, c.bytes⟩

def validateOpenSourceChunk (attempt : Attempt) (next offset limit budget : Nat)
    (c : Journal.OpenSourceChunk) : Except String Unit := do
  validateBoundedRange attempt next offset limit c.sourceSize budget c c.snapshot
    "open source position differs from request"
    "invalid open source range length or snapshot identity"

private def decodeOpenSourceChunk (attempt : Attempt) (next offset budget : Nat) (bytes : ByteArray) :
    Except String Journal.OpenSourceChunk := do
  let wire ← OpenSourceChunkReply.decode bytes
  let c : Journal.OpenSourceChunk :=
    ⟨⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩,
      ← natural "next ordinal" wire.next_ordinal, ← natural "source offset" wire.offset,
      ⟨← natural "source size" wire.source_size, wire.snapshot⟩, none, wire.payload⟩
  validateOpenSourceChunk attempt next offset maxChunkBytes budget c
  unless encodeOpenSourceChunk c == bytes do throw "noncanonical open source range"
  return c

end PageWire

open PageWire

private structure ReadEnv where
  endpoint : Endpoint
  deadline : Nat
  authority : Option JournalAuthority.Id := none

private abbrev ReadM := ReaderT ReadEnv (ExceptT ReadError IO)

private def liftReadIO (act : IO (Except ReadError α)) : ReadM α :=
  fun _ => ExceptT.mk act

private def liftInvalidReply (x : Except String α) : ReadM α :=
  liftReadIO (pure (x.mapError ReadError.invalidReply))

private def mapTransportError (act : IO (Except ReadError α)) : IO (Except ReadError α) := do
  match ← act.toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok result => return result

-- Charge both the receive loop and the socket to the same wire budget.
-- The allowance covers framing, control traffic and compression overhead.
private def readUnaryM (rpc : String) (request : ByteArray) (maxReplyBytes : Nat) : ReadM ByteArray := do
  let env ← read
  let wireBytes := maxReplyBytes + 65536
  let call : IO (Except ReadError ByteArray) :=
    env.endpoint.withResponseBefore env.deadline service rpc request wireBytes fun response =>
      ExceptT.run do
        let result ← ExceptT.mk (do
          match ← (Hydra.Transport.Grpc.unaryResult maxReplyBytes response).toBaseIO with
          | .error cause => return .error (.invalidReply cause.toString)
          | .ok result => return .ok result)
        unless result.status.code == .ok do throw (.status result.status)
        return result.message
  liftReadIO (mapTransportError call)

def readUnary (endpoint : Endpoint) (deadline : Nat) (rpc : String)
    (request : ByteArray) (maxReplyBytes : Nat) : IO (Except ReadError ByteArray) :=
  (readUnaryM rpc request maxReplyBytes).run ⟨endpoint, deadline, none⟩

private def callReadM (kind : ReadMethod) (request : ByteArray) : ReadM (Option String × ByteArray) := do
  if request.size > maxRequestBytes then throw (.invalidRequest "journal request is too large")
  let env ← read
  match env.authority with
  | none =>
    return (none, ← readUnaryM kind.name request maxPageBytes)
  | some label =>
    let bytes ← readUnaryM kind.qualified (kind.wrap label.val request) (maxPageBytes + kind.allowance)
    liftInvalidReply (kind.extract label bytes)

def callRead (endpoint : Endpoint) (deadline : Nat) (kind : ReadMethod) (authority : Option JournalAuthority.Id)
    (request : ByteArray) : IO (Except ReadError (Option String × ByteArray)) :=
  (callReadM kind request).run ⟨endpoint, deadline, authority⟩

private def decodeChunk (attempt : Attempt) (ordinal offset limit : Nat) (bytes : ByteArray)
    (reconstructionBytes : Nat) :
    Except String BytesChunk := do
  let fields ← singularFields bytes (Array.replicate 8 .lengthDelimited)
  let reply ← ReportChunkReply.decode bytes
  let actual : Attempt ← (do
    return ⟨← uint64 "invocation" reply.invocation, ← uint64 "attempt" reply.attempt⟩)
  let terminal ← if fields.any (·.number == 8) then do
    discard <| singularFields reply.terminal #[.lengthDelimited, .lengthDelimited]
    let marker ← hydra_evaluator_v1.Terminal.decode reply.terminal
    pure (some (⟨← natural "terminal report count" marker.report_count, marker.outcome⟩ : Journal.Terminal ByteArray))
  else pure none
  let chunk : BytesChunk := ⟨actual, ← natural "report ordinal" reply.ordinal,
    ← natural "chunk offset" reply.offset, ⟨← natural "report byte size" reply.report_size, reply.source⟩,
    terminal, reply.payload⟩
  validateChunk attempt ordinal offset limit chunk reconstructionBytes
  return chunk

private def readChunkM (attempt : Attempt) (ordinal offset : Nat)
    (reconstructionBytes : Nat) : ReadM ReportRanges.Fragment := do
  let env ← read
  let request := ReportChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString ordinal, toString offset, maxChunkBytes.toUInt32⟩
  let (echo, bytes) ← callReadM .chunk request
  let chunk ← liftInvalidReply (decodeChunk attempt ordinal offset maxChunkBytes bytes reconstructionBytes)
  if env.authority.isSome && encodeChunk chunk != bytes then throw (.invalidReply "noncanonical report range")
  return ⟨echo, chunk⟩

private def readChunk (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal offset : Nat)
    (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat) : IO (Except ReadError ReportRanges.Fragment) :=
  (readChunkM attempt ordinal offset reconstructionBytes).run ⟨endpoint, deadline, authority⟩

/-- Retry a qualified suffix once on an observed UNAVAILABLE status. The
caller binds the endpoint, authority, attempt, ordinal and absolute deadline
in the read action. Neither failure nor retry advances the byte position. -/
def retryRange (authority : Option JournalAuthority.Id)
    (read : Nat → IO (Except ReadError ReportRanges.Fragment)) (offset : Nat) :
    IO (Except ReadError ReportRanges.Fragment) := do
  let first ← read offset
  match first with
  | .error (.status status) =>
    if authority.isSome && offset > 0 && status.code == .unavailable then
      read offset
    else pure first
  | _ => pure first

/-- At least one request observes the size, even for an empty report. -/
def rangeFuel (reconstructionBytes : Nat) : Nat :=
  max 1 ((reconstructionBytes + maxChunkBytes - 1) / maxChunkBytes)

private def readRangesM (attempt : Attempt) (ordinal : Nat)
    (reconstructionBytes : Nat) :
    ReaderT ReadEnv (ExceptT (Nat × ReadError) IO) (Option String × BytesResult) := do
  let env ← read
  let request : ReportRanges.Request := ⟨env.authority.map (·.val), attempt, ordinal, maxChunkBytes⟩
  let read := retryRange env.authority fun offset =>
    (readChunkM attempt ordinal offset reconstructionBytes).run env
  fun _ => ExceptT.mk (ReportRanges.pull request (rangeFuel reconstructionBytes)
    (fun offset => do return (← read offset).mapError (offset, ·))
    (fun msg => (0, .invalidReply msg)))

/- Recover exactly one report under the original read deadline. Each range
echoes the original identity and metadata. A seal first seen on a later range
leaves the page at its original unsealed observation. -/
def readRanges (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat) : IO (Except (Nat × ReadError) (Option String × BytesResult)) :=
  ExceptT.run ((readRangesM attempt ordinal reconstructionBytes).run ⟨endpoint, deadline, authority⟩)

private def openSourceCallM (attempt : Attempt) (start offset budget : Nat)
    (absent : _root_.Grpc.Status) : ReadM (Option String × Journal.OpenSourceChunk) := do
  let request := OpenSourceChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString start, toString offset, maxChunkBytes.toUInt32⟩
  let (echo, bytes) ←
    try callReadM .openSource request
    catch
    | .status rpc =>
      let unsupported := offset == 0 && (rpc.code == .unimplemented || rpc.code == .notFound)
      throw (.status (if unsupported then absent else rpc))
    | err => throw err
  let chunk ← liftInvalidReply (decodeOpenSourceChunk attempt start offset budget bytes)
  return (echo, chunk)

private def readOpenSourceStep (env : ReadEnv) (attempt : Attempt) (start budget : Nat)
    (absent : _root_.Grpc.Status) (s : Journal.PullSession (Option ReportRanges.Header)) :
    IO (Except ReadError (Sum (Journal.PullSession (Option ReportRanges.Header))
      (Option String × BytesResult))) := do
  let position : ReportRanges.Request := ⟨env.authority.map (·.val), attempt, start, maxChunkBytes⟩
  let session : ReportRanges.Session position := ⟨s.header, s.bytes, none⟩
  let offset := session.bytes.size
  match ← (openSourceCallM attempt start offset budget absent).run env with
  | .error failure => return .error failure
  | .ok (echo, c) =>
    let some next := session.accept ⟨echo, ⟨c.attempt, c.nextOrdinal, c.offset,
        ⟨c.sourceSize, c.snapshot⟩, none, c.bytes⟩⟩
      | return .error (.invalidReply "inconsistent open source ranges")
    if next.bytes.size == c.sourceSize then
      return .ok (.inr (echo, .page ⟨attempt, next.bytes, start, #[], none⟩))
    return .ok (.inl ⟨next.header, next.bytes⟩)

/-- An empty open page may overflow as the decimal cursor grows. Only a
complete set of source slices at the same frontier supplies this observation.
A peer without the method retains its original refusal. -/
def readOpenSource (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status) :
    IO (Except ReadError (Option String × BytesResult)) :=
  Journal.PullSession.pull (rangeFuel budget) (Journal.PullSession.start none)
    (.invalidReply "open source range budget exhausted")
    (readOpenSourceStep ⟨endpoint, deadline, authority⟩ attempt start budget absent)

/-- Only a complete terminal payload yields a page. Split the combined bytes
at the source boundary checked throughout this pull. -/
def terminalPage? (attempt : Attempt) (count : Nat) (last : Journal.TerminalChunk)
    (combined : ByteArray) : Option BytesResult :=
  let total := last.sourceSize + last.outcomeSize
  if combined.size == total then
    let marker : Journal.Terminal ByteArray := ⟨count, combined.extract last.sourceSize total⟩
    some (.page ⟨attempt, combined.extract 0 last.sourceSize, count, #[], some marker⟩)
  else none

private def readTerminalStep (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status)
    (s : Journal.PullSession (Option ReportRanges.Header × Option Nat)) :
    IO (Except ReadError (Sum (Journal.PullSession (Option ReportRanges.Header × Option Nat))
      (Option String × BytesResult))) := do
  let position : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  let session : ReportRanges.Session position := ⟨s.header.1, s.bytes, none⟩
  let boundary := s.header.2
  let offset := session.bytes.size
  let request := TerminalChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString start, toString offset, maxChunkBytes.toUInt32⟩
  match ← callRead endpoint deadline .terminal authority request with
  | .error (.status rpc) =>
    if offset == 0 && rpc.code == .notFound then
      return (← readOpenSource endpoint deadline attempt start authority budget rpc).map .inr
    return .error (.status (if offset == 0 && rpc.code == .unimplemented then absent else rpc))
  | .error failure => return .error failure
  | .ok (echo, bytes) =>
    match decodeTerminalChunk attempt start offset budget bytes with
    | .error message => return .error (.invalidReply message)
    | .ok c =>
      if boundary.any (· != c.sourceSize) then return .error (.invalidReply "terminal split changed")
      let total := c.sourceSize + c.outcomeSize
      let some next := session.accept ⟨echo, ⟨c.attempt, c.reportCount, c.offset,
          ⟨total, c.snapshot⟩, none, c.bytes⟩⟩
        | return .error (.invalidReply "inconsistent terminal ranges")
      if let some page := terminalPage? attempt start c next.bytes then
        return .ok (.inr (echo, page))
      return .ok (.inl ⟨(next.header, some c.sourceSize), next.bytes⟩)

/-- Recover only the empty sealed page at the requested ordinal. The session
pins the snapshot identifier and total length while the split pins both
component lengths. A peer without this method retains its original refusal. -/
def readTerminal (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status) :
    IO (Except ReadError (Option String × BytesResult)) :=
  Journal.PullSession.pull (rangeFuel budget)
    (Journal.PullSession.start ((none : Option ReportRanges.Header), (none : Option Nat)))
    (.invalidReply "terminal range budget exhausted")
    (readTerminalStep endpoint deadline attempt start authority budget absent)

/-- Only the marker from the first source slice contributes to the page. -/
def recordPage (attempt : Attempt) (start : Nat) (initial : Option Journal.RecordSeal)
    (source report outcome : ByteArray) : BytesResult :=
  let terminal : Option (Journal.Terminal ByteArray) := initial.map fun marker => ⟨marker.reportCount, outcome⟩
  .page ⟨attempt, source, start, #[⟨start, report⟩], terminal⟩

/-- Metadata shared across the three component cursors. The marker
at byte zero determines the page. A seal first seen later still binds
all subsequent ranges. -/
structure RecordHeader where
  identity : Option (Nat × Nat × ByteArray) := none
  initial : Option Journal.RecordSeal := none
  observed : Option Journal.RecordSeal := none

def RecordHeader.advance (h : RecordHeader) (c : Journal.RecordChunk) : Except ReadError RecordHeader :=
  let pair := (c.sourceSize, c.reportSize, c.snapshot)
  if h.identity.isSome && h.identity != some pair then
    .error (.invalidReply "record identity changed")
  else if h.observed.isSome && h.observed != c.terminal then
    .error (.invalidReply "record seal disappeared or changed")
  else
    .ok ⟨some pair, if h.identity.isNone then c.terminal else h.initial, c.terminal⟩

private def readComponentCallM (attempt : Attempt) (start budget : Nat)
    (refused : _root_.Grpc.Status) (field : Journal.RecordField) (offset : Nat)
    (header : RecordHeader) : ReadM (RecordHeader × Option String × Journal.RecordChunk × Nat) := do
  let request := RecordChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString start, component field, toString offset, maxChunkBytes.toUInt32⟩
  let (echo, bytes) ←
    try callReadM .record request
    catch
    | .status rpc =>
      throw (.status (if header.identity.isNone && rpc.code == .unimplemented then refused else rpc))
    | err => throw err
  let c ← liftInvalidReply (decodeRecordChunk attempt start field offset budget bytes)
  let updated ← liftReadIO (pure (header.advance c))
  let some size := c.size? | throw (.invalidReply "missing outcome")
  return (updated, echo, c, size)

private def readComponentStep (env : ReadEnv) (attempt : Attempt) (start budget : Nat)
    (refused : _root_.Grpc.Status) (field : Journal.RecordField)
    (s : Journal.PullSession (Option ReportRanges.Header × RecordHeader)) :
    IO (Except ReadError (Sum (Journal.PullSession (Option ReportRanges.Header × RecordHeader))
      (RecordHeader × ByteArray))) := do
  let position : ReportRanges.Request := ⟨env.authority.map (·.val), attempt, start, maxChunkBytes⟩
  let session : ReportRanges.Session position := ⟨s.header.1, s.bytes, none⟩
  let offset := session.bytes.size
  match ← (readComponentCallM attempt start budget refused field offset s.header.2).run env with
  | .error failure => return .error failure
  | .ok (updated, echo, c, size) =>
    let some next := session.accept ⟨echo, ⟨c.attempt, c.ordinal, offset,
        ⟨size, c.snapshot⟩, none, c.bytes⟩⟩
      | return .error (.invalidReply "inconsistent record component")
    if next.bytes.size == size then return .ok (.inr (updated, next.bytes))
    return .ok (.inl ⟨(next.header, updated), next.bytes⟩)

def readComponent (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (refused : _root_.Grpc.Status)
    (field : Journal.RecordField) (header : RecordHeader) : IO (Except ReadError (RecordHeader × ByteArray)) :=
  Journal.PullSession.pull (rangeFuel budget)
    (Journal.PullSession.start ((none : Option ReportRanges.Header), header))
    (.invalidReply "record range budget exhausted")
    (readComponentStep ⟨endpoint, deadline, authority⟩ attempt start budget refused field)

private def readRecordM (attempt : Attempt) (start budget : Nat)
    (refused : _root_.Grpc.Status) : ReadM (Option String × BytesResult) := do
  let env ← read
  let readField field header :=
    liftReadIO (readComponent env.endpoint env.deadline attempt start env.authority budget refused field header)
  let (first, source) ← readField .source {}
  let (second, report) ← readField .report first
  let outcome ← if first.initial.isNone then pure ByteArray.empty else do
    let (_, outcome) ← readField .outcome second
    pure outcome
  return (env.authority.map (·.val), recordPage attempt start first.initial source report outcome)

/-- Read each component at its own byte cursor, with one position and
snapshot across all three. A later seal must remain consistent, but only
a seal at source offset zero contributes an outcome to this page. -/
def readRecord (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (refused : _root_.Grpc.Status) :
    IO (Except ReadError (Option String × BytesResult)) :=
  (readRecordM attempt start budget refused).run ⟨endpoint, deadline, authority⟩

private def readPageFallbackM (attempt : Attempt) (start reconstructionBytes : Nat)
    (status : _root_.Grpc.Status) : ReadM (Option String × BytesResult) := do
  let env ← read
  let pulled ← (liftM (m := IO) (ExceptT.run ((readRangesM attempt start reconstructionBytes).run env)) : ReadM _)
  match pulled with
  | .ok recovered => return recovered
  | .error (offset, .status rpc) =>
    if offset == 0 && rpc.code == .resourceExhausted then
      readRecordM attempt start reconstructionBytes rpc
    else if offset == 0 && rpc.code == .notFound then
      liftReadIO (readTerminal env.endpoint env.deadline attempt start env.authority reconstructionBytes rpc)
    else throw (.status (if env.authority.isNone && rpc.code == .unimplemented then status else rpc))
  | .error (_, failure) => throw failure

private def decodePageReplyM (attempt : Attempt) (start requested : Nat)
    (echo : Option String) (bytes : ByteArray) : ReadM (Option String × BytesResult) := do
  let env ← read
  let result ← liftInvalidReply (decodeReply attempt start requested bytes)
  if env.authority.isSome && encodeReply attempt start result != bytes then
    throw (.invalidReply "noncanonical journal page")
  return (echo, result)

/-- Read one page over a native Lean channel. The journal source is returned
for binding checks by the caller. A server can return a smaller contiguous
prefix. Retry `RESOURCE_EXHAUSTED` at the same offset with a smaller limit
for peers that cannot pack a prefix. A retained report that cannot fit alone
can be recovered through bounded report ranges. On refusal at byte zero,
a peer may offer separate source, report and outcome ranges. At the exclusive
end a peer may supply a sealed page or the open source alone. Every retry and range keeps
the same deadline and authority. A guarded read never retries a legacy method. -/
private def readPageWith (endpoint : Endpoint) (attempt : Attempt) (start limit : Nat)
    (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat) : IO (Except ReadError (Option String × BytesResult)) := do
  if let .error message := validateLimit limit then return .error (.invalidRequest message)
  let deadline ← endpoint.deadline
  let env : ReadEnv := ⟨endpoint, deadline, authority⟩
  let mut requested := limit
  repeat
    match ← callRead endpoint deadline .page authority (encodeRequest attempt start requested) with
    | .error (.status status) =>
      unless status.code == .resourceExhausted do return .error (.status status)
      if requested > 1 then
        requested := requested / 2
      else
        return ← (readPageFallbackM attempt start reconstructionBytes status).run env
    | .error cause => return .error cause
    | .ok (echo, bytes) =>
      return ← (decodePageReplyM attempt start requested echo bytes).run env

/-- Recover a legacy report in bounded ranges under one deadline. -/
def readRetainedReport (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except ReadError (ReadResult ByteArray ByteArray ByteArray)) := do
  return ((← readRanges endpoint deadline attempt ordinal none reconstructionBytes).mapError Prod.snd).map Prod.snd

/-- An ordinary page read without a journal identity check. -/
def readPage (endpoint : Endpoint) (attempt : Attempt) (start limit : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except ReadError (ReadResult ByteArray ByteArray ByteArray)) := do
  return (← readPageWith endpoint attempt start limit none reconstructionBytes).map Prod.snd

/-- Check the authority on every successful page and every range of a
reconstructed report, all under the same deadline. Never retry a legacy method. -/
def readPageAtAuthority (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Attempt)
    (start limit : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except ReadError (JournalAuthority.Receipt id (ReadResult ByteArray ByteArray ByteArray))) :=
  ExceptT.run do
    let (echo, page) ← ExceptT.mk (readPageWith endpoint attempt start limit (some id) reconstructionBytes)
    let some label := echo | throw (.invalidReply "missing journal identity")
    ExceptT.mk (pure ((JournalAuthority.Wire.checked id label page).mapError .invalidReply))

private def readOrThrow (read : IO (Except ReadError α)) : IO α := do
  match ← read with
  | .ok page => return page
  | .error (.transport cause) => throw cause
  | .error failure => throw (IO.userError failure.message)

/-- Expose the ordinary endpoint as an unqualified journal reader. -/
def reader (endpoint : Endpoint)
    (reconstructionBytes : Nat := maxReportBytes) : Reader ByteArray ByteArray ByteArray :=
  ⟨fun attempt start limit => readOrThrow (readPage endpoint attempt start limit reconstructionBytes)⟩

/-- Keep the journal identity indexed through selection of the checked reader. -/
def readerAtAuthority (endpoint : Endpoint) (id : JournalAuthority.Id)
    (reconstructionBytes : Nat := maxReportBytes) : JournalAuthority.Reader id :=
  JournalAuthority.Wire.ofChecked id fun attempt start limit =>
    readOrThrow (readPageAtAuthority endpoint id attempt start limit reconstructionBytes)

end Hydra.Evaluator.Grpc
