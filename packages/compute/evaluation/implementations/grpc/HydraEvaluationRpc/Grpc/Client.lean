module

public import HydraTransport.Grpc
public import HydraTransport.Proto.Strict
public import HydraEvaluationRpc.Grpc.Endpoint
public import HydraEvaluation.ReportRanges.Reader
public import HydraEvaluationApi.Journal
public import HydraEvaluation.JournalAuthority.Wire
public import HydraEvaluationRpc.Grpc.Generated

/-! Read a trusted journal using native unary calls. The reader and server share
the page and blob range codecs, method names and frame limits. Each side
independently bounds the report length and the combined source and outcome length for range reconstruction. -/

public section

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult ReportChunk)
open hydra_evaluator_v1
open Proto.Wire (Field WireType)

/-- Maximum reports requested through this endpoint in one call. -/
def maxPageReports : Nat := 256

/-- Maximum size of an encoded reply in bytes. -/
def maxPageBytes : Nat := 4 * 1024 * 1024

/-- Default byte budget for reconstructing one report or the combined source
and outcome at any position. Client and server enforce their own budgets.
Neither changes ordinary page, metadata or frame limits. A larger budget
permits more range calls under one deadline. -/
def maxReportBytes : Nat := 16 * 1024 * 1024

/-- Maximum report bytes requested through one fallback call. -/
def maxChunkBytes : Nat := 1024 * 1024

/-- Failures that supply no journal page or terminal observation. -/
inductive ReadError where
  /-- Local request validation failed before sending a gRPC call. -/
  | invalidRequest (message : String)
  /-- Socket or HTTP/2 transport error during the RPC. -/
  | transport (cause : IO.Error)
  /-- Non-OK gRPC status returned by the evaluator peer. -/
  | status (status : _root_.Grpc.Status)
  /-- Malformed or noncanonical reply from the evaluator peer. -/
  | invalidReply (message : String)

/-- Describe a failed call without discarding its classification at the interface. -/
def ReadError.message : ReadError → String
  | .invalidRequest message => message
  | .transport cause => cause.toString
  | .status rpc => s!"gRPC status {rpc.code.toUInt32}: {rpc.message}"
  | .invalidReply message => message

namespace PageWire

def service : String := "hydra.evaluator.v1.ReportPages"
private def pageMethod : String := "ReadPage"
private def blobMethod : String := "ReadBlobChunk"

def maxMetadataBytes := 2 * 1024 * 1024
def maxRequestBytes : Nat := 1024

abbrev BytesResult := ReadResult ByteArray ByteArray ByteArray
abbrev BytesChunk := ReportChunk ByteArray ByteArray

private def natural (label value : String) : Except String Nat := do
  unless value.utf8ByteSize ≤ maxRequestBytes do throw s!"{label} is too long"
  Hydra.Transport.Proto.Strict.canonicalNat value label

private def uint64 (label value : String) : Except String UInt64 := do
  unless value.utf8ByteSize ≤ maxRequestBytes do throw s!"{label} is too long"
  Hydra.Transport.Proto.Strict.canonicalUInt64 value label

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

/-- Logical journal RPC family: whole pages or unified blob chunks. -/
inductive ReadMethod where
  /-- Whole bounded pages (`ReadPage`). -/
  | page
  /-- Unified byte-range chunks (`ReadBlobChunk`). -/
  | blob

def ReadMethod.name : ReadMethod → String
  | .page => pageMethod
  | .blob => blobMethod

def ReadMethod.qualified (kind : ReadMethod) : String :=
  kind.name ++ "AtAuthority"

def ReadMethod.wrap (kind : ReadMethod) (authority : String) (request : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageRequest.encode ⟨authority, request⟩
  | .blob => AuthorityBlobChunkRequest.encode ⟨authority, request⟩

def ReadMethod.unwrap (kind : ReadMethod) (bytes : ByteArray) : Except String (String × ByteArray) := do
  let (authority, request) ← match kind with
    | .page => do
      let envelope ← AuthorityPageRequest.decode bytes
      pure (envelope.authority, (← PageRequest.decode envelope.request).encode)
    | .blob => do
      let envelope ← AuthorityBlobChunkRequest.decode bytes
      pure (envelope.authority, (← BlobChunkRequest.decode envelope.request).encode)
  unless validJournalLabel authority && kind.wrap authority request == bytes do
    throw "invalid authority read request"
  return (authority, request)

def ReadMethod.echo (kind : ReadMethod) (authority : String) (reply : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageReply.encode ⟨authority, reply⟩
  | .blob => AuthorityBlobChunkReply.encode ⟨authority, reply⟩

private def ReadMethod.extract (kind : ReadMethod) (id : JournalAuthority.Id) (bytes : ByteArray) :
    Except String (Option String × ByteArray) := do
  let (echo, reply) ← match kind with
    | .page => do
      let wire ← AuthorityPageReply.decode bytes
      pure (wire.authority, wire.reply)
    | .blob => do
      let wire ← AuthorityBlobChunkReply.decode bytes
      pure (wire.authority, wire.reply)
  unless reply.size ≤ maxPageBytes && kind.echo id.val reply == bytes do
    throw "read reply does not match the requested method and journal authority"
  return (some echo, reply)

-- Two tags, a two-byte label length and up to four bytes for the payload length.
def envelopeBytes := maxJournalLabelBytes + 8

/-- Extra byte allowance for an authority-qualified request or reply envelope. -/
def ReadMethod.allowance : ReadMethod → Nat
  | .page => envelopeBytes
  | .blob => envelopeBytes

/-- Logical query selecting one of the four unified blob chunk families. -/
inductive BlobQuery where
  /-- Inline-metadata report slice at `ordinal`. -/
  | report (ordinal : Nat)
  /-- Sealed combined source+outcome slice at `reportCount`. -/
  | terminal (reportCount : Nat)
  /-- Component slice (`source`/`report`/`outcome`) at `ordinal`. -/
  | record (ordinal : Nat) (field : Journal.RecordField)
  /-- Open-frontier source slice at `nextOrdinal`. -/
  | openSource (nextOrdinal : Nat)
  deriving BEq, DecidableEq

/-- Unified decoded blob chunk payload across all four journal range kinds. -/
inductive BlobPayload where
  /-- Retained report slice with inline binding and optional terminal seal. -/
  | report (chunk : BytesChunk)
  /-- Sealed combined source+outcome slice with binding snapshot. -/
  | terminal (chunk : Journal.TerminalChunk)
  /-- Single component slice with source/report sizes and optional seal. -/
  | record (chunk : Journal.RecordChunk)
  /-- Open-frontier source slice with snapshot. -/
  | openSource (chunk : Journal.OpenSourceChunk)

private def BlobQuery.wireKind : BlobQuery → UInt32
  | .report _ => 1
  | .terminal _ => 2
  | .record _ .source => 3
  | .record _ .report => 4
  | .record _ .outcome => 5
  | .openSource _ => 6

private def BlobQuery.ordinal : BlobQuery → Nat
  | .report o | .terminal o | .record o _ | .openSource o => o

private def decodeQuery (kind : UInt32) (ordinal : Nat) : Except String BlobQuery :=
  match kind with
  | 1 => pure (.report ordinal)
  | 2 => pure (.terminal ordinal)
  | 3 => pure (.record ordinal .source)
  | 4 => pure (.record ordinal .report)
  | 5 => pure (.record ordinal .outcome)
  | 6 => pure (.openSource ordinal)
  | _ => throw "invalid blob chunk kind"

private def BlobPayload.queryOf : BlobPayload → BlobQuery
  | .report c => .report c.ordinal
  | .terminal c => .terminal c.ordinal
  | .record c => .record c.ordinal c.header.field
  | .openSource c => .openSource c.ordinal

private def BlobQuery.errorMessage : BlobQuery → String
  | .report _ => "invalid report chunk offset or byte limit"
  | .terminal _ => "invalid terminal offset or byte limit"
  | .record _ _ => "invalid record offset or byte limit"
  | .openSource _ => "invalid open source offset or byte limit"

def encodeBlobRequest (attempt : Attempt) (query : BlobQuery) (offset limit : Nat) : ByteArray :=
  BlobChunkRequest.encode ⟨query.wireKind, toString attempt.invocation, toString attempt.number,
    toString query.ordinal, toString offset, limit.toUInt32⟩

def decodeBlobRequest (bytes : ByteArray) (budget : Nat := maxReportBytes) :
    Except String (Attempt × BlobQuery × Nat × Nat) := do
  let wire ← Hydra.Transport.Proto.Strict.decodeCanonical BlobChunkRequest.decode BlobChunkRequest.encode
    bytes "noncanonical blob chunk request"
  let attempt : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let ordinal ← natural "blob ordinal" wire.ordinal
  let query ← decodeQuery wire.kind ordinal
  let offset ← natural "blob offset" wire.offset
  let limit := wire.limit.toNat
  validateRangeWindow offset limit budget query.errorMessage
  return (attempt, query, offset, limit)

def encodeBlobPayload : BlobPayload → ByteArray
  | .report c =>
    BlobChunkReply.encode {
      kind := (BlobQuery.report c.ordinal).wireKind
      invocation := toString c.attempt.invocation
      attempt := toString c.attempt.number
      ordinal := toString c.ordinal
      offset := toString c.offset
      primary_size := toString c.header.size
      source := c.header.source
      terminal := c.terminal.elim ByteArray.empty fun t =>
        hydra_evaluator_v1.Terminal.encode ⟨toString t.reportCount, t.outcome⟩
      payload := c.bytes
    }
  | .terminal c =>
    BlobChunkReply.encode {
      kind := (BlobQuery.terminal c.ordinal).wireKind
      invocation := toString c.attempt.invocation
      attempt := toString c.attempt.number
      ordinal := toString c.ordinal
      offset := toString c.offset
      primary_size := toString c.header.sourceSize
      secondary_size := toString c.header.outcomeSize
      source := c.header.snapshot
      payload := c.bytes
    }
  | .record c =>
    BlobChunkReply.encode {
      kind := (BlobQuery.record c.ordinal c.header.field).wireKind
      invocation := toString c.attempt.invocation
      attempt := toString c.attempt.number
      ordinal := toString c.ordinal
      offset := toString c.offset
      primary_size := toString c.header.sourceSize
      secondary_size := toString c.header.reportSize
      source := c.header.snapshot
      report_count := c.terminal.elim "" (toString ·.reportCount)
      outcome_size := c.terminal.elim "" (toString ·.outcomeSize)
      outcome_snapshot := c.terminal.elim ByteArray.empty (·.snapshot)
      payload := c.bytes
    }
  | .openSource c =>
    BlobChunkReply.encode {
      kind := (BlobQuery.openSource c.ordinal).wireKind
      invocation := toString c.attempt.invocation
      attempt := toString c.attempt.number
      ordinal := toString c.ordinal
      offset := toString c.offset
      primary_size := toString c.header.sourceSize
      source := c.header.snapshot
      payload := c.bytes
    }

def validateBlobPayload (attempt : Attempt) (query : BlobQuery) (offset limit budget : Nat)
    (p : BlobPayload) : Except String Unit := do
  unless p.queryOf == query do throw "blob reply kind or position differs from request"
  match p with
  | .report chunk =>
    validateRangePosition attempt query.ordinal offset chunk
      "chunk invocation, report ordinal, or offset differs from request"
    unless chunk.header.size ≤ budget && validRangeSlice offset limit chunk.header.size chunk.bytes do
      throw "chunk does not supply its complete bounded byte range"
    unless chunk.header.source.size + chunk.terminal.elim 0 (·.outcome.size) ≤ maxMetadataBytes do
      throw "chunk source and terminal exceed their combined bound"
    if let some terminal := chunk.terminal then
      unless query.ordinal < terminal.reportCount do throw "report ordinal is outside the terminal count"
  | .terminal c =>
    validateBoundedRange attempt query.ordinal offset limit (c.header.sourceSize + c.header.outcomeSize) budget c
      c.header.snapshot "terminal range position differs from request" "invalid terminal range length or snapshot identity"
  | .record c =>
    validateRangePosition attempt query.ordinal offset c "record range position differs from request"
    let some size := c.size? | throw "missing record outcome"
    unless validSnapshot c.header.snapshot && c.header.reportSize ≤ budget &&
        c.header.sourceSize + c.terminal.elim 0 (·.outcomeSize) ≤ budget &&
        validRangeSlice offset limit size c.bytes do
      throw "invalid record range length or snapshot identity"
    if let some marker := c.terminal then
      unless query.ordinal < marker.reportCount && validSnapshot marker.snapshot do
        throw "invalid record terminal"
  | .openSource c =>
    validateBoundedRange attempt query.ordinal offset limit c.header.sourceSize budget c c.header.snapshot
      "open source position differs from request" "invalid open source range length or snapshot identity"

def decodeBlobPayload (attempt : Attempt) (query : BlobQuery) (offset budget : Nat)
    (bytes : ByteArray) : Except String BlobPayload := do
  let fields ← singularFields bytes (Array.replicate 13 .lengthDelimited |>.set! 0 .varint)
  let wire ← BlobChunkReply.decode bytes
  unless wire.kind == query.wireKind do throw "blob chunk kind differs from request"
  let actual : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let ordinal ← natural "blob ordinal" wire.ordinal
  let replyOffset ← natural "blob offset" wire.offset
  let payload ← match query with
    | .report _ => do
      let terminal ← if fields.any (·.number == 9) then do
        discard <| singularFields wire.terminal #[.lengthDelimited, .lengthDelimited]
        let marker ← hydra_evaluator_v1.Terminal.decode wire.terminal
        pure (some (⟨← natural "terminal report count" marker.report_count, marker.outcome⟩ : Journal.Terminal ByteArray))
      else pure none
      pure (BlobPayload.report ⟨actual, ordinal, replyOffset,
        ⟨← natural "report byte size" wire.primary_size, wire.source⟩, terminal, wire.payload⟩)
    | .terminal _ => do
      pure (BlobPayload.terminal ⟨actual, ordinal, replyOffset,
        ⟨← natural "source size" wire.primary_size, ← natural "outcome size" wire.secondary_size, wire.source⟩,
        none, wire.payload⟩)
    | .record _ field => do
      let terminal ← if wire.report_count.isEmpty then pure none else do
        pure (some (⟨← natural "report count" wire.report_count, ← natural "outcome size" wire.outcome_size,
          wire.outcome_snapshot⟩ : Journal.RecordSeal))
      pure (BlobPayload.record ⟨actual, ordinal, replyOffset,
        ⟨field, ← natural "source size" wire.primary_size, ← natural "report size" wire.secondary_size,
          wire.source⟩, terminal, wire.payload⟩)
    | .openSource _ => do
      pure (BlobPayload.openSource ⟨actual, ordinal, replyOffset,
        ⟨← natural "source size" wire.primary_size, wire.source⟩, none, wire.payload⟩)
  validateBlobPayload attempt query offset maxChunkBytes budget payload
  unless encodeBlobPayload payload == bytes do throw "noncanonical blob range"
  return payload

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

private def callBlobM (attempt : Attempt) (query : BlobQuery) (offset budget : Nat) :
    ReadM (Option String × BlobPayload) := do
  let (echo, bytes) ← callReadM .blob (encodeBlobRequest attempt query offset maxChunkBytes)
  let payload ← liftInvalidReply (decodeBlobPayload attempt query offset budget bytes)
  return (echo, payload)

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
    (do
      let (echo, payload) ← callBlobM attempt (.report ordinal) offset reconstructionBytes
      let .report chunk := payload | throw (ReadError.invalidReply "unexpected blob payload kind")
      return ⟨echo, chunk⟩ : ReadM ReportRanges.Fragment).run env
  fun _ => ExceptT.mk (ReportRanges.pullM request (rangeFuel reconstructionBytes)
    (fun offset => do return (← read offset).mapError (offset, ·))
    (fun msg => (0, .invalidReply msg)))

/-- Recover one report in bounded ranges under one deadline. Each range
echoes the original identity and metadata. A seal first seen on a later range
leaves the page at its original unsealed observation. -/
def readRanges (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat) : IO (Except (Nat × ReadError) (Option String × BytesResult)) :=
  ExceptT.run ((readRangesM attempt ordinal reconstructionBytes).run ⟨endpoint, deadline, authority⟩)

/-- An empty open page may overflow as the decimal cursor grows. Only a
complete set of source slices at the same frontier supplies this observation.
A peer without the method retains its original refusal. -/
def readOpenSource (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status) :
    IO (Except ReadError (Option String × BytesResult)) :=
  let env : ReadEnv := ⟨endpoint, deadline, authority⟩
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  ReportRanges.pullBlobM (ε := ReadError) pos (rangeFuel budget) ()
    (ReadError.invalidReply "open source range budget exhausted")
    ReadError.invalidReply
    (fun offset _ => do
      let res ← (do
        try callBlobM attempt (.openSource start) offset budget
        catch
        | .status rpc =>
          let unsupported := offset == 0 && (rpc.code == .unimplemented || rpc.code == .notFound)
          throw (ReadError.status (if unsupported then absent else rpc))
        | err => throw err : ReadM _).run env
      match res with
      | .error err => return .error err
      | .ok (echo, .openSource c) =>
        return .ok (⟨echo, ⟨c.attempt, c.ordinal, c.offset,
          ⟨c.header.sourceSize, c.header.snapshot⟩, none, c.bytes⟩⟩, ())
      | .ok _ => return .error (.invalidReply "unexpected blob payload kind"))
    (fun _ next frag =>
      let total := next.header.elim 0 (·.size)
      if next.bytes.size == total then
        .ok (some (frag.echo, .page ⟨attempt, next.bytes, start, #[], none⟩))
      else .ok none)

/-- Only a complete terminal payload yields a page. Split the combined bytes
at the source boundary checked throughout this pull. -/
def terminalPage? (attempt : Attempt) (count : Nat) (last : Journal.TerminalChunk)
    (combined : ByteArray) : Option BytesResult :=
  let total := last.header.sourceSize + last.header.outcomeSize
  if combined.size == total then
    let marker : Journal.Terminal ByteArray := ⟨count, combined.extract last.header.sourceSize total⟩
    some (.page ⟨attempt, combined.extract 0 last.header.sourceSize, count, #[], some marker⟩)
  else none

/-- Recover only the empty sealed page at the requested ordinal. The session
pins the snapshot identifier and total length while the split pins both
component lengths. A peer without this method retains its original refusal. -/
def readTerminal (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status) :
    IO (Except ReadError (Option String × BytesResult)) := do
  let env : ReadEnv := ⟨endpoint, deadline, authority⟩
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  let res ← ReportRanges.pullBlobM (ε := Sum ReadError _root_.Grpc.Status) pos (rangeFuel budget)
    ((none : Option Nat), (none : Option Journal.TerminalChunk))
    (.inl (.invalidReply "terminal range budget exhausted")) (fun msg => .inl (.invalidReply msg))
    (fun offset (boundary, _) => do
      match ← (callBlobM attempt (.terminal start) offset budget).run env with
      | .error (.status rpc) =>
        if offset == 0 && rpc.code == .notFound then return .error (.inr rpc)
        return .error (.inl (.status (if offset == 0 && rpc.code == .unimplemented then absent else rpc)))
      | .error failure => return .error (.inl failure)
      | .ok (echo, .terminal c) =>
        if boundary.any (· != c.header.sourceSize) then
          return .error (.inl (.invalidReply "terminal split changed"))
        let total := c.header.sourceSize + c.header.outcomeSize
        return .ok (⟨echo, ⟨c.attempt, c.ordinal, c.offset, ⟨total, c.header.snapshot⟩, none, c.bytes⟩⟩,
          (some c.header.sourceSize, some c))
      | .ok _ => return .error (.inl (.invalidReply "unexpected blob payload kind")))
    (fun (_, last?) next frag =>
      match last? with
      | some c => .ok ((terminalPage? attempt start c next.bytes).map (frag.echo, ·))
      | none => .ok none)
  match res with
  | .ok page => return .ok page
  | .error (.inl err) => return .error err
  | .error (.inr rpc) => readOpenSource endpoint deadline attempt start authority budget rpc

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
  let pair := (c.header.sourceSize, c.header.reportSize, c.header.snapshot)
  if h.identity.isSome && h.identity != some pair then
    .error (.invalidReply "record identity changed")
  else if h.observed.isSome && h.observed != c.terminal then
    .error (.invalidReply "record seal disappeared or changed")
  else
    .ok ⟨some pair, if h.identity.isNone then c.terminal else h.initial, c.terminal⟩

def readComponent (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (refused : _root_.Grpc.Status)
    (field : Journal.RecordField) (header : RecordHeader) : IO (Except ReadError (RecordHeader × ByteArray)) :=
  let env : ReadEnv := ⟨endpoint, deadline, authority⟩
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  ReportRanges.pullBlobM (ε := ReadError) pos (rangeFuel budget) (header, 0)
    (ReadError.invalidReply "record range budget exhausted") ReadError.invalidReply
    (fun offset (h, _) => do
      match ← (do
        try callBlobM attempt (.record start field) offset budget
        catch
        | .status rpc =>
          throw (ReadError.status (if h.identity.isNone && rpc.code == .unimplemented then refused else rpc))
        | err => throw err : ReadM _).run env with
      | .error failure => return .error failure
      | .ok (echo, .record c) =>
        match h.advance c, c.size? with
        | .error e, _ => return .error e
        | .ok _updated, none => return .error (.invalidReply "missing outcome")
        | .ok updated, some size =>
          return .ok (⟨echo, ⟨c.attempt, c.ordinal, offset, ⟨size, c.header.snapshot⟩, none, c.bytes⟩⟩,
            (updated, size))
      | .ok _ => return .error (.invalidReply "unexpected blob payload kind"))
    (fun (updated, size) next _ =>
      if next.bytes.size == size then .ok (some (updated, next.bytes)) else .ok none)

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
