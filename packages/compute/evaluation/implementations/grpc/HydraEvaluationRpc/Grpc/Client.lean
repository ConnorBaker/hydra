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

open Hydra.Transport.Grpc (CallError)

public section

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult ReportChunk)
open hydra_evaluator_v1
open Proto.Wire (Field)
open Hydra.Transport.Proto.ProtoSchema (denseKinds)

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

/-- Journal envelopes check framing and integer bounds before projection.
Leave text validation to the generated decoder to preserve error order. -/
private def singularFields (bytes : ByteArray) (spec : Array Hydra.Transport.Proto.Strict.FieldKind) :
    Except String (Array Field) :=
  Hydra.Transport.Proto.Strict.decodeStrict bytes (spec.map fun k => if k == .text then .bytes else k)
    (fun _ => false) (label := "journal") (allowUnknown := true)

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
  discard <| singularFields bytes (denseKinds PageRequest.schema)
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
    discard <| singularFields entry (denseKinds hydra_evaluator_v1.ReportAt.schema)
    let wire ← hydra_evaluator_v1.ReportAt.decode entry
    return ⟨← natural "report ordinal" wire.ordinal, wire.payload⟩

private def encodeTerminal (t : Journal.Terminal ByteArray) : ByteArray :=
  hydra_evaluator_v1.Terminal.encode ⟨toString t.reportCount, t.outcome⟩

private def decodeTerminal (present : Bool) (bytes : ByteArray) : Except String (Option (Journal.Terminal ByteArray)) := do
  unless present do return none
  discard <| singularFields bytes (denseKinds hydra_evaluator_v1.Terminal.schema)
  let wire ← hydra_evaluator_v1.Terminal.decode bytes
  return some ⟨← natural "terminal report count" wire.report_count, wire.outcome⟩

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
      terminal := page.terminal.elim ByteArray.empty encodeTerminal }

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
  let fields ← singularFields bytes (denseKinds PageReply.schema)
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
      let terminal ← decodeTerminal (hasField 8) reply.terminal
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

def ReadMethod.extract (kind : ReadMethod) (id : JournalAuthority.Id) (bytes : ByteArray) :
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

private def wireChunk {Header Seal} (query : BlobQuery) (c : Journal.BlobChunk Header Seal)
    (primary : Nat) (source : ByteArray) : BlobChunkReply :=
  { kind := query.wireKind, invocation := toString c.attempt.invocation, attempt := toString c.attempt.number,
    ordinal := toString c.ordinal, offset := toString c.offset, primary_size := toString primary,
    source, payload := c.bytes }

def encodeBlobPayload (p : BlobPayload) : ByteArray :=
  BlobChunkReply.encode <| match p with
  | .report c =>
    { wireChunk p.queryOf c c.header.size c.header.source with
      terminal := c.terminal.elim ByteArray.empty encodeTerminal }
  | .terminal c =>
    { wireChunk p.queryOf c c.header.sourceSize c.header.snapshot with
      secondary_size := toString c.header.outcomeSize }
  | .record c =>
    { wireChunk p.queryOf c c.header.sourceSize c.header.snapshot with
      secondary_size := toString c.header.reportSize
      report_count := c.terminal.elim "" (toString ·.reportCount)
      outcome_size := c.terminal.elim "" (toString ·.outcomeSize)
      outcome_snapshot := c.terminal.elim ByteArray.empty (·.snapshot) }
  | .openSource c => wireChunk p.queryOf c c.header.sourceSize c.header.snapshot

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

/-- A client has already selected the result family before the first byte. -/
@[expose] def BlobQuery.Chunk : BlobQuery → Type
  | .report _ => BytesChunk
  | .terminal _ => Journal.TerminalChunk
  | .record .. => Journal.RecordChunk
  | .openSource _ => Journal.OpenSourceChunk

def BlobQuery.payload : (q : BlobQuery) → q.Chunk → BlobPayload
  | .report _ => .report
  | .terminal _ => .terminal
  | .record .. => .record
  | .openSource _ => .openSource

private def parseChunk (query : BlobQuery) (bytes : ByteArray) : Except String query.Chunk := do
  let fields ← singularFields bytes (denseKinds BlobChunkReply.schema)
  let wire ← BlobChunkReply.decode bytes
  unless wire.kind == query.wireKind do throw "blob chunk kind differs from request"
  let actual : Attempt := ⟨← uint64 "invocation" wire.invocation, ← uint64 "attempt" wire.attempt⟩
  let ordinal ← natural "blob ordinal" wire.ordinal
  let replyOffset ← natural "blob offset" wire.offset
  let chunk {H S} (header : H) (marker : Option S) : Journal.BlobChunk H S :=
    ⟨actual, ordinal, replyOffset, header, marker, wire.payload⟩
  match (dependent := true) query with
  | .report _ => do
    let terminal ← decodeTerminal (fields.any (·.number == 9)) wire.terminal
    return chunk (⟨← natural "report byte size" wire.primary_size, wire.source⟩ : Journal.ReportHeader _) terminal
  | .terminal _ => do
    return chunk (⟨← natural "source size" wire.primary_size, ← natural "outcome size" wire.secondary_size,
      wire.source⟩ : Journal.TerminalHeader) (none : Option Empty)
  | .record _ field => do
    let terminal ← if wire.report_count.isEmpty then pure none else do
      pure (some (⟨← natural "report count" wire.report_count, ← natural "outcome size" wire.outcome_size,
        wire.outcome_snapshot⟩ : Journal.RecordSeal))
    return chunk (⟨field, ← natural "source size" wire.primary_size, ← natural "report size" wire.secondary_size,
      wire.source⟩ : Journal.RecordBlobHeader) terminal
  | .openSource _ => do
    return chunk (⟨← natural "source size" wire.primary_size, wire.source⟩ : Journal.OpenSourceHeader) (none : Option Empty)

private def decodeChunk (attempt : Attempt) (query : BlobQuery) (offset budget : Nat)
    (bytes : ByteArray) : Except String query.Chunk := do
  let c ← parseChunk query bytes
  let payload := query.payload c
  validateBlobPayload attempt query offset maxChunkBytes budget payload
  unless encodeBlobPayload payload == bytes do throw "noncanonical blob range"
  return c

/-- Heterogeneous observation for comparing the wire reply with a server callback. -/
def decodeBlobPayload (attempt : Attempt) (query : BlobQuery) (offset budget : Nat)
    (bytes : ByteArray) : Except String BlobPayload :=
  query.payload <$> decodeChunk attempt query offset budget bytes

end PageWire

open PageWire

def readUnary (endpoint : Endpoint) (deadline : Nat) (rpc : String)
    (request : ByteArray) (maxReplyBytes : Nat) : IO (Except CallError ByteArray) :=
  let spec : Hydra.Transport.Grpc.UnaryEndpoint := ⟨service, rpc, "journal", maxReplyBytes, maxReplyBytes + 65536⟩
  Hydra.Transport.Grpc.receiveChecked (endpoint.callCheckedBefore spec deadline request) pure

def callRead (endpoint : Endpoint) (deadline : Nat) (kind : ReadMethod) (authority : Option JournalAuthority.Id)
    (request : ByteArray) : IO (Except CallError (Option String × ByteArray)) := do
  if request.size > maxRequestBytes then return .error (.invalidRequest "journal request is too large")
  match authority with
  | none => return (← readUnary endpoint deadline kind.name request maxPageBytes).map (none, ·)
  | some label =>
    let reply ← readUnary endpoint deadline kind.qualified (kind.wrap label.val request) (maxPageBytes + kind.allowance)
    return reply.bind fun bytes => (kind.extract label bytes).mapError CallError.invalidReply

/-- One RPC at the current byte position. Interpret a status at that position,
    and project only the response family selected by the request. -/
private def readBlob {ε α : Type} (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (query : BlobQuery) (offset budget : Nat) (failure : CallError → ε)
    (accept : Option String → query.Chunk → Except ε α) : IO (Except ε α) := do
  let reply ← callRead endpoint deadline .blob authority (encodeBlobRequest attempt query offset maxChunkBytes)
  return do
    let (echo, bytes) ← reply.mapError failure
    let c ← (decodeChunk attempt query offset budget bytes).mapError (failure ∘ CallError.invalidReply)
    accept echo c

private def snapshotSlice {H S} (echo : Option String) (c : Journal.BlobChunk H S)
    (size : Nat) (snapshot : ByteArray) : ReportRanges.Fragment :=
  ⟨echo, ⟨c.attempt, c.ordinal, c.offset, ⟨size, snapshot⟩, none, c.bytes⟩⟩

/-- Retry a qualified suffix once on an observed UNAVAILABLE status. The
caller binds the endpoint, authority, attempt, ordinal and absolute deadline
in the read action. Neither failure nor retry advances the byte position. -/
def retryRange (authority : Option JournalAuthority.Id)
    (read : Nat → IO (Except CallError ReportRanges.Fragment)) (offset : Nat) :
    IO (Except CallError ReportRanges.Fragment) := do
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

private def reportRead (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (ordinal budget offset : Nat) : IO (Except CallError ReportRanges.Fragment) :=
  readBlob endpoint deadline authority attempt (.report ordinal) offset budget id fun echo c => .ok ⟨echo, c⟩

/-- Recover one report in bounded ranges under one deadline. Each range
echoes the original identity and metadata. A seal first seen on a later range
leaves the page at its original unsealed observation. -/
def readRanges (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (authority : Option JournalAuthority.Id)
    (reconstructionBytes : Nat) : IO (Except (Nat × CallError) (Option String × BytesResult)) :=
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, ordinal, maxChunkBytes⟩
  let read := retryRange authority (reportRead endpoint deadline authority attempt ordinal reconstructionBytes)
  ReportRanges.pullM pos (rangeFuel reconstructionBytes)
    (fun offset => do return (← read offset).mapError (offset, ·)) (fun msg => (0, .invalidReply msg))

private def openSlice (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (start budget : Nat) (absent : _root_.Grpc.Status) (offset : Nat) (_ : Unit) :
    IO (Except CallError (ReportRanges.Fragment × Unit)) :=
  let failure : CallError → CallError
    | .status rpc => .status (if offset == 0 && (rpc.code == .unimplemented || rpc.code == .notFound) then absent else rpc)
    | err => err
  readBlob endpoint deadline authority attempt (.openSource start) offset budget failure fun echo c =>
    .ok (snapshotSlice echo c c.header.sourceSize c.header.snapshot, ())

/-- An empty open page may overflow as the decimal cursor grows. Only a
complete set of source slices at the same frontier supplies this observation.
A peer without the method retains its original refusal. -/
def readOpenSource (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (absent : _root_.Grpc.Status) :
    IO (Except CallError (Option String × BytesResult)) :=
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  ReportRanges.pullBlobM pos (rangeFuel budget) () (.invalidReply "open source range budget exhausted")
    CallError.invalidReply (openSlice endpoint deadline authority attempt start budget absent)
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
    IO (Except CallError (Option String × BytesResult)) := do
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  let failure (offset : Nat) : CallError → Sum CallError _root_.Grpc.Status
    | .status rpc =>
      if offset == 0 && rpc.code == .notFound then .inr rpc
      else .inl (.status (if offset == 0 && rpc.code == .unimplemented then absent else rpc))
    | err => .inl err
  let res ← ReportRanges.pullBlobM pos (rangeFuel budget) (none : Option Journal.TerminalChunk)
    (.inl (.invalidReply "terminal range budget exhausted")) (fun msg => .inl (.invalidReply msg))
    (fun offset prev => readBlob endpoint deadline authority attempt (.terminal start) offset budget (failure offset) fun echo c =>
      if prev.any (·.header.sourceSize != c.header.sourceSize) then .error (.inl (.invalidReply "terminal split changed"))
      else .ok (snapshotSlice echo c (c.header.sourceSize + c.header.outcomeSize) c.header.snapshot, some c))
    (fun last next frag => .ok <| last.bind fun c => (terminalPage? attempt start c next.bytes).map (frag.echo, ·))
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

def RecordHeader.advance (h : RecordHeader) (c : Journal.RecordChunk) : Except CallError RecordHeader :=
  let pair := (c.header.sourceSize, c.header.reportSize, c.header.snapshot)
  if h.identity.isSome && h.identity != some pair then
    .error (.invalidReply "record identity changed")
  else if h.observed.isSome && h.observed != c.terminal then
    .error (.invalidReply "record seal disappeared or changed")
  else
    .ok ⟨some pair, if h.identity.isNone then c.terminal else h.initial, c.terminal⟩

private def componentSlice (endpoint : Endpoint) (deadline : Nat) (authority : Option JournalAuthority.Id)
    (attempt : Attempt) (start budget : Nat) (refused : _root_.Grpc.Status) (field : Journal.RecordField)
    (offset : Nat) (st : RecordHeader × Nat) : IO (Except CallError (ReportRanges.Fragment × RecordHeader × Nat)) :=
  let failure : CallError → CallError
    | .status rpc => .status (if st.1.identity.isNone && rpc.code == .unimplemented then refused else rpc)
    | err => err
  readBlob endpoint deadline authority attempt (.record start field) offset budget failure fun echo c => do
    let updated ← st.1.advance c
    let some size := c.size? | throw (.invalidReply "missing outcome")
    return (snapshotSlice echo c size c.header.snapshot, updated, size)

def readComponent (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (refused : _root_.Grpc.Status)
    (field : Journal.RecordField) (header : RecordHeader) : IO (Except CallError (RecordHeader × ByteArray)) :=
  let pos : ReportRanges.Request := ⟨authority.map (·.val), attempt, start, maxChunkBytes⟩
  ReportRanges.pullBlobM pos (rangeFuel budget) (header, 0) (.invalidReply "record range budget exhausted")
    CallError.invalidReply (componentSlice endpoint deadline authority attempt start budget refused field)
    (fun (updated, size) next _ =>
      if next.bytes.size == size then .ok (some (updated, next.bytes)) else .ok none)

/-- Read each component at its own byte cursor, with one position and
snapshot across all three. A later seal must remain consistent, but only
a seal at source offset zero contributes an outcome to this page. -/
def readRecord (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (refused : _root_.Grpc.Status) :
    IO (Except CallError (Option String × BytesResult)) := do
  let readField := readComponent endpoint deadline attempt start authority budget refused
  match ← readField .source {} with
  | .error e => return .error e
  | .ok (first, source) =>
    match ← readField .report first with
    | .error e => return .error e
    | .ok (second, report) =>
      let page outcome := (authority.map (·.val), recordPage attempt start first.initial source report outcome)
      if first.initial.isNone then return .ok (page .empty)
      return (← readField .outcome second).map (page ·.2)

private def readPageFallback (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (start : Nat)
    (authority : Option JournalAuthority.Id) (budget : Nat) (status : _root_.Grpc.Status) :
    IO (Except CallError (Option String × BytesResult)) := do
  match ← readRanges endpoint deadline attempt start authority budget with
  | .ok recovered => return .ok recovered
  | .error (offset, .status rpc) =>
    if offset == 0 && rpc.code == .resourceExhausted then
      readRecord endpoint deadline attempt start authority budget rpc
    else if offset == 0 && rpc.code == .notFound then
      readTerminal endpoint deadline attempt start authority budget rpc
    else return .error (.status (if authority.isNone && rpc.code == .unimplemented then status else rpc))
  | .error (_, failure) => return .error failure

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
    (reconstructionBytes : Nat) : IO (Except CallError (Option String × BytesResult)) := do
  if let .error message := validateLimit limit then return .error (.invalidRequest message)
  let deadline ← endpoint.deadline
  let mut requested := limit
  repeat
    match ← callRead endpoint deadline .page authority (encodeRequest attempt start requested) with
    | .error (.status status) =>
      unless status.code == .resourceExhausted do return .error (.status status)
      if requested > 1 then
        requested := requested / 2
      else
        return ← readPageFallback endpoint deadline attempt start authority reconstructionBytes status
    | .error cause => return .error cause
    | .ok (echo, bytes) =>
      match decodeReply attempt start requested bytes with
      | .error err => return .error (.invalidReply err)
      | .ok result =>
        if authority.isSome && encodeReply attempt start result != bytes then
          return .error (.invalidReply "noncanonical journal page")
        return .ok (echo, result)

/-- Recover a legacy report in bounded ranges under one deadline. -/
def readRetainedReport (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except CallError (ReadResult ByteArray ByteArray ByteArray)) := do
  return ((← readRanges endpoint deadline attempt ordinal none reconstructionBytes).mapError Prod.snd).map Prod.snd

/-- An ordinary page read without a journal identity check. -/
def readPage (endpoint : Endpoint) (attempt : Attempt) (start limit : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except CallError (ReadResult ByteArray ByteArray ByteArray)) := do
  return (← readPageWith endpoint attempt start limit none reconstructionBytes).map Prod.snd

/-- Check the authority on every successful page and every range of a
reconstructed report, all under the same deadline. Never retry a legacy method. -/
def readPageAtAuthority (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Attempt)
    (start limit : Nat)
    (reconstructionBytes : Nat := maxReportBytes) :
    IO (Except CallError (JournalAuthority.Receipt id (ReadResult ByteArray ByteArray ByteArray))) :=
  ExceptT.run do
    let (echo, page) ← ExceptT.mk (readPageWith endpoint attempt start limit (some id) reconstructionBytes)
    let some label := echo | throw (.invalidReply "missing journal identity")
    ExceptT.mk (pure ((JournalAuthority.Wire.checked id label page).mapError .invalidReply))

private def readOrThrow (read : IO (Except CallError α)) : IO α := do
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
