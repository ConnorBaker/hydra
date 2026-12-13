import HydraTransport.Grpc
import Grpc.Server
import HydraEvaluationRpc.Grpc.Endpoint
import HydraEvaluationRpc.Grpc.ReportRanges.Reader
import HydraEvaluationApi.Journal
import HydraEvaluation.JournalAuthority.Wire
import HydraEvaluationRpc.Grpc.Generated

/-! A unary gRPC adapter for a trusted evaluation report journal. -/

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult ReportChunk ReportChunks)
open hydra_evaluator_v1 (PageReply PageRequest ReportChunkReply ReportChunkRequest)
open hydra_evaluator_v1 (AuthorityPageRequest AuthorityPageReply AuthorityChunkRequest AuthorityChunkReply)
open Proto.Wire (Field WireType)

private def service : String := "hydra.evaluator.v1.ReportPages"
private def method : String := "ReadPage"
private def chunkMethod : String := "ReadReportChunk"

/-- Maximum reports requested through this endpoint in one call. -/
def maxPageReports : Nat := 256

/-- Maximum size of an encoded reply in bytes. -/
def maxPageBytes : Nat := 4 * 1024 * 1024

/-- Largest retained report the bounded fallback can reassemble in one read. -/
def maxReportBytes : Nat := 16 * 1024 * 1024

/-- Maximum report bytes requested through one fallback call. -/
def maxChunkBytes : Nat := 1024 * 1024

private def maxMetadataBytes := 2 * 1024 * 1024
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
private abbrev BytesChunk := ReportChunk ByteArray ByteArray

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

private def validateChunk (attempt : Attempt) (ordinal offset limit : Nat) (chunk : BytesChunk) :
    Except String Unit := do
  unless chunk.attempt == attempt && chunk.ordinal == ordinal && chunk.offset == offset do
    throw "chunk invocation, report ordinal, or offset differs from request"
  unless offset ≤ chunk.size && chunk.size ≤ maxReportBytes &&
      chunk.bytes.size == min limit (chunk.size - offset) do
    throw "chunk does not supply its complete bounded byte range"
  unless chunk.source.size + chunk.terminal.elim 0 (·.outcome.size) ≤ maxMetadataBytes do
    throw "chunk source and terminal exceed their combined bound"
  if let some terminal := chunk.terminal then
    unless ordinal < terminal.reportCount do throw "report ordinal is outside the terminal count"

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

-- The generated encoders omit empty byte fields. Size nested entries before
-- copying any of their payloads into an encoded reply.
private def fieldBytes (field length : Nat) : Nat :=
  if length == 0 then 0 else
    let key := Proto.Wire.encodeKey ByteArray.empty field .lengthDelimited
    (Proto.Wire.encodeVarint key length.toUInt64).size + length

private def reportBytes (report : Journal.ReportAt ByteArray) : Nat :=
  fieldBytes 1 (fieldBytes 1 (toString report.ordinal).utf8ByteSize + fieldBytes 2 report.report.size)

private def terminalBytes (terminal : Journal.Terminal ByteArray) : Nat :=
  fieldBytes 8 (fieldBytes 1 (toString terminal.reportCount).utf8ByteSize + fieldBytes 2 terminal.outcome.size)

private def fitReply (attempt : Attempt) (start : Nat) (result : BytesResult) : Except String BytesResult := do
  let .page page := result | return result
  let empty : BytesResult := .page { page with source := .empty, reports := #[], terminal := none }
  let base := (encodeReply attempt start empty).size + fieldBytes 6 page.source.size +
    page.terminal.elim 0 terminalBytes
  if maxPageBytes < base then throw "journal source or terminal cannot fit a unary page"
  let mut count := 0
  let mut reportsSize := 0
  for report in page.reports do
    let next := reportsSize + reportBytes report
    if maxPageBytes < base + fieldBytes 7 next then break
    reportsSize := next
    count := count + 1
  if count == 0 && !page.reports.isEmpty then
    throw "the report at the requested ordinal cannot fit a unary page"
  return .page { page with reports := page.reports.extract 0 count }

-- Keep ordinary page and chunk encodings inside disjoint envelopes.
private inductive ReadMethod where
  | page
  | chunk

private def ReadMethod.name : ReadMethod → String
  | .page => method
  | .chunk => chunkMethod

private def ReadMethod.qualified (kind : ReadMethod) := kind.name ++ "AtAuthority"

private def ReadMethod.wrap (kind : ReadMethod) (authority : String) (request : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageRequest.encode ⟨authority, request⟩
  | .chunk => AuthorityChunkRequest.encode ⟨authority, request⟩

private def ReadMethod.unwrap (kind : ReadMethod) (bytes : ByteArray) : Except String (String × ByteArray) := do
  let (authority, request) ← match kind with
    | .page => do
      let envelope ← AuthorityPageRequest.decode bytes
      pure (envelope.authority, (← PageRequest.decode envelope.request).encode)
    | .chunk => do
      let envelope ← AuthorityChunkRequest.decode bytes
      pure (envelope.authority, (← ReportChunkRequest.decode envelope.request).encode)
  unless validJournalLabel authority && kind.wrap authority request == bytes do
    throw "invalid authority read request"
  return (authority, request)

private def ReadMethod.echo (kind : ReadMethod) (authority : String) (reply : ByteArray) : ByteArray :=
  match kind with
  | .page => AuthorityPageReply.encode ⟨authority, reply⟩
  | .chunk => AuthorityChunkReply.encode ⟨authority, reply⟩

private def ReadMethod.extract (kind : ReadMethod) (id : JournalAuthority.Id) (bytes : ByteArray) :
    Except String (Option String × ByteArray) := do
  let (echo, reply) ← match kind with
    | .page => do
      let wire ← AuthorityPageReply.decode bytes
      pure (wire.authority, wire.reply)
    | .chunk => do
      let wire ← AuthorityChunkReply.decode bytes
      pure (wire.authority, wire.reply)
  unless reply.size ≤ maxPageBytes && kind.echo id.val reply == bytes do
    throw "read reply does not match the requested method and journal authority"
  return (some echo, reply)

-- Two tags, a two-byte label length and up to four bytes for the payload length.
private def envelopeBytes := maxJournalLabelBytes + 8

private def registerRead (base : _root_.Grpc.Server) (kind : ReadMethod) (authority : Option JournalAuthority.Id)
    (handle : _root_.Grpc.UnaryHandler) : _root_.Grpc.Server :=
  let base := { base with methods := base.methods.filter fun entry =>
    entry.service != service || (entry.method != kind.name && entry.method != kind.qualified) }
  let server := Hydra.Transport.Grpc.registerUnary base service kind.name handle
  match authority with
  | none => server
  | some id =>
    let configured := id.val
    server.registerClientStream service kind.qualified fun frames => do
      let #[bytes] := frames | return (ByteArray.empty, .invalidArgument "expected one journal request")
      if bytes.size > maxRequestBytes + envelopeBytes then
        return (ByteArray.empty, .resourceExhausted "journal request is too large")
      let .ok (requested, request) := kind.unwrap bytes
        | return (ByteArray.empty, .invalidArgument "invalid journal request")
      unless configured == requested do
        return (ByteArray.empty, { code := .failedPrecondition, message := "wrong evaluator authority" })
      let (reply, status) ← handle request
      unless status.code == .ok do return (ByteArray.empty, status)
      return (kind.echo configured reply, status)

/-- Let a byte-aware reader omit payloads that cannot fit even before
framing. The callback receives a byte budget, attempt, start and row limit.
Only none signals overflow. Exceptions remain unavailable. The encoder
checks the exact envelope, including per-report overhead. -/
def registerBounded (base : _root_.Grpc.Server)
    (read : Nat → Attempt → Nat → Nat → IO (Option (ReadResult ByteArray ByteArray ByteArray)))
    (authority : Option JournalAuthority.Id := none) : _root_.Grpc.Server :=
  registerRead base .page authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "page request is too large")
    match decodeRequest request with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, start, limit) =>
      match ← (read maxPageBytes attempt start limit).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "journal read failed")
      | .ok none => return (ByteArray.empty, .resourceExhausted "journal page exceeds the byte budget")
      | .ok (some result) =>
        match validateResult attempt start limit result with
        | .error message => return (ByteArray.empty, .internal message)
        | .ok () =>
          match fitReply attempt start result with
          | .error message => return (ByteArray.empty, .resourceExhausted message)
          | .ok bounded =>
            let bytes := encodeReply attempt start bounded
            if bytes.size > maxPageBytes then
              return (ByteArray.empty, .internal "encoded page exceeded its predicted byte budget")
            return (bytes, .ok)

/-- Serve a byte-bounded prefix of one already-authorized journal snapshot.
A page can contain a terminal marker while committed reports remain beyond it.
An explicit authority adds a qualified method alongside the legacy read. -/
def register (base : _root_.Grpc.Server) (reader : Reader ByteArray ByteArray ByteArray)
    (authority : Option JournalAuthority.Id := none) : _root_.Grpc.Server :=
  registerBounded base (fun _ attempt start limit => some <$> reader.readPage attempt start limit) authority

private def decodeChunkRequest (bytes : ByteArray) : Except String (Attempt × Nat × Nat × Nat) := do
  discard <| singularFields bytes #[.lengthDelimited, .lengthDelimited, .lengthDelimited,
    .lengthDelimited, .varint]
  let wire ← ReportChunkRequest.decode bytes
  let attempt ← Prod.mk <$> uint64 "invocation" wire.invocation <*> uint64 "attempt" wire.attempt
  let ordinal ← natural "report ordinal" wire.ordinal
  let offset ← natural "chunk offset" wire.offset
  let limit := wire.limit.toNat
  unless offset ≤ maxReportBytes && 0 < limit && limit ≤ maxChunkBytes do
    throw "invalid report chunk offset or byte limit"
  return (⟨attempt.1, attempt.2⟩, ordinal, offset, limit)

private def encodeChunk (chunk : BytesChunk) : ByteArray :=
  ReportChunkReply.encode ⟨toString chunk.attempt.invocation, toString chunk.attempt.number,
    toString chunk.ordinal, toString chunk.offset, toString chunk.size, chunk.source, chunk.bytes,
    chunk.terminal.elim ByteArray.empty fun terminal =>
      hydra_evaluator_v1.Terminal.encode ⟨toString terminal.reportCount, terminal.outcome⟩⟩

/-- Serve byte ranges of an already retained report. No producer start,
authority change, or cursor advancement occurs through this method. -/
def registerChunks (base : _root_.Grpc.Server) (reader : ReportChunks ByteArray ByteArray)
    (authority : Option JournalAuthority.Id := none) : _root_.Grpc.Server :=
  registerRead base .chunk authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "report chunk request is too large")
    match decodeChunkRequest request with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, ordinal, offset, limit) =>
      match ← (reader attempt ordinal offset limit maxMetadataBytes).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "report chunk read failed")
      | .ok .absent => return (ByteArray.empty,
          { code := .notFound, message := "the exact report range is not retained" })
      | .ok .metadataTooLarge =>
        return (ByteArray.empty, .resourceExhausted "report source and terminal exceed their combined bound")
      | .ok (.chunk chunk) =>
        if chunk.size > maxReportBytes then
          return (ByteArray.empty, .resourceExhausted "retained report exceeds the reconstruction limit")
        if let .error message := validateChunk attempt ordinal offset limit chunk then
          return (ByteArray.empty, .internal message)
        let bytes := encodeChunk chunk
        if bytes.size > maxPageBytes then return (ByteArray.empty, .resourceExhausted "chunk reply is too large")
        return (bytes, .ok)

-- Charge both the receive loop and the socket to the same wire budget.
-- The allowance covers framing, control traffic and compression overhead.
private def readUnary (endpoint : Endpoint) (deadline : Nat) (rpc : String)
    (request : ByteArray) (maxReplyBytes : Nat) : IO (Except ReadError ByteArray) := do
  let some address := Hydra.Transport.Grpc.ipv4Address? endpoint.host
    | return .error (.transport (IO.userError "expected an IPv4 evaluator address"))
  let wireBytes := maxReplyBytes + 65536
  let call : IO (Except ReadError ByteArray) :=
    Hydra.Transport.Grpc.withConnectionBefore ⟨address, endpoint.port⟩ deadline
      (maxReceivedWireBytes := some wireBytes) fun connection => do
        let response ← Hydra.Transport.Grpc.boundedUnaryResponse connection wireBytes service rpc endpoint.host request
        let status := _root_.Grpc.Client.statusFromHeaders response.headers response.trailers
        unless status.code == .ok do return .error (.status status)
        match ← (Hydra.Transport.Grpc.unaryBody rpc maxReplyBytes response).toBaseIO with
        | .error cause => return .error (.invalidReply cause.toString)
        | .ok bytes => return .ok bytes
  match ← call.toBaseIO with
  | .error cause => return .error (.transport cause)
  | .ok result => return result

private def callRead (endpoint : Endpoint) (deadline : Nat) (kind : ReadMethod) (authority : Option JournalAuthority.Id)
    (request : ByteArray) : IO (Except ReadError (Option String × ByteArray)) := do
  if request.size > maxRequestBytes then return .error (.invalidRequest "journal request is too large")
  match authority with
  | none =>
    return (← readUnary endpoint deadline kind.name request maxPageBytes).map (none, ·)
  | some label =>
    let reply ← readUnary endpoint deadline kind.qualified (kind.wrap label.val request) (maxPageBytes + envelopeBytes)
    return reply.bind fun bytes => (kind.extract label bytes).mapError .invalidReply

private def decodeChunk (attempt : Attempt) (ordinal offset limit : Nat) (bytes : ByteArray) :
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
    ← natural "chunk offset" reply.offset, ← natural "report byte size" reply.report_size,
    reply.source, terminal, reply.payload⟩
  validateChunk attempt ordinal offset limit chunk
  return chunk

private def readChunk (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal offset : Nat)
    (authority : Option JournalAuthority.Id) : IO (Except ReadError ReportRanges.Fragment) := ExceptT.run do
  let request := ReportChunkRequest.encode ⟨toString attempt.invocation, toString attempt.number,
    toString ordinal, toString offset, maxChunkBytes.toUInt32⟩
  let (echo, bytes) ← ExceptT.mk (callRead endpoint deadline .chunk authority request)
  let chunk ← ExceptT.mk (pure ((decodeChunk attempt ordinal offset maxChunkBytes bytes).mapError ReadError.invalidReply))
  if authority.isSome && encodeChunk chunk != bytes then throw (.invalidReply "noncanonical report range")
  return ⟨echo, chunk⟩

/- Recover exactly one report under the original read deadline. Each range
echoes the original identity and metadata. A seal first seen on a later range
leaves the page at its original unsealed observation. -/
private def readRanges (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat)
    (authority : Option JournalAuthority.Id) : IO (Except ReadError (Option String × BytesResult)) :=
  let request : ReportRanges.Request := ⟨authority.map (·.val), attempt, ordinal, maxChunkBytes⟩
  ReportRanges.pull request ((maxReportBytes + maxChunkBytes - 1) / maxChunkBytes)
    (fun offset => readChunk endpoint deadline attempt ordinal offset authority) ReadError.invalidReply

/-- Read one page over a native Lean channel. The journal source is returned
for binding checks by the caller. A server can return a smaller contiguous
prefix. Retry `RESOURCE_EXHAUSTED` at the same offset with a smaller limit
for peers that cannot pack a prefix. A retained report that cannot fit alone
can be recovered through bounded report ranges. Every retry and range keeps
the same deadline and authority. A guarded read never retries a legacy method. -/
private def readPageWith (endpoint : Endpoint) (attempt : Attempt) (start limit : Nat)
    (authority : Option JournalAuthority.Id) : IO (Except ReadError (Option String × BytesResult)) := do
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
        match ← readRanges endpoint deadline attempt start authority with
        | .error (.status rpc) =>
          return .error (.status (if authority.isNone && rpc.code == .unimplemented then status else rpc))
        | recovered => return recovered
    | .error cause => return .error cause
    | .ok (echo, bytes) =>
      match decodeReply attempt start requested bytes with
      | .error message => return .error (.invalidReply message)
      | .ok result =>
        if authority.isSome && encodeReply attempt start result != bytes then
          return .error (.invalidReply "noncanonical journal page")
        return .ok (echo, result)

/-- Recover a legacy report in bounded ranges under one deadline. -/
def readRetainedReport (endpoint : Endpoint) (deadline : Nat) (attempt : Attempt) (ordinal : Nat) :
    IO (Except ReadError (ReadResult ByteArray ByteArray ByteArray)) := do
  return (← readRanges endpoint deadline attempt ordinal none).map Prod.snd

/-- An ordinary page read without a journal identity check. -/
def readPage (endpoint : Endpoint) (attempt : Attempt) (start limit : Nat) :
    IO (Except ReadError (ReadResult ByteArray ByteArray ByteArray)) := do
  return (← readPageWith endpoint attempt start limit none).map Prod.snd

/-- Check the authority on every successful page and every range of a
reconstructed report, all under the same deadline. Never retry a legacy method. -/
def readPageAtAuthority (endpoint : Endpoint) (id : JournalAuthority.Id) (attempt : Attempt)
    (start limit : Nat) : IO (Except ReadError (JournalAuthority.Receipt id (ReadResult ByteArray ByteArray ByteArray))) := do
  match ← readPageWith endpoint attempt start limit (some id) with
  | .error cause => return .error cause
  | .ok (none, _) => return .error (.invalidReply "missing journal identity")
  | .ok (some echo, page) => return (JournalAuthority.Wire.checked id echo page).mapError .invalidReply

private def readOrThrow (read : IO (Except ReadError α)) : IO α := do
  match ← read with
  | .ok page => return page
  | .error (.transport cause) => throw cause
  | .error failure => throw (IO.userError failure.message)

/-- Expose the ordinary endpoint as an unqualified journal reader. -/
def reader (endpoint : Endpoint) : Reader ByteArray ByteArray ByteArray :=
  ⟨fun attempt start limit => readOrThrow (readPage endpoint attempt start limit)⟩

/-- Keep the journal identity indexed through selection of the checked reader. -/
def readerAtAuthority (endpoint : Endpoint) (id : JournalAuthority.Id) : JournalAuthority.Reader id :=
  JournalAuthority.Wire.ofChecked id fun attempt start limit =>
    readOrThrow (readPageAtAuthority endpoint id attempt start limit)

end Hydra.Evaluator.Grpc
