module

public import HydraEvaluationRpc.Grpc.Client
public import Grpc.Server

/-! Register page and range handlers on a trusted evaluator. Read-only callers
can import `HydraEvaluationRpc.Grpc.Client`. -/

public section

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult ReportChunks)
open PageWire

private def reportBytes (report : Journal.ReportAt ByteArray) : Nat :=
  fieldBytes 1 (fieldBytes 1 (toString report.ordinal).utf8ByteSize + fieldBytes 2 report.report.size)

private def terminalBytes (terminal : Journal.Terminal ByteArray) : Nat :=
  fieldBytes 8 (fieldBytes 1 (toString terminal.reportCount).utf8ByteSize + fieldBytes 2 terminal.outcome.size)

def fitReply (attempt : Attempt) (start : Nat) (result : BytesResult) : Except String BytesResult := do
  let .page page := result | return result
  let base := sourcePageBytes attempt start page.source.size + page.terminal.elim 0 terminalBytes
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

def registerRead (base : _root_.Grpc.Server) (kind : ReadMethod) (authority : Option JournalAuthority.Id)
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
      if bytes.size > maxRequestBytes + kind.allowance then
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

/-- Serve byte ranges of an already retained report. No producer start,
authority change, or cursor advancement occurs through this method. The
server bounds the total independently of the reader’s reconstruction budget. -/
def registerChunks (base : _root_.Grpc.Server) (reader : ReportChunks ByteArray ByteArray)
    (authority : Option JournalAuthority.Id := none)
    (reconstructionBytes : Nat := maxReportBytes) : _root_.Grpc.Server :=
  registerRead base .chunk authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "report chunk request is too large")
    match decodeChunkRequest request reconstructionBytes with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, ordinal, offset, limit) =>
      match ← (reader attempt ordinal offset limit maxMetadataBytes).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "report chunk read failed")
      | .ok .absent => return (ByteArray.empty,
          { code := .notFound, message := "the exact report range is not retained" })
      | .ok .metadataTooLarge =>
        return (ByteArray.empty, .resourceExhausted "report source and terminal exceed their combined bound")
      | .ok (.chunk chunk) =>
        if chunk.size > reconstructionBytes then
          return (ByteArray.empty, .resourceExhausted "retained report exceeds the reconstruction limit")
        if let .error message := validateChunk attempt ordinal offset limit chunk reconstructionBytes then
          return (ByteArray.empty, .internal message)
        let bytes := encodeChunk chunk
        if bytes.size > maxPageBytes then return (ByteArray.empty, .resourceExhausted "chunk reply is too large")
        return (bytes, .ok)

/-- Offer bounded reads of the source and outcome at the exact sealed end.
The combined bytes use the same reconstruction budget as one report. -/
def registerTerminalChunks (base : _root_.Grpc.Server) (reader : Journal.TerminalChunks)
    (authority : Option JournalAuthority.Id := none)
    (reconstructionBytes : Nat := maxReportBytes) : _root_.Grpc.Server :=
  registerRead base .terminal authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "terminal request is too large")
    match decodeTerminalRequest request reconstructionBytes with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, count, offset, limit) =>
      match ← (reader attempt count offset limit reconstructionBytes).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "terminal read failed")
      | .ok .absent => return (ByteArray.empty,
          { code := .notFound, message := "no retained terminal at this report count" })
      | .ok .tooLarge => return (ByteArray.empty, .resourceExhausted "terminal exceeds reconstruction limit")
      | .ok (.chunk c) =>
        if let .error message := validateTerminalChunk attempt count offset limit reconstructionBytes c then
          return (ByteArray.empty, .internal message)
        let bytes := encodeTerminalChunk c
        if bytes.size > maxPageBytes then return (ByteArray.empty, .resourceExhausted "terminal range too large")
        return (bytes, .ok)

/-- Supply one report's associated source, report or outcome without
repeating large metadata in every reply. -/
def registerRecordChunks (base : _root_.Grpc.Server) (reader : Journal.RecordChunks)
    (authority : Option JournalAuthority.Id := none)
    (reconstructionBytes : Nat := maxReportBytes) : _root_.Grpc.Server :=
  registerRead base .record authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "record request is too large")
    match decodeRecordRequest request reconstructionBytes with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, ordinal, field, offset, limit) =>
      match ← (reader attempt ordinal field offset limit reconstructionBytes).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "record read failed")
      | .ok .absent => return (ByteArray.empty,
          { code := .notFound, message := "no retained record at this position" })
      | .ok .tooLarge => return (ByteArray.empty, .resourceExhausted "record exceeds reconstruction limit")
      | .ok (.chunk c) =>
        if let .error message := validateRecordChunk attempt ordinal field offset limit reconstructionBytes c then
          return (ByteArray.empty, .internal message)
        let bytes := encodeRecordChunk c
        if bytes.size > maxPageBytes then return (ByteArray.empty, .resourceExhausted "record range too large")
        return (bytes, .ok)

/-- Serve the source alone at the current end of an unsealed attempt.
An append or seal makes the earlier frontier ineligible for further reads. -/
def registerOpenSourceChunks (base : _root_.Grpc.Server) (reader : Journal.OpenSourceChunks)
    (authority : Option JournalAuthority.Id := none)
    (reconstructionBytes : Nat := maxReportBytes) : _root_.Grpc.Server :=
  registerRead base .openSource authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "open source request is too large")
    match decodeOpenSourceRequest request reconstructionBytes with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, next, offset, limit) =>
      match ← (reader attempt next offset limit reconstructionBytes).toBaseIO with
      | .error _ => return (ByteArray.empty, .unavailable "open source read failed")
      | .ok .absent => return (ByteArray.empty,
          { code := .notFound, message := "no open source at this ordinal" })
      | .ok .tooLarge => return (ByteArray.empty, .resourceExhausted "source exceeds reconstruction limit")
      | .ok (.chunk c) =>
        if let .error message := validateOpenSourceChunk attempt next offset limit reconstructionBytes c then
          return (ByteArray.empty, .internal message)
        let bytes := encodeOpenSourceChunk c
        if bytes.size > maxPageBytes then return (ByteArray.empty, .resourceExhausted "open source range too large")
        return (bytes, .ok)

end Hydra.Evaluator.Grpc
