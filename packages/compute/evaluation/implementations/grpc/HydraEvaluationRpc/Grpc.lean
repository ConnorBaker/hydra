module

public import HydraEvaluationRpc.Grpc.Client
public import Grpc.Server

/-! Register page and unified blob-range handlers on a trusted evaluator.
Read-only callers can import `HydraEvaluationRpc.Grpc.Client`. -/

public section

namespace Hydra.Evaluator.Grpc

open Hydra.Evaluator.Journal (Attempt Reader ReadResult BlobChunks BlobChunkResult)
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

/-- Backend handlers supplied to `registerBlobChunks`. Unconfigured `BlobKind`
handlers return `UNIMPLEMENTED` so partial-capability fallback remains intact. -/
structure BlobHandlers where
  /-- Inline-metadata report slice handler (`maxMetadataBytes` applied separately). -/
  report? : Option (BlobChunks (Journal.ReportHeader ByteArray) (Journal.Terminal ByteArray)) := none
  /-- Sealed terminal source+outcome slice handler. -/
  terminal? : Option (BlobChunks Journal.TerminalHeader Empty) := none
  /-- Single record-component slice handler (`source`/`report`/`outcome`). -/
  record? : Option (Attempt → Nat → Journal.RecordField → Nat → Nat → Nat →
    IO (BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal)) := none
  /-- Open-frontier source slice handler. -/
  openSource? : Option (BlobChunks Journal.OpenSourceHeader Empty) := none

private def serveBlobResult {Header Seal : Type}
    (attempt : Attempt) (query : BlobQuery) (offset limit budget : Nat)
    (notFound : String) (read : IO (BlobChunkResult Header Seal))
    (check : Journal.BlobChunk Header Seal → Except String BlobPayload) :
    IO (ByteArray × _root_.Grpc.Status) := do
  match ← read.toBaseIO with
  | .error _ => return (ByteArray.empty, .unavailable "blob range read failed")
  | .ok .absent => return (ByteArray.empty, { code := .notFound, message := notFound })
  | .ok .tooLarge => return (ByteArray.empty, .resourceExhausted "blob range exceeds budget")
  | .ok (.chunk chunk) =>
    match check chunk with
    | .error message => return (ByteArray.empty, .internal message)
    | .ok payload =>
      if let .report r := payload then
        if r.header.size > budget then
          return (ByteArray.empty, .resourceExhausted "retained report exceeds the reconstruction limit")
      if let .error message := validateBlobPayload attempt query offset limit budget payload then
        return (ByteArray.empty, .internal message)
      let bytes := encodeBlobPayload payload
      if bytes.size > maxPageBytes then
        return (ByteArray.empty, .resourceExhausted "blob range reply is too large")
      return (bytes, .ok)

/-- Register the unified `ReadBlobChunk` (and optional `ReadBlobChunkAtAuthority`)
RPC dispatching over the configured `BlobHandlers`. Unconfigured kinds reply with
`UNIMPLEMENTED` so partial-capability peers preserve fallback behavior. -/
def registerBlobChunks (base : _root_.Grpc.Server) (handlers : BlobHandlers)
    (authority : Option JournalAuthority.Id := none)
    (reconstructionBytes : Nat := maxReportBytes) : _root_.Grpc.Server :=
  registerRead base .blob authority fun request => do
    if request.size > maxRequestBytes then
      return (ByteArray.empty, .resourceExhausted "blob request is too large")
    match decodeBlobRequest request reconstructionBytes with
    | .error message => return (ByteArray.empty, .invalidArgument message)
    | .ok (attempt, query, offset, limit) =>
      match query with
      | .report ordinal =>
        let some read := handlers.report?
          | return (ByteArray.empty, { code := .unimplemented, message := "report chunks unsupported" })
        serveBlobResult attempt query offset limit reconstructionBytes "the exact report range is not retained"
          (read attempt ordinal offset limit maxMetadataBytes) (fun c => .ok (.report c))
      | .terminal count =>
        let some read := handlers.terminal?
          | return (ByteArray.empty, { code := .unimplemented, message := "terminal chunks unsupported" })
        serveBlobResult attempt query offset limit reconstructionBytes "no retained terminal at this report count"
          (read attempt count offset limit reconstructionBytes) (fun c => .ok (.terminal c))
      | .record ordinal field =>
        let some read := handlers.record?
          | return (ByteArray.empty, { code := .unimplemented, message := "record chunks unsupported" })
        serveBlobResult attempt query offset limit reconstructionBytes "no retained record at this position"
          (read attempt ordinal field offset limit reconstructionBytes) (fun c => .ok (.record c))
      | .openSource next =>
        let some read := handlers.openSource?
          | return (ByteArray.empty, { code := .unimplemented, message := "open source chunks unsupported" })
        serveBlobResult attempt query offset limit reconstructionBytes "no open source at this ordinal"
          (read attempt next offset limit reconstructionBytes) (fun c => .ok (.openSource c))

end Hydra.Evaluator.Grpc
