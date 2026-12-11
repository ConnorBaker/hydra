import Hydra.Evaluator.Grpc
import Hydra.Evaluator.Iets
import Hydra.Evaluator.SQLiteJournal

open Hydra.Evaluator Std.Async Std.Net
open Hydra.Evaluator.Journal (Attempt ReportChunks)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def withPeer (server : _root_.Grpc.Server) (run : Grpc.Endpoint → IO Unit) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 endpoint ← listener.getSockName | throw (IO.userError "expected an IPv4 report fixture")
    let stopped ← IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) do
      while !(← stopped.get) do
        match ← listener.accept.block.toBaseIO with
        | .error cause => unless ← stopped.get do throw cause
        | .ok socket =>
          try
            (H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor).block
          finally
            socket.close
    try
      run ⟨"127.0.0.1", endpoint.port, 20000⟩
    finally
      stopped.set true
      listener.close
      IO.ofExcept (← IO.wait peer)
  finally
    listener.close

private def attempt : Attempt := ⟨41, 7⟩
private def source := "original effective input".toUTF8
private def marker : Journal.Terminal ByteArray := ⟨2, "sealed outcome".toUTF8⟩

private def largeReport : ByteArray := Id.run do
  let mut body := "{\"attrPath\":[\"fixture\",\"large\"],\"fatal\":false,\"error\":\"".toUTF8
  for letter in #[97, 98, 99, 100] do
    body := body ++ ByteArray.mk (Array.replicate Grpc.maxChunkBytes letter)
  return body ++ " final bytes\"}".toUTF8

private def checkSQLite (sqlite : String) (database : System.FilePath) : IO Unit := do
  require (largeReport.size > Grpc.maxPageBytes) "large report fit the ordinary page fixture"
  let journal ← SQLiteJournal.openJournal sqlite database
  require ((← journal.begin attempt source) == .created) "could not bind the original source"
  require ((← journal.append attempt 0 largeReport) == .appended) "could not retain the large report"
  let tail := "{\"attrPath\":[\"tail\"],\"fatal\":false,\"error\":\"later\"}".toUTF8
  require ((← journal.append attempt 1 tail) == .appended) "could not append the later ordinal"
  require ((← journal.seal attempt marker) == .sealed) "could not retain the original terminal bound"
  let pageOnly := Grpc.register _root_.Grpc.Server.empty journal.reader
  withPeer pageOnly fun endpoint => do
    let .error (.status status) ← Grpc.readPage endpoint attempt 0 1
      | throw (IO.userError "the page-only peer supplied unexpected oversized evidence")
    require (status.code == .resourceExhausted) "fallback obscured the original page-only refusal"
  let offsets ← IO.mkRef (#[] : Array Nat)
  let server := Grpc.registerChunks pageOnly fun requested ordinal offset limit metadataBytes => do
    require (requested == attempt && ordinal == 0 && limit == Grpc.maxChunkBytes)
      "chunk replay changed the original attempt or report ordinal"
    offsets.modify (·.push offset)
    SQLiteJournal.reportChunks sqlite database requested ordinal offset limit metadataBytes
  withPeer server fun endpoint => do
    let reader := Grpc.reader endpoint
    let .page first ← reader.readPage attempt 0 2
      | throw (IO.userError "the large retained report was not recovered")
    let #[entry] := first.reports | throw (IO.userError "recovery must return one whole report")
    let some line := String.fromUTF8? entry.report | throw (IO.userError "reconstructed JSON is not UTF-8")
    let report ← IO.ofExcept (Iets.parseLine line)
    require (first.attempt == attempt && first.start == 0 && first.source == source &&
        entry.ordinal == 0 && entry.report == largeReport && report.name == ["fixture", "large"] &&
        first.terminal == some marker) "reconstruction changed the report or its attribution"
    let .page next ← reader.readPage attempt 1 2
      | throw (IO.userError "normal paging did not resume at the next ordinal")
    let #[entry] := next.reports | throw (IO.userError "the next page changed its report count")
    require (next.start == 1 && entry.ordinal == 1 && entry.report == tail &&
        next.source == source && next.terminal == some marker) "the large report shifted the physical cursor"
    require ((← offsets.get) == (List.range 5).toArray.map (· * Grpc.maxChunkBytes))
      "recovery used a skipped, overlapping, or out-of-range byte cursor"

private def checkChangedSource : IO Unit := do
  let changed ← IO.mkRef true
  let offsets ← IO.mkRef (#[] : Array Nat)
  let chunks : ReportChunks ByteArray ByteArray := fun requested ordinal offset limit _ => do
    offsets.modify (·.push offset)
    let first := Grpc.maxChunkBytes
    let total := first + 1
    let source := if offset > 0 && (← changed.get) then "other logical journal".toUTF8 else source
    return .chunk ⟨requested, ordinal, offset, total, source, some marker,
      ByteArray.mk (Array.replicate (min limit (total - offset)) 97)⟩
  withPeer (Grpc.registerChunks _root_.Grpc.Server.empty chunks) fun endpoint => do
    let result ← Grpc.readRetainedReport endpoint (← endpoint.deadline) attempt 0
    let .error (.invalidReply _) := result
      | throw (IO.userError "one page combined report bytes from different source bindings")
    changed.set false
    let .ok (.page recovered) ← Grpc.readRetainedReport endpoint (← endpoint.deadline) attempt 0
      | throw (IO.userError "the original ordinal was not recoverable after rejecting a range")
    let #[entry] := recovered.reports | throw (IO.userError "retry did not recover one complete report")
    require (entry.ordinal == 0 && recovered.source == source && recovered.terminal == some marker &&
        entry.report == ByteArray.mk (Array.replicate (Grpc.maxChunkBytes + 1) 97) &&
        (← offsets.get) == #[0, Grpc.maxChunkBytes, 0, Grpc.maxChunkBytes])
      "retry carried an unconfirmed prefix or changed its original attribution"

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected pinned SQLite and an isolated database")
  checkSQLite sqlite ⟨database⟩
  checkChangedSource
