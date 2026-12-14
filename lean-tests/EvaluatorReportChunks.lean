import HydraEvaluationShardGrpc.Calls
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraNix.Iets.Report
import HydraEvaluation.SQLiteJournal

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
    -- A deadline can close the socket while the peer is still writing.
    -- Preserve the caller's failure alongside any resulting peer error.
    let result ← (run ⟨"127.0.0.1", endpoint.port, 20000⟩).toBaseIO
    stopped.set true
    listener.close
    match result, ← IO.wait peer with
    | .error caller, .error responder =>
      throw (IO.userError s!"report caller: {caller}\nreport peer: {responder}")
    | .error cause, _ | _, .error cause => throw cause
    | _, _ => pure ()
  finally
    listener.close

private def attempt : Attempt := ⟨41, 7⟩
private def source := "original effective input".toUTF8
private def marker : Journal.Terminal ByteArray := ⟨2, "sealed outcome".toUTF8⟩

-- Two qualified endpoints can echo the same identity after a writable
-- copy. Neither endpoint ever held the combined two-page observation.
private def checkFork (sqlite : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let left := dir / "left.sqlite"
  let right := dir / "right.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite left
  let first := (← SQLiteJournal.openProtected sqlite left id).store
  require ((← first.begin attempt source) == .created) "missing original begin"
  discard <| IO.Process.run {
    cmd := sqlite, cwd := some dir
    args := #["left.sqlite", "VACUUM INTO 'right.sqlite';"] }
  let second := (← SQLiteJournal.openProtected sqlite right id).store
  let x := "x".toUTF8
  let y := "y".toUTF8
  for (store, payload) in [(first, x), (second, y)] do
    for i in [0, 1] do
      require ((← store.append attempt i payload) == .appended) "missing fork row"
    require ((← store.seal attempt marker) == .sealed) "missing fork seal"
    let .page page ← store.reader.readPage attempt 0 2 | throw (IO.userError "missing fork")
    require (page.reports.map (·.report) == #[payload, payload] && page.terminal == some marker)
      "fork history changed"
  let server := fun db => Grpc.registerBounded _root_.Grpc.Server.empty
    (SQLiteJournal.readBounded sqlite db (some id)) (some id)
  withPeer (server left) fun a => do
    let .ok p ← Remote.poll (Grpc.readerAtAuthority a id).reader (.initial attempt source) 1
      | throw (IO.userError "first fork page refused")
    require (p.cursor.terminal == some marker && p.cursor.outcome.isNone) "premature completion"
    withPeer (server right) fun b => do
      let .ok q ← Remote.poll (Grpc.readerAtAuthority b id).reader p.cursor 1
        | throw (IO.userError "second fork page refused")
      require (q.cursor.received == #[x, y] && q.cursor.outcome == some marker.outcome)
        "expected a completed cursor mixing the two journal copies"

private def largeReport : ByteArray := Id.run do
  let mut body := "{\"attrPath\":[\"fixture\",\"large\"],\"fatal\":false,\"error\":\"".toUTF8
  for letter in #[97, 98, 99, 100] do
    body := body ++ ByteArray.mk (Array.replicate Grpc.maxChunkBytes letter)
  return body ++ " final bytes\"}".toUTF8

-- The reader checks the authority echo even on fallback. It still relies on
-- that authority to serve immutable slices. Here both reports are valid JSON.
private def checkSplice (reader : Journal.Reader ByteArray ByteArray ByteArray) : IO Unit := do
  let id ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')))
  let a := largeReport
  let b := (a.set! 128 120).set! (Grpc.maxChunkBytes + 128) 121
  let hybrid := a.extract 0 Grpc.maxChunkBytes ++ b.extract Grpc.maxChunkBytes b.size
  require (a.size == b.size && hybrid != a && hybrid != b) "the splice did not distinguish both reports"
  let offsets ← IO.mkRef (#[] : Array Nat)
  let server := Grpc.register _root_.Grpc.Server.empty reader (some id)
  let chunks : ReportChunks ByteArray ByteArray := fun requested ordinal offset limit _ => do
    offsets.modify (·.push offset)
    let body := if offset == 0 then a else b
    return .chunk ⟨requested, ordinal, offset, body.size, source, some marker, body.extract offset (offset + limit)⟩
  withPeer (Grpc.registerChunks server chunks (some id)) fun endpoint => do
    let .ok receipt ← Grpc.readPageAtAuthority endpoint id attempt 0 1
      | throw (IO.userError "metadata alone unexpectedly prevented the equal-size splice")
    let .page page := receipt.value | throw (IO.userError "splice did not return a page")
    let #[entry] := page.reports | throw (IO.userError "expected exactly one hybrid report")
    require (page.attempt == attempt && page.start == 0 && page.source == source && page.terminal == some marker &&
        entry.ordinal == 0 && entry.report == hybrid &&
        (← offsets.get) == (List.range 5).toArray.map (· * Grpc.maxChunkBytes))
      "qualified reconstruction did not expose the exact equal-metadata splice"
    let some line := String.fromUTF8? entry.report | throw (IO.userError "hybrid is not UTF-8")
    discard <| IO.ofExcept (Iets.parseLine line)

-- Choose a prefix by raw bytes. A zero-byte report still consumes an
-- ordinal. A later small report must never leap over the first overflow.
private def checkBounded (sqlite database : System.FilePath)
    (journal : Journal.Store ByteArray ByteArray ByteArray) : IO Unit := do
  let key : Attempt := ⟨41, 8⟩
  let binding := "i".toUTF8
  let read := fun budget start => SQLiteJournal.readBounded sqlite database none budget key start 4
  let some .unknown ← read 0 0 | throw (IO.userError "lost unknown attempt")
  require ((← journal.begin key binding) == .created) "could not create bounded journal attempt"
  let rows := #["a".toUTF8, ByteArray.empty, "xyz".toUTF8, "z".toUTF8]
  for row in rows, i in [:rows.size] do
    require ((← journal.append key i row) == .appended) "could not append bounded page fixture"
  let some (.page running) ← read 2 0 | throw (IO.userError "lost running prefix")
  require (running.terminal.isNone && running.reports.map (·.report) == rows.extract 0 2)
    "byte bound changed the open prefix"
  let terminal : Journal.Terminal ByteArray := ⟨4, "t".toUTF8⟩
  require ((← journal.seal key terminal) == .sealed) "could not seal bounded page fixture"
  let some (.page first) ← read 3 0 | throw (IO.userError "lost exact prefix")
  let .none ← read 3 2 | throw (IO.userError "omitted the oversized current report")
  let some (.page last) ← read 6 2 | throw (IO.userError "lost resumed prefix")
  let cursor : Remote.Cursor ByteArray ByteArray ByteArray := .initial key binding
  let .ok prior := cursor.acceptPage first 4 | throw (IO.userError "invalid initial prefix")
  let .ok done := prior.cursor.acceptPage last 4 | throw (IO.userError "invalid resumed prefix")
  require (prior.cursor.next == 2 && prior.cursor.terminal == some terminal && prior.cursor.outcome.isNone &&
    last.start == 2 && last.terminal == some terminal && done.cursor.received == rows &&
    done.cursor.outcome == some terminal.outcome) "bounded read changed journal evidence"
  let .none ← read 1 4 | throw (IO.userError "oversized metadata escaped the budget")
  let some (.page endPage) ← read 2 4 | throw (IO.userError "lost terminal page")
  require (endPage.reports.isEmpty && endPage.terminal == some terminal) "changed end of journal"
  let some (.offsetAhead 4) ← read 0 5 | throw (IO.userError "lost ahead boundary")

private def checkSQLite (sqlite : String) (database : System.FilePath) : IO Unit := do
  require (largeReport.size > Grpc.maxPageBytes) "large report fit the ordinary page fixture"
  let journal ← SQLiteJournal.openJournal sqlite database
  require ((← journal.begin attempt source) == .created) "could not bind the original source"
  require ((← journal.append attempt 0 largeReport) == .appended) "could not retain the large report"
  let tail := "{\"attrPath\":[\"tail\"],\"fatal\":false,\"error\":\"later\"}".toUTF8
  require ((← journal.append attempt 1 tail) == .appended) "could not append the later ordinal"
  require ((← journal.seal attempt marker) == .sealed) "could not retain the original terminal bound"
  checkBounded sqlite database journal
  let pageOnly := Grpc.registerBounded _root_.Grpc.Server.empty
    (SQLiteJournal.readBounded sqlite database none)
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
    -- One deadline covers two oversized page reads and all five ranges.
    let endpoint := { endpoint with timeoutMs := 90000 }
    let reader : Journal.Reader ByteArray ByteArray ByteArray := ⟨fun key start limit => do
      let raw ← (Grpc.reader endpoint).readPage key start limit
      if let .page page := raw then
        require (page.terminal == some marker) "retained page omitted its original terminal"
      return raw⟩
    let .ok first ← Remote.poll reader (.initial attempt source) 2
      | throw (IO.userError "the large retained report was not recovered")
    let #[entry] := first.reports | throw (IO.userError "recovery must return one whole report")
    let some line := String.fromUTF8? entry.report | throw (IO.userError "reconstructed JSON is not UTF-8")
    let report ← IO.ofExcept (Iets.parseLine line)
    require (first.cursor.attempt == attempt && first.cursor.next == 1 && first.cursor.source == source &&
        entry.ordinal == 0 && entry.report == largeReport && report.name == ["fixture", "large"] &&
        first.cursor.terminal == some marker && first.cursor.outcome.isNone) "reconstruction changed the report or its attribution"
    let .ok next ← Remote.poll reader first.cursor 2
      | throw (IO.userError "normal paging did not resume at the next ordinal")
    let #[entry] := next.reports | throw (IO.userError "the next page changed its report count")
    require (next.cursor.next == 2 && entry.ordinal == 1 && entry.report == tail &&
        next.cursor.source == source && next.cursor.outcome == some marker.outcome) "the large report shifted the physical cursor"
    require ((← offsets.get) == (List.range 5).toArray.map (· * Grpc.maxChunkBytes))
      "recovery used a skipped, overlapping, or out-of-range byte cursor"
  checkSplice journal.reader

open Grpc.ReportRanges in
private def checkProgress : IO Unit := do
  let r : Request := ⟨some "bound", attempt, 1, 2⟩
  let start := Session.start r
  let chunk : Journal.ReportChunk ByteArray ByteArray := ⟨attempt, 1, 0, 3, source, some marker, "ab".toUTF8⟩
  let empty := { chunk with size := 0, bytes := .empty }
  let pastEnd := { chunk with terminal := some { marker with reportCount := 1 } }
  require ((start.accept ⟨r.authority, pastEnd⟩).isNone)
    "accepted an ordinal equal to the terminal report count"
  let some done := start.accept ⟨r.authority, empty⟩ | throw (IO.userError "empty report rejected")
  let some page := done.finish | throw (IO.userError "empty report unfinished")
  let #[entry] := page.reports | throw (IO.userError "empty report changed the cursor width")
  require (start.finish.isNone && entry.ordinal == 1 && entry.report.isEmpty && page.terminal == some marker &&
      (done.accept ⟨r.authority, empty⟩).isNone) "confused an empty report with an absent or unfinished report"
  let some partialRead := start.accept ⟨r.authority, chunk⟩ | throw (IO.userError "first range rejected")
  let last := { chunk with offset := 2, bytes := "c".toUTF8 }
  require (partialRead.bytes == chunk.bytes && partialRead.finish.isNone &&
      (partialRead.accept ⟨some "other", last⟩).isNone &&
      (partialRead.accept ⟨r.authority, { last with attempt := ⟨41, 8⟩ }⟩).isNone &&
      (partialRead.accept ⟨r.authority, { last with ordinal := 0 }⟩).isNone &&
      (partialRead.accept ⟨r.authority, { last with bytes := .empty }⟩).isNone &&
      (partialRead.accept ⟨r.authority, chunk⟩).isNone &&
      ((Session.start { r with limit := 0 }).accept ⟨r.authority, { chunk with bytes := .empty }⟩).isNone)
    "a partial pull finished, switched positions or accepted a non-progressing range"
  let some complete := partialRead.accept ⟨r.authority, last⟩ | throw (IO.userError "last range rejected")
  require (complete.bytes == "abc".toUTF8 && complete.finish.isSome) "the exact suffix did not finish"

private inductive Change where
  | binding | size | lostSeal | outcome | count | missing | laterSeal | lateConflict | stable
  deriving BEq, Repr

-- Deliberately break journal continuity. A page that began open omits a
-- conflicting later marker. A conflict at byte zero reaches the poller.
private def checkPrior (page : Journal.Page ByteArray ByteArray ByteArray) : IO Unit := do
  let old := { marker with outcome := "earlier outcome".toUTF8 }
  let initial : Remote.Cursor ByteArray ByteArray ByteArray := .initial attempt source
  let .ok prior := initial.acceptPage ⟨attempt, source, 0, #[⟨0, .empty⟩], some old⟩ 1
    | throw (IO.userError "expected a cursor carrying an earlier terminal marker")
  let result ← Remote.poll ⟨fun _ _ _ => pure (.page page)⟩ prior.cursor 1
  if page.terminal.isSome then
    let .error .conflictingTerminal := result | throw (IO.userError "accepted a conflicting page seal")
  else
    let .ok progress := result | throw (IO.userError "rejected a page with no marker")
    require (progress.cursor.received[0]? == some .empty && progress.cursor.next == 2 &&
        progress.cursor.outcome == some old.outcome)
      "the original terminal marker was lost"

private def checkObservations : IO Unit := do
  let mode ← IO.mkRef Change.stable
  let offsets ← IO.mkRef (#[] : Array Nat)
  let total := 2 * Grpc.maxChunkBytes + 1
  let chunks : ReportChunks ByteArray ByteArray := fun requested ordinal offset limit _ => do
    offsets.modify (·.push offset)
    let change ← mode.get
    let later := decide (offset > 0)
    if later && change == .missing then return .absent
    let binding := if later && change == .binding then "other journal".toUTF8 else source
    let size := if later && change == .size then total + 1 else total
    let terminal := match later, change with
      | false, .laterSeal | false, .lateConflict | true, .lostSeal => none
      | true, .lateConflict =>
        if offset == Grpc.maxChunkBytes then some marker else some { marker with reportCount := 3 }
      | true, .outcome => some { marker with outcome := "different".toUTF8 }
      | true, .count => some { marker with reportCount := 3 }
      | _, _ => some marker
    let byte := if change == .stable then 98 else 97
    return .chunk ⟨requested, ordinal, offset, size, binding, terminal,
      ByteArray.mk (Array.replicate (min limit (size - offset)) byte)⟩
  withPeer (Grpc.registerChunks _root_.Grpc.Server.empty chunks) fun endpoint => do
    for change in #[Change.binding, .size, .lostSeal, .outcome, .count, .missing, .stable, .laterSeal, .lateConflict] do
      mode.set change
      offsets.set #[]
      let result ← Grpc.readRetainedReport endpoint (← endpoint.deadline) attempt 1
      let expected := if [Change.stable, .laterSeal, .lateConflict].contains change then
          #[0, Grpc.maxChunkBytes, 2 * Grpc.maxChunkBytes]
        else #[0, Grpc.maxChunkBytes]
      require ((← offsets.get) == expected) s!"wrong retry offsets for {repr change}"
      match change, result with
      | .missing, .error (.status status) =>
        require (status.code == .notFound) "missing suffix did not stop the pull"
      | .binding, .error (.invalidReply _) | .size, .error (.invalidReply _)
      | .lostSeal, .error (.invalidReply _) | .outcome, .error (.invalidReply _)
      | .count, .error (.invalidReply _) | .lateConflict, .error (.invalidReply _) => pure ()
      | .stable, .ok (.page page) | .laterSeal, .ok (.page page) =>
        let #[entry] := page.reports | throw (IO.userError "expected a single complete report")
        let stable := change == .stable
        require (page.attempt == attempt && page.start == 1 && page.source == source &&
            page.terminal == (if stable then some marker else none) && entry.ordinal == 1 &&
            entry.report == ByteArray.mk (Array.replicate total (if stable then 98 else 97)))
          "a retry reused a discarded prefix or promoted a later seal"
        checkPrior page
      | _, _ => throw (IO.userError s!"unexpected retained read under {repr change}")

open Hydra.Controller.ParallelEvaluation in
-- The replaying worker will only serve the seal after the consumer emits the job.
private def checkShard : IO Unit := do
  let geometry ← IO.ofExcept (ShardPlanner.geometry 1 1 1)
  let chunk := geometry.owner ["job"]
  let operation := ByteArray.mk (Array.replicate 32 42)
  let input : Input := ⟨"request", source, "settings".toUTF8,
    "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-input/jobset.nix", "/bin/iets", #[], some operation, none⟩
  let profile := profileFor input geometry chunk "worker" "journal" "store"
  let binding := Profiles.journalBinding (profile.binding input.executable) input.operation
  let emitted ← IO.Promise.new (α := Unit)
  let body := "{\"attrPath\":[\"job\"],\"drvPath\":\"job.drv\",\"outputs\":{\"out\":null}}".toUTF8
  let store : Journal.Store ByteArray ByteArray ByteArray := {
    begin := fun key bytes => pure (if key == attempt && bytes == binding then .replayed else .conflict)
    append := fun _ _ _ => pure .unknown
    «seal» := fun _ _ => pure .unknown
    reader := ⟨fun key offset _ => do
      if key != attempt then return .unknown
      if offset == 0 then return .page ⟨key, binding, 0, #[⟨0, body⟩], none⟩
      require (offset == 1 && (← emitted.isResolved)) "consumer polled again before dispatching the job"
      return .page ⟨key, binding, 1, #[], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩⟩
  }
  let service ← Profiles.openService store input.executable #[profile]
  let server := Grpc.Start.register (Grpc.register _root_.Grpc.Server.empty store.reader) service
  withPeer server fun endpoint => do
    let calls := Calls.attributed (.grpc "journal" 0 endpoint) operation
    let shard : Shard geometry Grpc.Start.Error := ⟨chunk, attempt, "journal", "store", profile.key, calls⟩
    let polling : Remote.Polling := ⟨0, pure (), pure false⟩
    let emit := fun event : Event => do
      require (event.origin.binding == binding && event.ordinal == 0 && event.original.toUTF8 == body &&
        event.report.result.isOk && !(← emitted.isResolved)) "incorrect shard callback"
      emitted.resolve ()
    let .ok refused ← runAssigned input geometry #[{ shard with calls := Calls.grpc endpoint }] 1 1 polling emit
      | throw (IO.userError "invalid tokenless shard fixture")
    let #[rejected] := refused.shards | throw (IO.userError "missing tokenless observation")
    let .error (.opening (.status status)) := rejected.outcome
      | throw (IO.userError "tokenless Start reached the attributed journal")
    require (status.code == .failedPrecondition && !(← emitted.isResolved)) "unexpected tokenless refusal"
    let .ok result ← runAssigned input geometry #[shard] 1 1 polling emit
      | throw (IO.userError "invalid attributed shard fixture")
    require (result.allSuccessfulSeals && (← emitted.isResolved)) "missing early job or terminal marker"

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected pinned SQLite and an isolated database")
  checkSQLite sqlite ⟨database⟩
  checkFork sqlite
  checkProgress
  checkObservations
  checkShard
  IO.println "Attributed shard delivered a job before the seal and rejected a tokenless start"
