import HydraEvaluationPostgres.Protected.Reads
import HydraEvaluationRpc.Grpc
import HydraEvaluationSQLite.Journal
import HydraIngestion.Remote

open Hydra.Evaluator Std.Async Std.Net
open Hydra.Evaluator.Journal

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

-- Compare the byte observations and statuses, never the provider-specific
-- snapshot labels. Only stability within one protected journal is required.
private structure Reads where
  store : Store ByteArray ByteArray ByteArray
  bounded : Nat → Attempt → Nat → Nat → IO (Option Grpc.PageWire.BytesResult)
  reports : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray)
  records : Attempt → Nat → RecordField → Nat → Nat → Nat → IO (BlobChunkResult RecordBlobHeader RecordSeal)
  terminal : BlobChunks TerminalHeader Empty
  frontier : BlobChunks OpenSourceHeader Empty

private def small : Attempt := ⟨18446744073709551615, 7⟩

private def exercise (r : Reads) : IO Unit := do
  let binding := ByteArray.mk #[0, 1, 254, 255]
  let report := ByteArray.mk #[255, 2, 0, 4, 5, 6]
  let outcome := ByteArray.mk #[255, 0, 3]
  let marker : Terminal ByteArray := ⟨2, outcome⟩
  let some .unknown ← r.bounded 0 small 0 1 | throw (IO.userError "missing attempt became a page")
  require ((← r.store.begin small binding) == .created) "missing attempt"
  let .tooLarge ← r.frontier small 0 0 2 3 | throw (IO.userError "oversized open source")
  let .absent ← r.frontier small 0 5 2 3 | throw (IO.userError "open offset must precede budget")
  let .chunk src ← r.frontier small 0 1 3 4 | throw (IO.userError "absent open source")
  require (src.bytes == binding.extract 1 4 && src.header.sourceSize == 4) "open source bytes"
  require ((← r.store.append small 0 report) == .appended) "missing report"
  let .absent ← r.frontier small 0 0 2 4 | throw (IO.userError "stale open frontier")
  let .absent ← r.records small 0 .outcome 0 1 7 | throw (IO.userError "premature outcome")
  let .chunk before ← r.records small 0 .report 1 2 6 | throw (IO.userError "absent report")
  require (before.bytes == report.extract 1 3 && before.terminal.isNone) "wrong open report range"
  let .tooLarge ← r.records small 0 .source 0 1 5 | throw (IO.userError "ignored report allowance")
  require ((← r.store.append small 1 outcome) == .appended &&
    (← r.store.«seal» small marker) == .sealed) "failed to seal"
  let .absent ← r.frontier small 2 0 1 4 | throw (IO.userError "sealed open source")
  let some (.offsetAhead 2) ← r.bounded 0 small 3 2 | throw (IO.userError "wrong end")
  let .none ← r.bounded 12 small 0 2 | throw (IO.userError "oversized first report")
  let some (.page partialPage) ← r.bounded 13 small 0 2 | throw (IO.userError "no exact prefix")
  require (partialPage = ⟨small, binding, 0, #[⟨0, report⟩], some marker⟩) "wrong bounded prefix"
  let some (.page full) ← r.bounded 16 small 0 2 | throw (IO.userError "no complete prefix")
  require (full = ⟨small, binding, 0, #[⟨0, report⟩, ⟨1, outcome⟩], some marker⟩) "wrong full page"
  let .none ← r.bounded 6 small 2 1 | throw (IO.userError "ignored metadata allowance")
  let some (.page last) ← r.bounded 7 small 2 1 | throw (IO.userError "no exact end")
  require (last = ⟨small, binding, 2, #[], some marker⟩) "wrong sealed end"
  let .tooLarge ← r.reports small 0 0 1 6 | throw (IO.userError "oversized metadata")
  let .chunk row ← r.reports small 0 4 9 7 | throw (IO.userError "no partial suffix")
  require (row.bytes == report.extract 4 6 && row.header.source == binding && row.terminal == some marker)
    "wrong report suffix"
  let .chunk empty ← r.reports small 0 6 1 7 | throw (IO.userError "no empty end")
  require empty.bytes.isEmpty "nonempty end"
  let .absent ← r.reports small 0 4294967296 1 7 | throw (IO.userError "past-end offset wrapped")
  let .tooLarge ← r.records small 0 .report 0 1 6 | throw (IO.userError "ignored seal allowance")
  let .chunk after ← r.records small 0 .outcome 0 3 7 | throw (IO.userError "missing outcome")
  require (before.header.snapshot == after.header.snapshot && after.bytes == outcome &&
    after.terminal.any (fun stamp => stamp.reportCount == 2 && stamp.outcomeSize == 3))
    "seal changed the record identity"
  let .absent ← r.terminal small 1 0 1 7 | throw (IO.userError "wrong terminal count")
  let .tooLarge ← r.terminal small 2 0 1 6 | throw (IO.userError "oversized terminal")
  let .tooLarge ← r.terminal small 2 8 1 6 | throw (IO.userError "sealed budget must precede offset")
  let .chunk split ← r.terminal small 2 3 3 7 | throw (IO.userError "missing split")
  let .chunk suffix ← r.terminal small 2 5 3 7 | throw (IO.userError "missing terminal suffix")
  require (split.bytes == (binding ++ outcome).extract 3 6 && split.header.sourceSize == 4 &&
    suffix.bytes == outcome.extract 1 3 && suffix.header.snapshot == split.header.snapshot) "wrong split or suffix"
  let blank : Attempt := ⟨0, 0⟩
  require ((← r.store.begin blank .empty) == .created &&
    (← r.store.append blank 0 .empty) == .appended &&
    (← r.store.«seal» blank ⟨1, .empty⟩) == .sealed) "empty record refused"
  let .chunk c ← r.records blank 0 .outcome 0 1 0 | throw (IO.userError "missing empty outcome")
  require (c.terminal.isSome && c.bytes.isEmpty) "empty seal became open"

private def withPeer (server : _root_.Grpc.Server) (run : Grpc.Endpoint → IO α) : IO α := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 4
    let .v4 endpoint ← listener.getSockName | throw (IO.userError "expected an IPv4 report fixture")
    let stopped ← IO.mkRef false
    let peer ← IO.asTask (prio := .dedicated) (do
      while !(← stopped.get) do
        let socket ← try listener.accept catch cause =>
          unless ← stopped.get do throw cause
          continue
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) server.handlerFor
        finally
          socket.close : Async Unit).block
    -- A deadline can close the socket while the peer is still writing.
    -- Preserve the caller's failure alongside any resulting peer error.
    let result ← (run ⟨"127.0.0.1", endpoint.port, 120000⟩).toBaseIO
    stopped.set true
    listener.close
    match result, ← IO.wait peer with
    | .error caller, .error responder =>
      throw (IO.userError s!"report caller: {caller}\nreport peer: {responder}")
    | .error cause, _ | _, .error cause => throw cause
    | .ok value, .ok () => return value
  finally
    listener.close

-- Seed the raw journal directly. This exceeds the ordinary page budget
-- and does not rely on any Start profile admitting such a source.
private def openReplay {id : JournalAuthority.Id} (psql : System.FilePath)
    (config : PostgresJournal.Config) (writer : PostgresJournal.Protected id) : IO Unit := do
  let attempt : Attempt := ⟨7, 2⟩
  let m := Grpc.maxChunkBytes
  let source := ByteArray.mk (Array.replicate (2*m) 0 ++ Array.replicate (2*m) 253) |>.push 254
  let marker : Terminal ByteArray := ⟨0, ByteArray.mk #[255, 0, 1]⟩
  require ((← writer.store.begin attempt source) == .created) "could not seed the open frontier"
  let peer ← PostgresJournal.openProtected psql config id Grpc.maxReportBytes (some Grpc.maxReportBytes)
  let .none ← peer.readBounded Grpc.maxPageBytes attempt 0 1
    | throw (IO.userError "open page unexpectedly fit")
  let terminal ← IO.mkRef (#[] : Array Nat)
  let frontier ← IO.mkRef (#[] : Array Nat)
  let closing ← IO.mkRef false
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty peer.readBounded (some id)
  let server := Grpc.registerBlobChunks pages
    { report? := some peer.reportChunks
      terminal? := some fun key count offset limit budget => do
        terminal.modify (·.push offset)
        peer.terminalChunks key count offset limit budget
      openSource? := some fun key next offset limit budget => do
        frontier.modify (·.push offset)
        let result ← peer.openSourceChunks key next offset limit budget
        if offset == 0 && (← closing.get) then
          require ((← writer.store.«seal» attempt marker) == .sealed) "could not seal between ranges"
        return result } (some id)
  let expected : Page ByteArray ByteArray ByteArray := ⟨attempt, source, 0, #[], none⟩
  let offsets := #[0, m, 2*m, 3*m, 4*m]
  withPeer server fun ep => do
    let reader := (Grpc.readerAtAuthority ep id).verifyPage _root_.id expected
    let .ok first ← Remote.poll reader.reader (.initial attempt source) 1
      | throw (IO.userError "missing open page")
    require (first.cursor.received.isEmpty && first.cursor.terminal.isNone &&
      (← terminal.get) == #[0] && (← frontier.get) == offsets) "wrong open reconstruction"
    terminal.set #[]
    frontier.set #[]
    closing.set true
    let .error failure ← (Remote.poll reader.reader first.cursor 1).toBaseIO
      | throw (IO.userError "open suffix survived a concurrent seal")
    require (failure.toString.contains s!"gRPC status {_root_.Grpc.StatusCode.notFound.toUInt32}:" &&
      failure.toString.contains "no open source at this ordinal" &&
      (← terminal.get) == #[0] && (← frontier.get) == #[0, m]) "wrong open suffix refusal"
    terminal.set #[]
    frontier.set #[]
    let retry := (Grpc.readerAtAuthority ep id).verifyPage _root_.id { expected with terminal := some marker }
    let .ok done ← Remote.poll retry.reader first.cursor 1
      | throw (IO.userError "missing seal on fresh poll")
    require (done.cursor.received.isEmpty && done.cursor.outcome == some marker.outcome &&
      (← terminal.get) == offsets && (← frontier.get).isEmpty) "retry did not restart at terminal zero"
  IO.println "PostgreSQL rejected an open suffix after a seal and replayed the terminal from byte zero"

-- A read-only snapshot can finish before promotion. The live listener
-- must recheck the epoch on its next request, even for an immutable seal.
private def terminalReplay {id : JournalAuthority.Id} (psql : System.FilePath)
    (config : PostgresJournal.Config) (old : PostgresJournal.Protected id) : IO Unit := do
  let attempt : Attempt := ⟨6, 1⟩
  let m := Grpc.maxChunkBytes
  let source := ByteArray.mk (Array.replicate m 253) |>.push 0
  let outcome := ByteArray.mk (Array.replicate m 255 ++ Array.replicate m 1 ++ Array.replicate m 2)
  let marker : Terminal ByteArray := ⟨0, outcome⟩
  require ((← old.store.begin attempt source) == .created &&
    (← old.store.«seal» attempt marker) == .sealed) "could not seed a terminal-only page"
  let .none ← old.readBounded Grpc.maxPageBytes attempt 0 1
    | throw (IO.userError "terminal page unexpectedly fit")
  let seen ← IO.mkRef (#[] : Array Nat)
  let epoch ← IO.mkRef config.epoch
  let serve := fun (h : PostgresJournal.Protected id) (promote : Bool) =>
    let pages := Grpc.registerBounded _root_.Grpc.Server.empty h.readBounded (some id)
    Grpc.registerBlobChunks pages
      { report? := some h.reportChunks
        terminal? := some fun key count offset limit budget => do
          seen.modify (·.push offset)
          let result ← h.terminalChunks key count offset limit budget
          if promote && offset == 0 then
            epoch.set (← PostgresJournal.advance psql config id (some Grpc.maxReportBytes))
          return result } (some id)
  let expected : Page ByteArray ByteArray ByteArray := ⟨attempt, source, 0, #[], some marker⟩
  let poll := fun ep => Remote.poll
    ((Grpc.readerAtAuthority ep id).verifyPage _root_.id expected).reader (.initial attempt source) 1
  withPeer (serve old true) fun ep => do
    let .error failure ← (poll ep).toBaseIO
      | throw (IO.userError "old listener completed a terminal read after promotion")
    require (failure.toString.contains s!"gRPC status {_root_.Grpc.StatusCode.unavailable.toUInt32}:" &&
      (← seen.get) == #[0, m] && (← epoch.get) != config.epoch) "wrong terminal interruption"
  let .error _ ← (old.terminalChunks attempt 0 m m Grpc.maxReportBytes).toBaseIO
    | throw (IO.userError "stale terminal handle served a suffix")
  let next ← PostgresJournal.openProtected psql { config with epoch := ← epoch.get } id
    Grpc.maxReportBytes (some Grpc.maxReportBytes)
  seen.set #[]
  withPeer (serve next false) fun ep => do
    let .ok done ← poll ep | throw (IO.userError "missing terminal replay")
    require (done.cursor.received.isEmpty && done.cursor.outcome == some outcome &&
      (← seen.get) == #[0, m, 2*m, 3*m, 4*m]) "wrong terminal replay or split"
  IO.println "PostgreSQL fenced a live terminal suffix and replayed the sealed page from byte zero"

private def replay {id : JournalAuthority.Id} (psql : System.FilePath) (config : PostgresJournal.Config)
    (writer : PostgresJournal.Protected id) : IO Unit := do
  let attempt : Attempt := ⟨5, 1⟩
  let source := "protected".toUTF8
  let first := ByteArray.mk #[0, 255]
  let m := Grpc.maxChunkBytes
  let report := ByteArray.mk (Array.replicate (2*m + 1) 254)
  let marker : Terminal ByteArray := ⟨2, ByteArray.mk (Array.replicate (2*m) 0)⟩
  require ((← writer.store.begin attempt source) == .created &&
    (← writer.store.append attempt 0 first) == .appended &&
    (← writer.store.append attempt 1 report) == .appended) "could not seed the protected prefix"
  let seen ← IO.mkRef (#[] : Array (RecordField × Nat))
  let serve := fun (h : PostgresJournal.Protected id) (interrupt : Bool) =>
    let pages := Grpc.registerBounded _root_.Grpc.Server.empty h.readBounded (some id)
    Grpc.registerBlobChunks pages
      { report? := some h.reportChunks
        terminal? := some h.terminalChunks
        openSource? := some h.openSourceChunks
        record? := some fun key ordinal field offset limit budget => do
          seen.modify (·.push (field, offset))
          let result ← h.recordChunks key ordinal field offset limit budget
          if interrupt && field == .report && offset == m then throw (IO.userError "lost range")
          return result } (some id)
  let peer ← PostgresJournal.openProtected psql config id Grpc.maxReportBytes (some Grpc.maxReportBytes)
  let cursor ← withPeer (serve peer true) fun ep => do
    let reader := Grpc.readerAtAuthority ep id
    let .ok prefixPage ← Remote.poll reader.reader (.initial attempt source) 1
      | throw (IO.userError "missing ordinary first page")
    require (prefixPage.cursor.received == #[first] && prefixPage.cursor.terminal.isNone)
      "bad open prefix"
    require ((← writer.store.«seal» attempt marker) == .sealed) "missing seal"
    let .error failure ← (Remote.poll reader.reader prefixPage.cursor 1).toBaseIO
      | throw (IO.userError "an interrupted range advanced the cursor")
    require (failure.toString.contains s!"gRPC status {_root_.Grpc.StatusCode.unavailable.toUInt32}:" &&
      (← seen.get) == #[(.source, 0), (.report, 0), (.report, m)]) "wrong suffix interruption"
    return prefixPage.cursor
  -- The old listener has stopped. Change the application epoch on the
  -- same physical journal. A stale handle cannot serve even a first range.
  let epoch ← PostgresJournal.advance psql config id (some Grpc.maxReportBytes)
  let .error _ ← (peer.recordChunks attempt 1 .source 0 1 Grpc.maxReportBytes).toBaseIO
    | throw (IO.userError "stale journal reader survived fencing")
  let next ← PostgresJournal.openProtected psql { config with epoch } id Grpc.maxReportBytes
    (some Grpc.maxReportBytes)
  seen.set #[]
  withPeer (serve next false) fun ep => do
    let expected : Page ByteArray ByteArray ByteArray := ⟨attempt, source, 1, #[⟨1, report⟩], some marker⟩
    let reader := (Grpc.readerAtAuthority ep id).verifyPage _root_.id expected
    let .ok done ← Remote.poll reader.reader cursor 1 | throw (IO.userError "lost resumed report")
    require (done.cursor.received == #[first, report] && done.cursor.outcome == some marker.outcome &&
      (← seen.get) == #[(.source, 0), (.report, 0), (.report, m), (.report, 2*m),
        (.outcome, 0), (.outcome, m)]) "wrong report replay or outcome"
  -- Only this fixture can damage its own database. A missing row inside
  -- the prefix must never count as expiration or a normal range absence.
  discard <| IO.Process.run {cmd := psql.toString, args := #["--no-psqlrc", "--dbname", "evaluation_ranges",
    "--command", "DELETE FROM hydra_evaluation_journal.reports WHERE number = 7 AND ordinal = 1"]}
  let .error _ ← (next.readBounded 13 small 0 2).toBaseIO
    | throw (IO.userError "omitted ordinal concealed a gap")
  let .error _ ← (next.reportChunks small 1 0 1 7).toBaseIO
    | throw (IO.userError "committed row disappeared as a normal absence")
  IO.println "PostgreSQL interrupted record replay passed across two listeners and writer epochs"
  terminalReplay psql { config with epoch } next

private def setup (psql sqlite dir : System.FilePath) : IO Unit := do
  let some host ← IO.getEnv "PGHOST" | throw (IO.userError "missing socket")
  let some port ← IO.getEnv "PGPORT" | throw (IO.userError "missing port")
  let some user ← IO.getEnv "PGUSER" | throw (IO.userError "missing user")
  let services := dir / "services"
  IO.FS.writeFile services s!"[ranges]\nhost={host}\nport={port}\ndbname=evaluation_ranges\nuser={user}\n"
  let config : PostgresJournal.Config := ⟨"ranges", services, 0⟩
  let id ← PostgresJournal.provision psql config (some Grpc.maxReportBytes)
  let h ← PostgresJournal.openProtected psql config id Grpc.maxReportBytes (some Grpc.maxReportBytes)
  exercise ⟨h.store, h.readBounded, h.reportChunks, h.recordChunks, h.terminalChunks, h.openSourceChunks⟩
  let db := dir / "reference.sqlite"
  let localId ← JournalAuthority.SQLite.provision sqlite db
  let journal ← SQLiteJournal.openProtected sqlite db localId
  exercise ⟨journal.store, SQLiteJournal.readBounded sqlite db (some localId), journal.reportChunks,
    SQLiteJournal.recordChunks sqlite db (some localId), SQLiteJournal.terminalChunks sqlite db (some localId),
    SQLiteJournal.openSourceChunks sqlite db (some localId)⟩
  IO.println "PostgreSQL and SQLite agreed on bounded page and range observations"
  openReplay psql config h
  replay psql config h

def main (args : List String) : IO Unit := do
  let [psql, sqlite] := args | throw (IO.userError "expected PSQL SQLITE")
  IO.FS.withTempDir fun dir => do setup psql sqlite (← IO.FS.realPath dir)
