import HydraWeb.Jobsets.Remote
import HydraAdmissionRpc.Shard.Calls
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationApi.Remote.RecoveryPrefix
import HydraNixApi.Iets.Report
import HydraEvaluationSQLite.Journal
import HydraWebGatewayLaws.Jobsets.Remote
import HydraTestSupport.Assertions

open Hydra.Transport.Grpc (CallError)

open Hydra.Evaluator Std.Async Std.Net
open Hydra.Evaluator.Journal (Attempt BlobChunks ReportHeader Terminal)
open Hydra.TestSupport (require)

private def withHandler (handler : H2.StreamHandler) (run : Grpc.Endpoint → IO Unit) : IO Unit := do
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
          H2.serveTransportAsync (H2.tcpTransportAsync socket) handler
        finally
          socket.close : Async Unit).block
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

private def withPeer (server : _root_.Grpc.Server) := withHandler server.handlerFor

private def attempt : Attempt := ⟨41, 7⟩
private def source := "original effective input".toUTF8
private def marker : Journal.Terminal ByteArray := ⟨2, "sealed outcome".toUTF8⟩

private def checkRecoveryPrefix (sqlite : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let originalPath := dir / "predecessor.sqlite"
  let successorPath := dir / "successor.sqlite"
  let originalId ← JournalAuthority.SQLite.provision sqlite originalPath
  let successorId ← JournalAuthority.SQLite.provision sqlite successorPath
  let original := (← SQLiteJournal.openProtected sqlite originalPath originalId).store
  let successor := (← SQLiteJournal.openProtected sqlite successorPath successorId).store
  let next : Attempt := ⟨attempt.invocation, 8⟩
  let short : Attempt := ⟨attempt.invocation, 9⟩
  let replacementSource := "original input with the replacement operation".toUTF8
  let contents := #["first diagnostic".toUTF8, "second diagnostic".toUTF8, "third diagnostic".toUTF8]
  require ((← original.begin attempt source) == .created) "missing predecessor begin"
  for i in [:contents.size] do
    require ((← original.append attempt i contents[i]!) == .appended) "missing predecessor report"
  let .page retained ← original.reader.readPage attempt 0 contents.size
    | throw (IO.userError "missing predecessor prefix")
  IO.FS.removeFile originalPath
  require ((← successor.begin next replacementSource) == .created) "missing successor begin"
  require ((← successor.append next 0 contents[0]!) == .appended) "missing early successor report"
  let later : Journal.Terminal ByteArray := ⟨4, "replacement outcome".toUTF8⟩
  let calls ← IO.mkRef (#[] : Array (Attempt × Nat × Nat))
  let edit ← IO.mkRef (fun (_ : Nat) (page : Journal.Page ByteArray ByteArray ByteArray) => page)
  let server := Grpc.registerBounded _root_.Grpc.Server.empty
    (SQLiteJournal.readBounded sqlite successorPath (some successorId)) (some successorId)
  withPeer server fun endpoint => do
    let selected := (Grpc.readerAtAuthority endpoint successorId).reader
    let reader : Journal.Reader ByteArray ByteArray ByteArray := {
      readPage := fun asked start limit => do
        calls.modify (·.push (asked, start, limit))
        match ← selected.readPage asked start (min limit 1) with
        | .page page => return .page ((← edit.get) start page)
        | other => return other }
    let compare := Remote.RecoveryPrefix.compare id reader next replacementSource
    let .ok none ← compare retained.reports 3
      | throw (IO.userError "empty open reply confirmed a prefix")
    require ((← calls.swap #[]) == #[(next, 0, 3), (next, 1, 2)]) "deferred at the wrong ordinal"
    for i in [1:contents.size] do
      require ((← successor.append next i contents[i]!) == .appended) "missing successor report"
    require ((← successor.append next 3 "only in the successor".toUTF8) == .appended) "missing suffix"
    require ((← successor.seal next later) == .sealed) "missing successor seal"
    edit.set (fun start page => if start == 0 then page else { page with terminal := none })
    let .ok (some checked) ← compare retained.reports 3
      | throw (IO.userError "short reply prevented exact prefix recovery")
    require (checked.page.attempt == next && checked.page.source == replacementSource &&
      checked.page.reports.map (·.report) == contents && checked.page.terminal == some later)
      "successor attribution or retained marker changed"
    require ((← calls.swap #[]) == #[(next, 0, 3), (next, 1, 2), (next, 2, 1)])
      "comparison skipped a report or consumed a suffix"
    let crossed := retained.reports.modify 1 fun row =>
      { row with report := row.report ++ " ".toUTF8 }
    let .error (.crossed 1) ← compare crossed 3
      | throw (IO.userError "changed report bytes confirmed a prefix")
    let wrongOrdinal := retained.reports.modify 1 fun row => { row with ordinal := 2 }
    let .error (.crossed 1) ← compare wrongOrdinal 3
      | throw (IO.userError "changed ordinal confirmed a prefix")
    let bound := Remote.RecoveryPrefix.compareBound id reader next
    let .ok (some zero) ← bound replacementSource #[] 0
      | throw (IO.userError "zero-frontier binding refused")
    require (zero.page.reports.isEmpty && zero.page.terminal == some later) "zero consumed the suffix or lost its seal"
    let .error (.read .wrongSource) ← bound source #[] 0
      | throw (IO.userError "vacuous equality accepted a crossed replacement binding")
    let .error (.crossed 1) ← bound replacementSource crossed 3
      | throw (IO.userError "grouped comparison lost nonempty prefix checks")
    let .error (.read .wrongSource) ←
      Remote.RecoveryPrefix.compare id reader next source retained.reports 3
      | throw (IO.userError "predecessor source confirmed the successor")
    edit.set (fun start page =>
      if start == 0 then page else { page with reports := #[], terminal := none })
    let .error (.read (.missingReport 1)) ← compare retained.reports 3
      | throw (IO.userError "inherited seal hid a missing report")
    edit.set (fun start page =>
      if start == 0 then page
      else { page with terminal := some { later with outcome := "crossed outcome".toUTF8 } })
    let .error (.read .conflictingTerminal) ← compare retained.reports 3
      | throw (IO.userError "conflicting successor seal confirmed a prefix")
    edit.set (fun _ page => page)
    require ((← successor.begin short replacementSource) == .created) "missing short successor begin"
    require ((← successor.append short 0 contents[0]!) == .appended) "missing short successor report"
    require ((← successor.seal short ⟨1, "early exit".toUTF8⟩) == .sealed) "missing short seal"
    let .error (.sealedBefore 3 1) ←
      Remote.RecoveryPrefix.compare id reader short replacementSource retained.reports 3
      | throw (IO.userError "premature seal confirmed a prefix")
    calls.set #[]
    let .error (.read .invalidLimit) ← compare retained.reports 0
      | throw (IO.userError "zero limit started a comparison")
    let .error .emptyPrefix ← compare #[] 3
      | throw (IO.userError "empty history gave successor evidence")
    require (← calls.get).isEmpty "invalid comparison contacted the successor"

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

-- A guarded record fallback can complete an earlier ordinary page.
-- Force both refusals at ordinal one, then use the actual SQLite slices.
private def checkRecordResume (sqlite : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let left := dir / "left.sqlite"
  let right := dir / "right.sqlite"
  let twin := dir / "twin.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite left
  let original := (← SQLiteJournal.openProtected sqlite left id).store
  let first := "first".toUTF8
  let next := "next".toUTF8
  let fork := "fork".toUTF8
  require ((← original.begin attempt source) == .created &&
    (← original.append attempt 0 first) == .appended) "missing common prefix"
  discard <| IO.Process.run {
    cmd := sqlite, cwd := some dir
    args := #["left.sqlite", "VACUUM INTO 'right.sqlite';"] }
  let copy := (← SQLiteJournal.openProtected sqlite right id).store
  discard <| IO.Process.run {
    cmd := sqlite, cwd := some dir
    args := #["right.sqlite", "VACUUM INTO 'twin.sqlite';"] }
  let sibling := (← SQLiteJournal.openProtected sqlite twin id).store
  require ((← original.append attempt 1 next) == .appended &&
    (← original.seal attempt marker) == .sealed &&
    (← copy.append attempt 1 fork) == .appended) "missing divergent suffix"
  -- Give the second copy exactly the same source and both reports.
  -- Only the outcome changes, without changing its length.
  let other := { marker with outcome := "rival! outcome".toUTF8 }
  require (marker.outcome.size == other.outcome.size &&
    (← sibling.append attempt 1 next) == .appended &&
    (← sibling.seal attempt other) == .sealed) "missing same-size rival outcome"
  let read := fun db => SQLiteJournal.recordChunks sqlite db (some id) attempt 1 .outcome 0
    Grpc.maxChunkBytes Grpc.maxReportBytes
  let .chunk x ← read left | throw (IO.userError "missing original outcome slice")
  let .chunk y ← read twin | throw (IO.userError "missing rival outcome slice")
  require (x.header.snapshot == y.header.snapshot && x.bytes == marker.outcome && y.bytes == other.outcome &&
    x.terminal.map (·.snapshot) != y.terminal.map (·.snapshot)) "record identity did not isolate the outcome"
  let fields ← IO.mkRef (#[] : Array Journal.RecordField)
  let server := fun db (outcomeDB : System.FilePath) =>
    let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun budget key n limit =>
      if n == 0 then SQLiteJournal.readBounded sqlite db (some id) budget key n limit else pure none) (some id)
    Grpc.registerBlobChunks pages
      { report? := some (fun _ _ _ _ _ => pure .tooLarge)
        record? := some fun key n field off limit budget => do
          require (key == attempt && n == 1 && off == 0) "record did not resume at ordinal one"
          fields.modify (·.push field)
          SQLiteJournal.recordChunks sqlite (if field == .outcome then outcomeDB else db) (some id)
            key n field off limit budget } (some id)
  withPeer (server left twin) fun mixed => do
    let .error (.invalidReply "record seal disappeared or changed") ←
        Grpc.readPageAtAuthority mixed id attempt 1 1
      | throw (IO.userError "accepted a rival outcome with the same record fingerprint")
    require ((← fields.get) == #[.source, .report, .outcome]) "missed the outcome boundary"
  fields.set #[]
  let trusted : Journal.Page ByteArray ByteArray ByteArray :=
    ⟨attempt, source, 1, #[⟨1, next⟩], some marker⟩
  withPeer (server left left) fun a => do
    let reader := (Grpc.readerAtAuthority a id).reader
    let .ok p ← Remote.poll reader (.initial attempt source) 1
      | throw (IO.userError "missing opening page")
    require (p.cursor.received == #[first] && p.cursor.terminal == some marker &&
      p.cursor.outcome.isNone && (← fields.get).isEmpty) "wrong opening observation"
    let checked := (Grpc.readerAtAuthority a id).verifyPage _root_.id trusted
    let .ok q ← Remote.poll checked.reader p.cursor 1 | throw (IO.userError "lost authentic record")
    require (q.cursor.received == #[first, next] && q.cursor.outcome == some marker.outcome &&
      (← fields.get) == #[.source, .report, .outcome]) "wrong authentic completion"
    withPeer (server right right) fun b => do
      let rival := (Grpc.readerAtAuthority b id).reader
      fields.set #[]
      let .ok crossed ← Remote.poll rival p.cursor 1 | throw (IO.userError "open copy rejected")
      require (crossed.cursor.received == #[first, fork] && crossed.cursor.outcome == some marker.outcome &&
        (← fields.get) == #[.source, .report]) "missing retained outcome on the open copy"
      -- The old marker in p.cursor must not mask the absence of a seal
      -- on the received page. Check both the seal and the report independently.
      let openFork : Journal.Page ByteArray ByteArray ByteArray :=
        ⟨attempt, source, 1, #[⟨1, fork⟩], none⟩
      for expected in [{ trusted with terminal := none }, { openFork with terminal := some marker }] do
        fields.set #[]
        let guarded := (Grpc.readerAtAuthority b id).verifyPage _root_.id expected
        let .error (.userError "journal page differs from independent evidence") ←
            (Remote.poll guarded.reader p.cursor 1).toBaseIO
          | throw (IO.userError "unverified report or missing seal advanced the resumed cursor")
        require ((← fields.get) == #[.source, .report]) "rejected poll repeated a read"
      let admitted := (Grpc.readerAtAuthority b id).verifyPage _root_.id openFork
      let .ok replay ← Remote.poll admitted.reader p.cursor 1
        | throw (IO.userError "matching open evidence failed")
      require (replay.cursor.outcome == some marker.outcome) "open evidence changed the earlier marker"
      let .ok retry ← Remote.poll checked.reader p.cursor 1
        | throw (IO.userError "verified retry failed at the original cursor")
      require (retry.cursor.received == #[first, next] && retry.cursor.outcome == some marker.outcome)
        "verification error leaked the rival report into a retry"
      for changed in [{ trusted with source := source.push 0 },
          { trusted with reports := #[⟨0, next⟩] },
          { trusted with terminal := some { marker with reportCount := 3 } }] do
        let guarded := (Grpc.readerAtAuthority a id).verifyPage _root_.id changed
        let .error (.userError "journal page differs from independent evidence") ←
            (Remote.poll guarded.reader p.cursor 1).toBaseIO
          | throw (IO.userError "wrong source, ordinal or seal count passed verification")
      require ((← copy.seal attempt other) == .sealed) "missing rival seal"
      fields.set #[]
      let .error .conflictingTerminal ← Remote.poll rival p.cursor 1
        | throw (IO.userError "accepted conflicting record seal")
      require ((← fields.get) == #[.source, .report, .outcome]) "missing rival outcome read"

private def largeReport : ByteArray := Id.run do
  let mut body := "{\"attrPath\":[\"fixture\",\"large\"],\"fatal\":false,\"error\":\"".toUTF8
  for letter in #[97, 98, 99, 100] do
    body := body ++ ByteArray.mk (Array.replicate Grpc.maxChunkBytes letter)
  return body ++ " final bytes\"}".toUTF8

-- The reader checks the authority echo even on fallback. It still relies on
-- that authority to serve immutable slices. Here both reports are valid JSON.
private def checkSplice (reader : Journal.Reader ByteArray ByteArray ByteArray) (interrupted : Bool) : IO Unit := do
  let id ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'a')))
  let a := largeReport
  let b := (a.set! 128 120).set! (Grpc.maxChunkBytes + 128) 121
  let hybrid := a.extract 0 Grpc.maxChunkBytes ++ b.extract Grpc.maxChunkBytes b.size
  require (a.size == b.size && hybrid != a && hybrid != b) "the splice did not distinguish both reports"
  let offsets ← IO.mkRef (#[] : Array Nat)
  let positions := if interrupted then #[0, 1, 1, 2, 3, 4] else #[0, 1, 2, 3, 4]
  let server := Grpc.register _root_.Grpc.Server.empty reader (some id)
  let chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun requested ordinal offset limit _ => do
    offsets.modify (·.push offset)
    if interrupted && (← offsets.get).size == 2 then
      throw (IO.userError "interrupted before switching histories")
    let body := if offset == 0 then a else b
    return .chunk ⟨requested, ordinal, offset, ⟨body.size, source⟩, some marker, body.extract offset (offset + limit)⟩
  withPeer (Grpc.registerBlobChunks server { report? := some chunks } (some id)) fun endpoint => do
    let .ok receipt ← Grpc.readPageAtAuthority endpoint id attempt 0 1
      | throw (IO.userError "metadata alone unexpectedly prevented the equal-size splice")
    let .page page := receipt.value | throw (IO.userError "splice did not return a page")
    let #[entry] := page.reports | throw (IO.userError "expected exactly one hybrid report")
    require (page.attempt == attempt && page.start == 0 && page.source == source && page.terminal == some marker &&
        entry.ordinal == 0 && entry.report == hybrid &&
        (← offsets.get) == positions.map (· * Grpc.maxChunkBytes))
      "qualified reconstruction did not expose the exact equal-metadata splice"
    let some line := String.fromUTF8? entry.report | throw (IO.userError "hybrid is not UTF-8")
    discard <| IO.ofExcept (Iets.parseLine line)

-- Two distinct authorized requests both reach the final byte. The reply
-- alone cannot identify which limit the registered callback received.
private def checkFinalByte : IO Unit := do
  let id ← JournalAuthority.fresh
  let seen ← IO.mkRef (#[] : Array Nat)
  let chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun key ordinal offset limit metadata => do
    require (key == attempt && ordinal == 1 && offset == 1 && metadata == Grpc.PageWire.maxMetadataBytes)
      "changed callback coordinates"
    seen.modify (·.push limit)
    return .chunk ⟨key, ordinal, offset, ⟨2, source⟩, some marker, "z".toUTF8⟩
  let server := Grpc.registerBlobChunks _root_.Grpc.Server.empty { report? := some chunks } (some id) 2
  let some ⟨_, _, .clientStream invoke⟩ := server.methods.back?
    | throw (IO.userError "missing qualified chunk method")
  let request := fun (limit : Nat) => hydra_evaluator_v1.AuthorityBlobChunkRequest.encode ⟨id.val,
    Grpc.PageWire.encodeBlobRequest attempt (.report 1) 1 limit⟩
  let (one, a) ← invoke #[request 1]
  let (full, b) ← invoke #[request Grpc.maxChunkBytes]
  require (request 1 != request Grpc.maxChunkBytes && a.code == .ok && b.code == .ok &&
    !one.isEmpty && one == full && (← seen.get) == #[1, Grpc.maxChunkBytes])
    "expected identical final bytes from two distinct chunk limits"

-- A qualified suffix can retry one unavailable read while its checked
-- prefix is still in the range session. A returned failure discards it.
private def checkRetry : IO Unit := do
  let id ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'c')))
  let m := Grpc.maxChunkBytes
  let bytes := ByteArray.mk (Array.replicate m 65) ++ "z".toUTF8
  let offsets ← IO.mkRef (#[] : Array Nat)
  let failures ← IO.mkRef (#[] : Array Nat)
  let cross ← IO.mkRef false
  let chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun key ordinal offset limit _ => do
    offsets.modify (·.push offset)
    if (← failures.get).contains (← offsets.get).size then throw (IO.userError "unavailable")
    let binding := if offset > 0 && (← cross.get) then "other".toUTF8 else source
    return .chunk ⟨key, ordinal, offset, ⟨bytes.size, binding⟩, some marker,
      bytes.extract offset (offset + limit)⟩
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun _ _ _ _ => pure none) (some id)
  withPeer (Grpc.registerBlobChunks pages { report? := some chunks } (some id)) fun endpoint => do
    let read := Grpc.readPageAtAuthority endpoint id attempt 1 1
    for (failAt, expected) in [(#[1], #[0]), (#[2, 3], #[0, m, m])] do
      offsets.set #[]
      failures.set failAt
      let .error (.status status) ← read | throw (IO.userError "expected unavailable range")
      require (status.code == .unavailable && (← offsets.get) == expected) "incorrect retry bound"
    -- A fresh call starts at zero. Its single interrupted suffix resumes at m.
    offsets.set #[]
    failures.set #[2]
    let .ok receipt ← read | throw (IO.userError "interrupted suffix was not recovered")
    let .page page := receipt.value | throw (IO.userError "missing recovered page")
    let #[row] := page.reports | throw (IO.userError "wrong recovered page width")
    require ((← offsets.get) == #[0, m, m] && page.source == source && page.terminal == some marker &&
      row.ordinal == 1 && row.report == bytes) "retry changed the prefix, position or seal"
    offsets.set #[]
    let .error (.status status) ← Grpc.readPage endpoint attempt 1 1
      | throw (IO.userError "legacy reader retried a suffix")
    require (status.code == .unavailable && (← offsets.get) == #[0, m]) "legacy reader changed offsets"
    cross.set true
    for failAt in [#[], #[2]] do
      offsets.set #[]
      failures.set failAt
      let .error (.invalidReply _) ← read | throw (IO.userError "accepted a changed binding")
      require ((← offsets.get) == (if failAt.isEmpty then #[0, m] else #[0, m, m]))
        "retried invalid data"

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

  -- Take two single-digit positions and only the first two longer positions.
  -- The byte budget can also stop the prefix exactly between 9 and 10.
  let next : Attempt := ⟨41, 9⟩
  require ((← journal.begin next binding) == .created) "could not create decimal boundary fixture"
  for i in [:13] do
    require ((← journal.append next i (toString i).toUTF8) == .appended) "could not append boundary row"
  let finalMarker : Journal.Terminal ByteArray := ⟨13, "t".toUTF8⟩
  require ((← journal.seal next finalMarker) == .sealed) "could not seal boundary fixture"
  for (start, budget, expected) in [(8, 4, #["8", "9"]), (8, 16, #["8", "9", "10", "11"]),
      (12, 16, #["12"])] do
    let some (.page page) ← SQLiteJournal.readBounded sqlite database none budget next start 4
      | throw (IO.userError "lost decimal boundary page")
    require (page.start == start && page.terminal == some finalMarker &&
      page.reports.map (·.report) == expected.map String.toUTF8) "changed decimal boundary prefix"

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
  let server := Grpc.registerBlobChunks pageOnly { report? := some fun requested ordinal offset limit metadataBytes => do
    require (requested == attempt && ordinal == 0 && limit == Grpc.maxChunkBytes)
      "chunk replay changed the original attempt or report ordinal"
    offsets.modify (·.push offset)
    SQLiteJournal.reportChunks sqlite database requested ordinal offset limit metadataBytes }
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
  checkSplice journal.reader false
  checkSplice journal.reader true

open ReportRanges in
private def checkProgress : IO Unit := do
  let r : Request := ⟨some "bound", attempt, 1, 2⟩
  let start := Session.start r
  let chunk : Journal.ReportChunk ByteArray ByteArray := ⟨attempt, 1, 0, ⟨3, source⟩, some marker, "ab".toUTF8⟩
  let empty := { chunk with header := { chunk.header with size := 0 }, bytes := .empty }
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
  let chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun requested ordinal offset limit _ => do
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
    return .chunk ⟨requested, ordinal, offset, ⟨size, binding⟩, terminal,
      ByteArray.mk (Array.replicate (min limit (size - offset)) byte)⟩
  withPeer (Grpc.registerBlobChunks _root_.Grpc.Server.empty { report? := some chunks }) fun endpoint => do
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
  -- An interrupted report cannot turn into an end page, even if a new
  -- responder would supply one at the same position.
  mode.set .missing
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty fun _ _ _ _ => pure none
  let finish : BlobChunks Journal.TerminalHeader Empty := fun key count off _ _ =>
    pure (.chunk ⟨key, count, off, ⟨0, 0, source⟩, none, ByteArray.empty⟩)
  withPeer (Grpc.registerBlobChunks pages { report? := some chunks, terminal? := some finish }) fun ep => do
    let .error (.status rpc) ← Grpc.readPage ep attempt 1 1 | throw (IO.userError "lost report became a seal")
    require (rpc.code == .notFound) "missing suffix lost its original status"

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
    let shard : Shard geometry CallError := ⟨chunk, attempt, "journal", "store", profile.key, calls⟩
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

-- A legacy Start can carry just a profile key. A padded descriptor adds
-- binding bytes without changing the producer's command line.
private def checkBinding (sqlite : String) (db : System.FilePath) (exe : String) : IO Unit := do
  let profile := fun n =>
    let pad := String.fromUTF8! (ByteArray.mk (Array.replicate n 120))
    ({ key := "probe", source := "empty.nix",
       bindingDescriptor := some (Lean.Json.mkObj [("pad", .str pad)]) } : Profiles.Profile)
  let size := fun b => (Grpc.PageWire.encodeReply attempt 0 (.page ⟨attempt, b, 0, #[], none⟩)).size
  let overhead := size (ByteArray.mk (Array.replicate Grpc.maxPageBytes 120)) - Grpc.maxPageBytes
  let room := Grpc.maxPageBytes - overhead - ((profile 0).binding exe).size
  let store ← SQLiteJournal.openJournal sqlite db
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (SQLiteJournal.readBounded sqlite db none)
  let server := Grpc.registerBlobChunks pages { report? := some (SQLiteJournal.reportChunks sqlite db) }
  let req : Profiles.Request := ⟨attempt, "probe"⟩
  let big := profile (room + 1)
  require (size (big.binding exe) == Grpc.maxPageBytes + 1) "expected a one-byte overflow"
  let worker ← Profiles.openService store exe #[big]
  withPeer (Grpc.Start.register server worker) fun ep => do
    let .error (.status rpc) ← Grpc.Start.startOn { ep with timeoutMs := 120000 } req
      | throw (IO.userError "accepted an unreadable binding")
    require (rpc.code == .resourceExhausted) "wrong Start refusal"
    let .unknown ← store.reader.readPage attempt 0 1 | throw (IO.userError "Start already claimed the attempt")
  -- Retry the same request with a smaller configured binding. The empty
  -- producer supplies a readable terminal without needing a real evaluator.
  let terminal : Journal.Terminal ByteArray := ⟨0, IetsJournal.encodeTerminal .completed⟩
  let sealedSize := fun b =>
    (Grpc.PageWire.encodeReply attempt 0 (.page ⟨attempt, b, 0, #[], some terminal⟩)).size
  let small := profile (room - (sealedSize ByteArray.empty - size ByteArray.empty))
  let expected := small.binding exe
  require (sealedSize expected == Grpc.maxPageBytes) "expected an exact-fit terminal page"
  let done ← IO.Promise.new (α := Unit)
  let worker ← Profiles.openService store exe #[small] (observeCapture := fun _ _ => done.resolve ())
  withPeer (Grpc.Start.register server worker) fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let .ok .admitted ← Grpc.Start.startOn ep req | throw (IO.userError "failed to reuse the attempt")
    discard (IO.wait done.result?)
    let .ok (.page page) ← Grpc.readPage ep attempt 0 1 | throw (IO.userError "missing terminal page")
    require (page.attempt == attempt && page.source == expected && page.reports.isEmpty &&
      page.terminal == some terminal) "lost binding or terminal"
  -- The largest empty open page still supports observation and begin replay.
  let edge := profile room
  let binding := edge.binding exe
  let other : Attempt := ⟨42, 8⟩
  require (size binding == Grpc.maxPageBytes) "expected an exact-fit page"
  require ((← store.begin other binding) == .created) "could not seed the exact-fit page"
  let worker ← Profiles.openService store exe #[edge]
  withPeer (Grpc.Start.register server worker) fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let .ok .existing ← Grpc.Start.startOn ep { req with attempt := other }
      | throw (IO.userError "rejected a readable binding")
    let .ok (.page page) ← Grpc.readPage ep other 0 1 | throw (IO.userError "missing exact-fit page")
    require (page.attempt == other && page.source == binding && page.reports.isEmpty &&
      page.terminal.isNone) "wrong exact-fit reply"

  -- Sealing increases the encoded size without changing the source. A peer
  -- with report ranges alone cannot supply this zero-row terminal.
  require (sealedSize binding > Grpc.maxPageBytes) "seal did not cross the frame boundary"
  require ((← store.seal other terminal) == .sealed) "could not seal exact-fit page"
  withPeer server fun ep => do
    let .error (.status rpc) ← Grpc.readPage { ep with timeoutMs := 120000 } other 0 1
      | throw (IO.userError "old responder supplied an oversized page")
    require (rpc.code == .notFound) "old responder lost the original range refusal"
  withPeer (Grpc.registerBlobChunks server
      { report? := some (SQLiteJournal.reportChunks sqlite db)
        terminal? := some (SQLiteJournal.terminalChunks sqlite db none) }) fun ep => do
    let .ok (.page page) ← Grpc.readPage { ep with timeoutMs := 120000 } other 0 1
      | throw (IO.userError "could not read the oversized seal")
    require (page.attempt == other && page.start == 0 && page.source == binding &&
      page.reports.isEmpty && page.terminal == some terminal) "wrong reconstructed seal"

private inductive TerminalCall where
  | page (limit : Nat) (overflow : Bool)
  | report (offset : Nat) (absent : Bool)
  | terminal (offset : Nat)
  deriving BEq

/-- The consumer has already read one report. Recover only the terminal
at the exact next ordinal, under the existing protected reader policy. -/
private def checkTerminal (sqlite : String) (db : System.FilePath) : IO Unit := do
  let id ← JournalAuthority.SQLite.provision sqlite db
  let handle ← SQLiteJournal.openProtected sqlite db id
  -- Equal lengths or equal concatenated bytes alone do not pin both values.
  let token := fun (name src out : String) => do
    let path := db.withExtension name
    let store ← SQLiteJournal.openJournal sqlite path
    require ((← store.begin attempt src.toUTF8) == .created) "missing token begin"
    require ((← store.seal attempt ⟨0, out.toUTF8⟩) == .sealed) "missing token seal"
    let .chunk c ← SQLiteJournal.terminalChunks sqlite path none attempt 0 0 1 4
      | throw (IO.userError "missing snapshot identity")
    return c.header.snapshot
  let original ← token "original" "ab" "cd"
  require ((← token "source" "ax" "cd") != original && (← token "outcome" "ab" "cx") != original &&
    (← token "boundary" "a" "bcd") != original) "snapshot did not distinguish source and outcome"
  let bytes := ByteArray.mk (Array.replicate Grpc.maxPageBytes 255)
  let binding := Profiles.journalBinding source (some (ByteArray.mk (Array.replicate 32 7)))
  let budget := bytes.size + binding.size
  let marker : Journal.Terminal ByteArray := ⟨1, bytes⟩
  require ((← handle.store.begin attempt binding) == .created) "missing protected begin"
  require ((← handle.store.append attempt 0 source) == .appended) "missing protected append"
  let path ← IO.mkRef (#[] : Array (Attempt × Nat × TerminalCall))
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun bound key start limit => do
    let result ← SQLiteJournal.readBounded sqlite db (some id) bound key start limit
    path.modify (·.push (key, start, .page limit result.isNone))
    return result) (some id)
  let reportFn : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun key ordinal offset limit metadata => do
    let result ← handle.reportChunks key ordinal offset limit metadata
    path.modify (·.push (key, ordinal, .report offset (result matches .absent)))
    return result
  let ranges := SQLiteJournal.terminalChunks sqlite db (some id)
  let offsets ← IO.mkRef (#[] : Array Nat)
  let termFn : BlobChunks Journal.TerminalHeader Empty := fun key count offset limit bound => do
    path.modify (·.push (key, count, .terminal offset))
    offsets.modify (·.push offset)
    ranges key count offset limit bound
  let baseHandlers : Grpc.BlobHandlers := { report? := some reportFn, terminal? := some termFn }
  let current := Grpc.registerBlobChunks pages baseHandlers (some id) budget
  withPeer current fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let route := Hydra.Controller.RemoteEvaluationWork.Protected.grpc id 0 ep budget
    let .page openPage ← route.reader.reader.readPage attempt 0 1
      | throw (IO.userError "missing protected open page")
    require (openPage.reports.map (·.report) == #[source] && openPage.terminal.isNone) "wrong prefix"
    require ((← handle.store.seal attempt marker) == .sealed) "missing protected seal"
    let .error (.status refusal) ← Grpc.readPageAtAuthority ep id attempt 0 1 budget
      | throw (IO.userError "skipped unread report")
    require (refusal.code == .resourceExhausted && (← offsets.get).isEmpty) "unexpected end probe"
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 1 1 (budget - 1)
      | throw (IO.userError "ignored client budget")
    require ((← offsets.get) == #[0]) "continued after learning the terminal size"
    path.set #[]
    let .page p ← route.reader.reader.readPage attempt 1 5 | throw (IO.userError "missing terminal page")
    require (p.attempt == attempt && p.start == 1 && p.source == binding &&
      p.reports.isEmpty && p.terminal == some marker) "changed protected seal"
    let expected : Array TerminalCall :=
      #[.page 5 true, .page 2 true, .page 1 true, .report 0 true] ++
      (List.range 5).toArray.map (fun i => .terminal (i * Grpc.maxChunkBytes))
    require ((← path.get) == expected.map (attempt, 1, ·)) "wrong route to the retained terminal"
  withPeer (Grpc.registerBlobChunks pages { baseHandlers with terminal? := some ranges } (some id) (budget - 1)) fun ep => do
    let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt 1 1 budget
      | throw (IO.userError "ignored server budget")
    require (rpc.code == .resourceExhausted) "wrong terminal budget refusal"
  -- A changed snapshot, a missing suffix and a failed reader all stop
  -- after one accepted slice. Matching NOT_FOUND by itself could hide a
  -- second refusal from the open-source method.
  for expected in [none, some _root_.Grpc.StatusCode.notFound, some .unavailable] do
    offsets.set #[]
    let opened ← IO.mkRef false
    let changed : BlobChunks Journal.TerminalHeader Empty := fun key count offset limit bound => do
      offsets.modify (·.push offset)
      let result ← ranges key count offset limit bound
      if offset == 0 then return result
      match expected with
      | some .notFound => return .absent
      | some _ => throw (IO.userError "interrupted terminal suffix")
      | none =>
        let .chunk c := result | return result
        return .chunk { c with header := { c.header with snapshot := "other snapshot".toUTF8 } }
    let monitored := Grpc.registerBlobChunks pages
      { baseHandlers with
        terminal? := some changed
        openSource? := some fun _ _ _ _ _ => do opened.set true; return .absent } (some id)
    withPeer monitored fun ep => do
      let ep := { ep with timeoutMs := 120000 }
      match ← Grpc.readPageAtAuthority ep id attempt 1 1 with
      | .error (.status rpc) =>
        require (expected == some rpc.code) "wrong terminal suffix refusal"
        if rpc.code == .notFound then
          require ((← offsets.get) == #[0, Grpc.maxChunkBytes]) "wrong typed interruption offsets"
          offsets.set #[]
          let reader := Grpc.readerAtAuthority ep id
          let .error (.userError message) ← (reader.reader.readPage attempt 1 5).toBaseIO
            | throw (IO.userError "missing suffix did not fail the public reader")
          require (message == (CallError.status rpc).message) "lost terminal suffix error"
      | .error (.invalidReply _) => require expected.isNone "wrong snapshot refusal"
      | _ => throw (IO.userError "accepted missing or mismatched terminal suffix")
    require ((← offsets.get) == #[0, Grpc.maxChunkBytes] && !(← opened.get))
      "a terminal suffix failure changed the route or continued the read"

  -- Hold the SQLite token and total fixed. A changed split is observable,
  -- while a provider that substitutes the final byte can retain both headers.
  for moveSplit in [true, false] do
    offsets.set #[]
    let opened ← IO.mkRef false
    let changed : BlobChunks Journal.TerminalHeader Empty := fun key count offset limit bound => do
      offsets.modify (·.push offset)
      let result ← ranges key count offset limit bound
      let .chunk c := result | return result
      if moveSplit then
        if offset == 0 then return result
        return .chunk { c with header := { c.header with sourceSize := c.header.sourceSize + 1, outcomeSize := c.header.outcomeSize - 1 } }
      if offset + c.bytes.size != budget then return result
      return .chunk { c with bytes := c.bytes.set! (c.bytes.size - 1) 0 }
    let monitored := Grpc.registerBlobChunks pages
      { baseHandlers with
        terminal? := some changed
        openSource? := some fun _ _ _ _ _ => do opened.set true; return .absent } (some id) budget
    withPeer monitored fun ep => do
      let reply ← Grpc.readPageAtAuthority { ep with timeoutMs := 120000 } id attempt 1 1 budget
      if moveSplit then
        let .error (.invalidReply "terminal split changed") := reply
          | throw (IO.userError "missed changed split under an unchanged terminal token")
        require ((← offsets.get) == #[0, Grpc.maxChunkBytes]) "continued after a changed split"
      else
        let .ok receipt := reply | throw (IO.userError "expected the unchanged token to pass")
        let .page p := receipt.value | throw (IO.userError "missing altered terminal page")
        let altered := bytes.set! (bytes.size - 1) 0
        require (p.attempt == attempt && p.start == 1 && p.source == binding && p.reports.isEmpty &&
          p.terminal == some ⟨1, altered⟩ && p.terminal != some marker) "wrong altered terminal"
        require ((← offsets.get) == (List.range 5).toArray.map (· * Grpc.maxChunkBytes))
          "skipped a terminal range"
        -- Compare the assembled bytes with an independent expectation at
        -- the original cursor, leaving the provider's token uninterpreted.
        let cursor : Remote.Cursor ByteArray ByteArray ByteArray := .initial attempt binding
        let .ok prior := cursor.acceptPage ⟨attempt, binding, 0, #[⟨0, source⟩], none⟩ 1
          | throw (IO.userError "invalid terminal prefix")
        let trusted : Journal.Page ByteArray ByteArray ByteArray := ⟨attempt, binding, 1, #[], some marker⟩
        offsets.set #[]
        let verified := (Grpc.readerAtAuthority { ep with timeoutMs := 120000 } id budget).verifyPage
          _root_.id trusted
        let .error (.userError "journal page differs from independent evidence") ←
            (Remote.poll verified.reader prior.cursor 1).toBaseIO
          | throw (IO.userError "same-label substituted suffix advanced the cursor")
        require ((← offsets.get) == (List.range 5).toArray.map (· * Grpc.maxChunkBytes))
          "verified terminal read missed or retried a range"
    require (!(← opened.get)) "switched from a terminal suffix to an open page"

  -- The protected reader can also restart from ordinal zero after sealing.
  -- Stop midway through the oversized outcome before retrying the same read.
  let read := SQLiteJournal.recordChunks sqlite db (some id)
  let interrupted ← IO.mkRef false
  let seen ← IO.mkRef (#[] : Array (Journal.RecordField × Nat))
  let records := Grpc.registerBlobChunks pages { baseHandlers with
    record? := some fun key n field off limit bound => do
      seen.modify (·.push (field, off))
      if field == .outcome && off > 0 && !(← interrupted.get) then
        interrupted.set true
        throw (IO.userError "interrupted outcome")
      read key n field off limit bound } (some id) budget
  withPeer records fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 0 1 (budget - 1)
      | throw (IO.userError "reader accepted excessive metadata")
    require ((← seen.get) == #[(.source, 0)]) "reader continued beyond record budget"
    seen.set #[]
    let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt 0 1 budget
      | throw (IO.userError "returned a partial record")
    require (rpc.code == .unavailable && (← seen.get) ==
      #[(.source, 0), (.report, 0), (.outcome, 0), (.outcome, Grpc.maxChunkBytes)]) "wrong interruption"
    seen.set #[]
    let route := Hydra.Controller.RemoteEvaluationWork.Protected.grpc id 0 ep budget
    let .page p ← route.reader.reader.readPage attempt 0 1 | throw (IO.userError "missing retained row")
    let #[row] := p.reports | throw (IO.userError "expected one retained row")
    require (p.attempt == attempt && p.start == 0 && p.source == binding &&
      row.ordinal == 0 && row.report == source && p.terminal == some marker) "record changed on retry"
    require ((← seen.get) == #[(.source, 0), (.report, 0)] ++
      (List.range 4).toArray.map (fun i => (.outcome, i * Grpc.maxChunkBytes))) "wrong recovery cursor"
  -- Seal after the first source range. This read still returns an open page.
  let other : Attempt := ⟨attempt.invocation, attempt.number + 1⟩
  let late : Journal.Terminal ByteArray := ⟨1, binding⟩
  require ((← handle.store.begin other bytes) == .created) "missing large binding"
  require ((← handle.store.append other 0 source) == .appended) "missing open report"
  let moved := Grpc.registerBlobChunks pages { baseHandlers with
    record? := some fun key n field off limit bound => do
      let result ← read key n field off limit bound
      if field == .source && off == 0 then
        require ((← handle.store.seal key late) == .sealed) "missing late seal"
      return result } (some id) budget
  withPeer moved fun ep => do
    let route := Hydra.Controller.RemoteEvaluationWork.Protected.grpc id 0 { ep with timeoutMs := 120000 } budget
    let .page p ← route.reader.reader.readPage other 0 1 | throw (IO.userError "missing open record")
    let #[row] := p.reports | throw (IO.userError "missing report behind large binding")
    require (p.attempt == other && p.start == 0 && p.source == bytes && row.ordinal == 0 &&
      row.report == source && p.terminal.isNone) "promoted a later seal"

-- The same row fits a unary page until sealing forces component ranges.
-- A writable copy with the same authority changes only the last report byte.
private def checkRecordBudget (sqlite : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let left := dir / "left.sqlite"
  let right := dir / "right.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite left
  let journal ← SQLiteJournal.openProtected sqlite left id
  let outcome := ByteArray.mk (Array.replicate Grpc.PageWire.maxMetadataBytes 255)
  let marker : Journal.Terminal ByteArray := ⟨1, outcome⟩
  let metadata := source.size + outcome.size
  let report := ByteArray.mk (Array.replicate (metadata + 1) 65)
  let changed := report.set! metadata 66
  let m := Grpc.maxChunkBytes
  require (2 * m < report.size && report.extract 0 (2 * m) == changed.extract 0 (2 * m) &&
    report != changed) "expected a difference only after two full slices"
  require ((← journal.store.begin attempt source) == .created) "missing original begin"
  discard <| IO.Process.run {
    cmd := sqlite, cwd := some dir,
    args := #["left.sqlite", "VACUUM INTO 'right.sqlite';"] }
  let fork ← SQLiteJournal.openProtected sqlite right id
  require ((← journal.store.append attempt 0 report) == .appended &&
    (← fork.store.append attempt 0 changed) == .appended) "missing fork reports"
  let chunks ← IO.mkRef (#[] : Array Nat)
  let seen ← IO.mkRef (#[] : Array (Journal.RecordField × Nat))
  let switch ← IO.mkRef false
  let interrupt ← IO.mkRef true
  let changeSeal ← IO.mkRef true
  let server := fun budget =>
    let pages := Grpc.registerBounded _root_.Grpc.Server.empty
      (SQLiteJournal.readBounded sqlite left (some id)) (some id)
    Grpc.registerBlobChunks pages
      { report? := some fun key n off limit bound => do
          chunks.modify (·.push off)
          journal.reportChunks key n off limit bound
        record? := some fun key n field off limit bound => do
          require (key == attempt && n == 0 && limit == m && bound == budget) "wrong record request"
          seen.modify (·.push (field, off))
          let db := if (← switch.get) && field == .report && off > 0 then right else left
          let result ← SQLiteJournal.recordChunks sqlite db (some id) key n field off limit bound
          if field == .outcome && off == m then
            if ← interrupt.get then throw (IO.userError "interrupted outcome read")
            if ← changeSeal.get then
              let .chunk c := result | throw (IO.userError "missing outcome suffix")
              let some stamp := c.terminal | throw (IO.userError "missing outcome stamp")
              let changed := stamp.snapshot.set! 0 (stamp.snapshot[0]! ^^^ 1)
              return .chunk { c with terminal := some { stamp with snapshot := changed } }
          return result } (some id) budget
  withPeer (server metadata) fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let .ok receipt ← Grpc.readPageAtAuthority ep id attempt 0 1 metadata
      | throw (IO.userError "ordinary page inherited the smaller range budget")
    let .page page := receipt.value | throw (IO.userError "missing open page")
    require (page.reports.map (·.report) == #[report] && page.terminal.isNone &&
      (← chunks.get).isEmpty && (← seen.get).isEmpty) "unexpected open range read"
    for store in [journal.store, fork.store] do
      require ((← store.seal attempt marker) == .sealed) "missing fork seal"
    let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt 0 1 report.size
      | throw (IO.userError "server accepted a report one byte over budget")
    require (rpc.code == .resourceExhausted && (← chunks.get) == #[0] &&
      (← seen.get) == #[(.source, 0)]) "wrong server refusal"
  withPeer (server report.size) fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    seen.set #[]
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 0 1 metadata
      | throw (IO.userError "reader accepted a report one byte over budget")
    require ((← seen.get) == #[(.source, 0)]) "reader continued after learning the report size"
    seen.set #[]
    switch.set true
    let .error (.invalidReply "record identity changed") ← Grpc.readPageAtAuthority ep id attempt 0 1 report.size
      | throw (IO.userError "accepted a changed report fingerprint")
    require ((← seen.get) == #[(.source, 0), (.report, 0), (.report, m)])
      "reader reached the differing tail before detecting the switch"
    seen.set #[]
    switch.set false
    let reader := (Grpc.readerAtAuthority ep id (report.size + 1)).reader
    let cursor := Remote.Cursor.initial attempt source
    let expected : Array (Journal.RecordField × Nat) :=
      #[(.source, 0), (.report, 0), (.report, m), (.report, 2 * m), (.outcome, 0), (.outcome, m)]
    let .error failure ← (Remote.poll reader cursor 1).toBaseIO
      | throw (IO.userError "interrupted outcome produced a poll result")
    require (failure.toString.contains s!"gRPC status {_root_.Grpc.StatusCode.unavailable.toUInt32}:" &&
      (← seen.get) == expected) "missing interruption at outcome suffix"
    interrupt.set false
    seen.set #[]
    let .error conflict ← (Remote.poll reader cursor 1).toBaseIO
      | throw (IO.userError "accepted a changed outcome identity")
    require (conflict.toString.contains "record seal disappeared or changed" &&
      (← seen.get) == expected) "missed changed outcome identity after fresh poll"
    changeSeal.set false
    seen.set #[]
    let .ok done ← Remote.poll reader cursor 1 | throw (IO.userError "failed to restart the same poll")
    let #[row] := done.reports | throw (IO.userError "expected one retained row")
    require (done.cursor.attempt == attempt && done.cursor.source == source && row.ordinal == 0 &&
      row.report == report && done.cursor.received == #[report] && done.cursor.terminal == some marker &&
      done.cursor.outcome == some outcome && (← chunks.get) == #[0, 0, 0, 0, 0, 0] &&
      (← seen.get) == expected) "wrong record or component order after restart"
    IO.println "Recovered one retained report after interrupted and mismatched outcome suffixes"

/-- Crossing component boundaries must retain the original record. -/
private def checkRecordIdentity : IO Unit := do
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty fun _ _ _ _ => pure none
  let expected : Journal.RecordSeal := ⟨1, 0, "outcome".toUTF8⟩
  for change in ["stable", "report", "outcome", "count", "lost"] do
    let read : Attempt → Nat → Journal.RecordField → Nat → Nat → Nat →
        IO (Journal.BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal) := fun key n field off _ _ => do
      let later := field != .source
      let token := if later && change == "report" then "other".toUTF8 else source
      let terminal := if later then match change with
        | "outcome" => some { expected with snapshot := "changed".toUTF8 }
        | "count" => some { expected with reportCount := 2 }
        | "lost" => none
        | _ => some expected
      else some expected
      return .chunk ⟨key, n, off, ⟨field, 0, 0, token⟩, terminal, ByteArray.empty⟩
    withPeer (Grpc.registerBlobChunks pages
        { report? := some (fun _ _ _ _ _ => pure .tooLarge), record? := some read }) fun ep => do
      match ← Grpc.readPage ep attempt 0 1 with
      | .ok (.page p) =>
        require (change == "stable" && p.source.isEmpty && p.reports.size == 1 &&
          p.terminal == some ⟨1, ByteArray.empty⟩) "changed record accepted"
      | .error (.invalidReply _) => require (change != "stable") "rejected empty record"
      | _ => throw (IO.userError "wrong record result")

-- A late seal binds the final report byte, even though it cannot
-- contribute a terminal to the page that started open.
private def checkLateRecordSeal (id : JournalAuthority.Id) : IO Unit := do
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun _ _ _ _ => pure none) (some id)
  let marker : Journal.RecordSeal := ⟨1, 0, "original".toUTF8⟩
  let report := ByteArray.mk (Array.replicate (Grpc.maxChunkBytes + 1) 65)
  for finalMarker in [some marker, some { marker with outcomeSize := 1 },
      some { marker with snapshot := "other".toUTF8 }, some { marker with reportCount := 2 }, none] do
    let read : Attempt → Nat → Journal.RecordField → Nat → Nat → Nat →
        IO (Journal.BlobChunkResult Journal.RecordBlobHeader Journal.RecordSeal) := fun key n field off limit _ => do
      let bytes := if field == .source then source else report
      let terminal := if field == .source then none else if off == 0 then some marker else finalMarker
      return .chunk ⟨key, n, off, ⟨field, source.size, report.size, source⟩, terminal,
        bytes.extract off (off + limit)⟩
    withPeer (Grpc.registerBlobChunks pages
        { report? := some (fun _ _ _ _ _ => pure .tooLarge), record? := some read } (some id)) fun ep => do
      let legacy ← Grpc.readPage ep attempt 0 1
      let guarded ← Grpc.readPageAtAuthority ep id attempt 0 1
      for reply in [legacy, guarded.map (·.value)] do
        match reply with
        | .ok (.page p) =>
          let #[row] := p.reports | throw (IO.userError "missing ranged report")
          require (finalMarker == some marker && p.terminal.isNone && row.report == report)
            "promoted or changed a late seal"
        | .error (.invalidReply "record seal disappeared or changed") =>
          require (finalMarker != some marker) "rejected stable late seal"
        | _ => throw (IO.userError "unexpected late seal response")

/-- A configured profile can seal a diagnostic larger than the default range
budget. Recover the same retained row without a new Start or a new binding. -/
private def checkLargeDiagnostic (sqlite : String) (db : System.FilePath) (exe : String) : IO Unit := do
  let id ← JournalAuthority.SQLite.provision sqlite db
  let handle ← SQLiteJournal.openProtected sqlite db id
  let profile : Profiles.Profile := { key := "probe", source := "/input.nix" }
  let done ← IO.Promise.new (α := Option Profiles.CaptureResult)
  SQLiteJournal.checkAdmission sqlite db (some id) 16777267 16777267
  let store := SQLiteJournal.withAdmission sqlite db (some id) (some 16777267) handle.store
  let svc ← Profiles.openService store exe #[profile]
    (observeCapture := fun _ result => done.resolve (some result))
  let token := ByteArray.mk (Array.replicate 32 77)
  let .ok .admitted ← svc.start ⟨attempt, profile.key⟩ (some (profile.binding exe)) (some token)
    | throw (IO.userError "diagnostic profile was refused")
  let some (some (.ok (.sealed 1 (.ok ())))) ← IO.wait done.result?
    | throw (IO.userError "diagnostic profile did not seal exactly one report")
  let .chunk chunk ← handle.reportChunks attempt 0 0 1 Grpc.PageWire.maxMetadataBytes
    | throw (IO.userError "missing diagnostic range")
  require (chunk.header.source == Profiles.journalBinding (profile.binding exe) (some token) &&
    chunk.header.size == 16777267) "unexpected diagnostic binding or size"
  let ordinary := Grpc.registerBounded _root_.Grpc.Server.empty
    (SQLiteJournal.readBounded sqlite db (some id)) (some id)
  -- Raising only the reader budget cannot override the server policy.
  withPeer (Grpc.registerBlobChunks ordinary { report? := some handle.reportChunks } (some id)) fun ep => do
    let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt 0 2 chunk.header.size
      | throw (IO.userError "default server budget was bypassed")
    require (rpc.code == .resourceExhausted) "expected a range refusal"
  let omitMiddle ← IO.mkRef true
  let offsets ← IO.mkRef (#[] : Array Nat)
  let server := Grpc.registerBlobChunks ordinary { report? := some fun a n off limit m => do
    require (a == attempt && n == 0 && limit == Grpc.maxChunkBytes && m == Grpc.PageWire.maxMetadataBytes) "wrong key"
    offsets.modify (·.push off)
    if off == 8 * Grpc.maxChunkBytes && (← omitMiddle.get) then return .absent
    handle.reportChunks a n off limit m } (some id) chunk.header.size
  withPeer server fun ep => do
    let ep := { ep with timeoutMs := 120000 }
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 0 2
      | throw (IO.userError "default reader budget was bypassed")
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 0 2 (chunk.header.size - 1)
      | throw (IO.userError "one byte beyond the selected reader budget was accepted")
    require ((← offsets.get) == #[0, 0]) "reader continued after learning the retained size"
    offsets.set #[]
    let route := Hydra.Controller.RemoteEvaluationWork.Protected.grpc id 0 ep chunk.header.size
    let .error failure ← (route.reader.reader.readPage attempt 0 2).toBaseIO
      | throw (IO.userError "missing middle range produced a page")
    require (failure.toString.contains s!"gRPC status {_root_.Grpc.StatusCode.notFound.toUInt32}:" &&
      (← offsets.get) == (List.range 9).toArray.map (· * Grpc.maxChunkBytes))
      "reader did not stop at the missing ninth range"
    omitMiddle.set false
    offsets.set #[]
    let .page p ← route.reader.reader.readPage attempt 0 2
      | throw (IO.userError "failed to reassemble the report at the exact budget")
    let #[row] := p.reports | throw (IO.userError "wrong number of reports")
    let expected := "{\"attrPath\":[\"x\"],\"fatal\":false,\"error\":\"fixture\"}".toUTF8 ++
      ByteArray.mk (Array.replicate 16777216 32) ++ "\n".toUTF8
    require (p.attempt == attempt && p.start == 0 && p.source == chunk.header.source && p.terminal == chunk.terminal &&
      p.terminal.map (·.reportCount) == some 1 && row.ordinal == 0 && row.report == expected) "wrong bytes, seal or key"
    require ((← offsets.get) == (List.range 17).toArray.map (· * Grpc.maxChunkBytes)) "wrong offsets"
    IO.println s!"Recovered a {row.report.size}-byte diagnostic over 17 authorized ranges"

-- Force a range read even for this short report. Only the gateway's runtime
-- budget changes across the two observations of one registered attempt.
open Hydra.Web.Jobsets Lean in
private def checkGatewayBudget : IO Unit := do
  let id ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'd')))
  let profile : Profiles.Profile := { key := "budget", source := "/input.nix" }
  let producer : ProducerBinding := {
    profile := profile.key, journalSource := profile.binding "/iets"
    operation := some ⟨Array.replicate 32 11⟩ }
  let job : Jobset := ⟨"p", "j", true, profile.source, #[], #[⟨["job"], "out"⟩]⟩
  let registry : Hydra.Controller.JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
    lookup := fun _ _ => pure none
    ensure := fun _ _ submission binding => pure (.accepted ⟨submission, binding, attempt⟩)
    latest := fun _ => pure none
    inventory := fun _ => pure #[] }
  let durable ← openDurable #[job] registry (fun _ => pure producer)
  let .accepted run false ← durable.register ("p", "j") "read" false
    | throw (IO.userError "expected one retained gateway attempt")
  let row := r#"{"attrPath":["job"],"drvPath":"job.drv","outputs":{"out":null}}"#.toUTF8
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (fun _ _ _ _ => pure none) (some id)
  let reads ← IO.mkRef 0
  let server := Grpc.registerBlobChunks pages { report? := some fun key ordinal offset _ _ => do
    require (key == attempt && ordinal == 0 && offset == 0) "gateway changed the retained report position"
    reads.modify (· + 1)
    return .chunk ⟨key, ordinal, offset, ⟨row.size, producer.reportSource⟩,
      some ⟨1, IetsJournal.encodeTerminal .completed⟩, row⟩ } (some id)
  withPeer server fun endpoint => do
    let settings := Json.mkObj [
      ("registry", Json.mkObj [("backend", toJson "sqlite"), ("database", toJson "/unused")]),
      ("retainedEvaluators", Json.arr #[Json.mkObj [("authority", toJson id.val),
        ("host", toJson endpoint.host), ("port", toJson endpoint.port.toNat)]])]
    let defaultConfig : RemoteConfig ← IO.ofExcept (fromJson? settings)
    require (defaultConfig.reconstructionBytes == Grpc.maxReportBytes) "changed the default gateway budget"
    let observe := fun (budget : Nat) => do
      let updated := settings.setObjVal! "reportReconstructionBytes" (toJson budget)
      let config : RemoteConfig ← IO.ofExcept (fromJson? updated)
      let grant : NamedQueue.EvaluationGrant := ⟨id.val, 3, 0⟩
      let some (_, _, result) ← RemoteEvaluator.inspect config.retainedEvaluators
          (fun _ => pure (some (grant, #[]))) run config.reconstructionBytes
        | throw (IO.userError "missing scheduled gateway grant")
      return result
    let .error _ ← observe (row.size - 1) | throw (IO.userError "gateway ignored the reconstruction budget")
    let .ok (session, .ok (.sealed ⟨1, .succeeded⟩)) ← observe row.size
      | throw (IO.userError "gateway could not recover the retained seal at the exact budget")
    require (session.receipt == run && session.source == producer.reportSource && (← reads.get) == 2)
      "gateway changed the registered attempt or skipped a report read"

private def checkMalformedRefusal : IO Unit := do
  let id ← JournalAuthority.fresh
  let chunks : BlobChunks (ReportHeader ByteArray) (Terminal ByteArray) := fun a n off _ _ =>
    pure (.chunk ⟨a, n, off, ⟨1, source⟩, none, "x".toUTF8⟩)
  let server := Grpc.registerBlobChunks _root_.Grpc.Server.empty { report? := some chunks } (some id)
  let calls ← IO.mkRef 0
  let responder : H2.StreamHandler := fun stream headers data ended sent => do
    if ended then calls.modify (· + 1)
    if (← calls.get) == 1 then
      return { headers := _root_.Grpc.Metadata.http200, body := ByteArray.mk #[0, 0, 0, 0, 1, 90]
               trailers := _root_.Grpc.Metadata.statusHeaders (.resourceExhausted "invalid refusal") }
    (server.handlerFor : H2.StreamHandler) stream headers data ended sent
  withHandler responder fun endpoint => do
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority endpoint id attempt 0 1
      | throw (IO.userError "accepted a refusal with a message")
    require ((← calls.get) == 1) "retried a malformed refusal"

private def checkAdmission (sqlite : String) : IO Unit := IO.FS.withTempDir fun dir => do
  let database := dir / "admission.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite database
  let handle ← SQLiteJournal.openProtected sqlite database id
  let checked := SQLiteJournal.checkAdmission sqlite database (some id)
  let store := SQLiteJournal.withAdmission sqlite database (some id) (some 3) handle.store
  let reject := SQLiteJournal.prelaunchWithAdmission (some 3) handle.prelaunch
  let tooBig := "abcd".toUTF8
  let exactSize := "abc".toUTF8
  let one := "a".toUTF8
  let .error _ ← (checked 2 3).toBaseIO | throw (IO.userError "promised more than server supports")
  checked 3 3
  let .error _ ← (reject attempt exactSize one).toBaseIO | throw (IO.userError "oversized prelaunch")
  let .error _ ← (store.begin attempt tooBig).toBaseIO | throw (IO.userError "oversized begin")
  require ((← store.seal attempt ⟨0, one⟩) == .unknown) "rejected begin occupied attempt"
  require ((← store.begin attempt one) == .created) "unexpected prior history"
  let .error _ ← (store.append attempt 0 tooBig).toBaseIO | throw (IO.userError "oversized append")
  require ((← store.append attempt 0 exactSize) == .appended &&
    (← store.append attempt 0 exactSize) == .replayed) "rejection advanced the journal"
  let .error _ ← (store.seal attempt ⟨1, exactSize⟩).toBaseIO | throw (IO.userError "oversized seal")
  require ((← store.seal attempt ⟨1, "ab".toUTF8⟩) == .sealed) "rejected seal changed history"
  let .error _ ← (checked 3 2).toBaseIO | throw (IO.userError "incompatible restart")
  checked 4 3
  let empty := SQLiteJournal.withAdmission sqlite database (some id) (some 0) handle.store
  let other := { attempt with number := 8 }
  require ((← empty.begin other .empty) == .created && (← empty.append other 0 .empty) == .appended &&
    (← empty.seal other ⟨1, .empty⟩) == .sealed) "zero-byte components failed"

def main (args : List String) : IO Unit := do
  let [sqlite, database, producer] := args
    | throw (IO.userError "expected pinned SQLite, an isolated database and a diagnostic producer")
  checkAdmission sqlite
  checkMalformedRefusal
  checkTerminal sqlite ⟨database ++ ".terminal"⟩
  checkRecordIdentity
  checkLateRecordSeal (← JournalAuthority.SQLite.provision sqlite ⟨database ++ ".late"⟩)
  checkRecordBudget sqlite
  checkGatewayBudget
  checkBinding sqlite ⟨database ++ ".binding"⟩ producer
  checkLargeDiagnostic sqlite ⟨database ++ ".diagnostic"⟩ producer
  checkSQLite sqlite ⟨database⟩
  checkRecoveryPrefix sqlite
  checkFork sqlite
  checkRecordResume sqlite
  checkProgress
  checkFinalByte
  checkRetry
  checkObservations
  checkShard
  IO.println "Attributed shard delivered a job before the seal and rejected a tokenless start"
