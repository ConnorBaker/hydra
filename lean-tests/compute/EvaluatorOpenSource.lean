import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationSQLite.Journal

open Hydra.Evaluator Std.Async Std.Net
open Hydra.Evaluator.Journal (Attempt)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def withPeer (server : _root_.Grpc.Server) (run : Grpc.Endpoint → IO Unit) : IO Unit := do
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
          H2.serveTransportAsync (H2.tcpTransportAsync socket) (Grpc.Start.handlerFor server)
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
    | _, _ => pure ()
  finally
    listener.close

private def attempt : Attempt := ⟨41, 7⟩

-- The initial page fits exactly. A tenth committed report adds one byte
-- to the decimal cursor while the producer is still running.
private def rollover (sqlite exe : String) (db : System.FilePath) : IO Unit := do
  let profile := fun n =>
    let pad := String.fromUTF8! (ByteArray.mk (Array.replicate n 120))
    ({ key := "probe", source := "open.nix",
       bindingDescriptor := some (Lean.Json.mkObj [("pad", .str pad)]) } : Profiles.Profile)
  let overhead := Grpc.PageWire.sourcePageBytes attempt 0 Grpc.maxPageBytes - Grpc.maxPageBytes
  let edge := profile (Grpc.maxPageBytes - overhead - ((profile 0).binding exe).size)
  let binding := edge.binding exe
  let size := fun n => (Grpc.PageWire.encodeReply attempt n (.page ⟨attempt, binding, n, #[], none⟩)).size
  require (size 0 == Grpc.maxPageBytes && size 9 == Grpc.maxPageBytes && size 10 == Grpc.maxPageBytes + 1)
    "did not cross the unary page budget at ten"
  let store ← SQLiteJournal.openJournal sqlite db
  let nine ← IO.Promise.new (α := Unit)
  let resume ← IO.Promise.new (α := Unit)
  let ten ← IO.Promise.new (α := Unit)
  let finish ← IO.Promise.new (α := Unit)
  let done ← IO.Promise.new (α := Unit)
  let gated := { store with
    append := fun a i bytes => do
      if i == 9 then
        nine.resolve ()
        discard (IO.wait resume.result?)
      store.append a i bytes
    «seal» := fun a marker => do
      nine.resolve ()
      ten.resolve ()
      discard (IO.wait finish.result?)
      store.seal a marker }
  let service ← Profiles.openService gated exe #[edge] (observeCapture := fun _ _ => do
    nine.resolve ()
    ten.resolve ()
    done.resolve ())
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (SQLiteJournal.readBounded sqlite db none)
  let handlers : Grpc.BlobHandlers := {
    report? := some (SQLiteJournal.reportChunks sqlite db)
    terminal? := some (SQLiteJournal.terminalChunks sqlite db none)
    record? := some (SQLiteJournal.recordChunks sqlite db none)
  }
  let server := Grpc.registerBlobChunks pages handlers
  let server := Grpc.Start.register server service
  try
    withPeer server fun ep => do
      let .ok .admitted ← Grpc.Start.startOn ep ⟨attempt, edge.key⟩ | throw (IO.userError "Start refused")
      discard (IO.wait nine.result?)
      let .ok (.page p) ← Grpc.readPage ep attempt 9 1 | throw (IO.userError "missing ninth frontier")
      require (p.start == 9 && p.source == binding && p.reports.isEmpty && p.terminal.isNone) "wrong open page"
      resume.resolve ()
      discard (IO.wait ten.result?)
      let .error (.status rpc) ← Grpc.readPage ep attempt 10 1
        | throw (IO.userError "old peer supplied oversized open page")
      require (rpc.code == .notFound) "lost old peer refusal"
    let offsets ← IO.mkRef (#[] : Array Nat)
    let read := SQLiteJournal.openSourceChunks sqlite db none
    let current := Grpc.registerBlobChunks server { handlers with
      openSource? := some fun a n off limit budget => do
        offsets.modify (·.push off)
        if (← offsets.get).size == 2 then throw (IO.userError "lost source suffix")
        read a n off limit budget } none binding.size
    withPeer current fun ep => do
      let .error (.status rpc) ← Grpc.readPage ep attempt 10 1
        | throw (IO.userError "returned a partial source")
      require (rpc.code == .unavailable) "wrong interruption status"
      let .ok (.page p) ← Grpc.readPage ep attempt 10 1 binding.size
        | throw (IO.userError "missing source after retry")
      let m := Grpc.maxChunkBytes
      require ((← offsets.get) == #[0, m, 0, m, 2*m, 3*m]) "wrong retry cursor"
      require (p.attempt == attempt && p.start == 10 && p.source == binding &&
        p.reports.isEmpty && p.terminal.isNone) "wrong recovered open observation"
  finally
    resume.resolve ()
    finish.resolve ()
  discard (IO.wait done.result?)

/-- A protected journal can move during a pull. Missing suffixes do not
supply an empty page. A fresh poll can observe the appended row or seal. -/
private def movement (sqlite : String) (db : System.FilePath) : IO Unit := do
  let id ← JournalAuthority.SQLite.provision sqlite db
  let handle ← SQLiteJournal.openProtected sqlite db id
  let store := handle.store
  let binding := ByteArray.mk (Array.replicate (Grpc.maxPageBytes + 1) 255)
  require ((← store.begin attempt binding) == .created) "missing protected begin"
  let pages := Grpc.registerBounded _root_.Grpc.Server.empty (SQLiteJournal.readBounded sqlite db (some id)) (some id)
  let read := SQLiteJournal.openSourceChunks sqlite db (some id)
  let authHandlers : Grpc.BlobHandlers := {
    report? := some handle.reportChunks
    terminal? := some (SQLiteJournal.terminalChunks sqlite db (some id))
    record? := some (SQLiteJournal.recordChunks sqlite db (some id))
    openSource? := some read
  }
  -- Same snapshot label and length, but the last callback violates the
  -- stored slice contract. A source-bound cursor must refuse this page.
  let changed := Grpc.registerBlobChunks pages { authHandlers with
    openSource? := some fun a n off limit budget => do
      let result ← read a n off limit budget
      if off != Grpc.maxPageBytes then return result
      let .chunk c := result | throw (IO.userError "missing last source byte")
      require (c.bytes.data == #[255]) "wrong stored source tail"
      return .chunk { c with bytes := ⟨#[7]⟩ } } (some id)
  withPeer changed fun ep => do
    let .page p ← (Grpc.readerAtAuthority ep id).reader.readPage attempt 0 1
      | throw (IO.userError "expected the altered source to pass range checks")
    require (p.source == (binding.extract 0 Grpc.maxPageBytes).push 7 && p.start == 0 &&
      p.reports.isEmpty && p.terminal.isNone) "wrong equal-length counterexample"
    let cursor : Remote.Cursor ByteArray ByteArray ByteArray := .initial attempt binding
    let .error .wrongSource := cursor.acceptPage p 1
      | throw (IO.userError "expected rejection of the altered source")
  let expired := Grpc.registerBounded _root_.Grpc.Server.empty (fun _ _ _ _ => pure (some (.expired 1))) (some id)
  withPeer (Grpc.registerBlobChunks expired { authHandlers with openSource? := some read } (some id)) fun ep => do
    let .expired 1 ← (Grpc.readerAtAuthority ep id).reader.readPage attempt 0 1
      | throw (IO.userError "expired position became a page")
  withPeer (Grpc.registerBlobChunks pages authHandlers (some id) (binding.size - 1)) fun ep => do
    let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt 0 1
      | throw (IO.userError "exceeded server budget")
    require (rpc.code == .resourceExhausted) "wrong source refusal"
  let row := "row".toUTF8
  let marker : Journal.Terminal ByteArray := ⟨1, "done".toUTF8⟩
  let change ← IO.mkRef false
  let offsets ← IO.mkRef (#[] : Array Nat)
  let current := Grpc.registerBlobChunks pages { authHandlers with
    openSource? := some fun a n off limit budget => do
      require (a == attempt && limit == Grpc.maxChunkBytes && budget == Grpc.maxReportBytes)
        "wrong open source attempt, chunk limit or server budget"
      if n == 0 then offsets.modify (·.push off)
      let result ← read a n off limit budget
      if off == 0 && (← change.get) then
        if n == 0 then
          require ((← store.append attempt 0 row) == .appended) "missing append"
        else
          require ((← store.seal attempt marker) == .sealed) "missing seal"
      return result } (some id)
  withPeer current fun ep => do
    let reader := (Grpc.readerAtAuthority ep id).reader
    let .unknown ← reader.readPage ⟨42, 7⟩ 0 1 | throw (IO.userError "invented unknown attempt")
    let .offsetAhead 0 ← reader.readPage attempt 1 1 | throw (IO.userError "lost ahead boundary")
    let .error (.invalidReply _) ← Grpc.readPageAtAuthority ep id attempt 0 1 (binding.size - 1)
      | throw (IO.userError "exceeded client budget")
    offsets.set #[]
    let .page p ← reader.readPage attempt 0 1 | throw (IO.userError "missing protected empty page")
    require (p.source == binding && p.start == 0 && p.reports.isEmpty && p.terminal.isNone) "wrong protected page"
    require ((← offsets.get) == (Array.range 5).map (· * Grpc.maxChunkBytes))
      "wrong open source offsets at the protected frontier"
    change.set true
    for n in [0, 1] do
      let .error (.status rpc) ← Grpc.readPageAtAuthority ep id attempt n 1
        | throw (IO.userError "combined different open frontiers")
      require (rpc.code == .notFound) "wrong changed frontier status"
      let .page page ← reader.readPage attempt n 1 | throw (IO.userError "missing changed journal")
      require (page.attempt == attempt && page.source == binding && page.start == n) "changed identity"
      if n == 0 then
        require (page.reports.map (·.report) == #[row] && page.terminal.isNone) "lost appended row"
      else
        require (page.reports.isEmpty && page.terminal == some marker) "lost seal"

def main (args : List String) : IO Unit := do
  let [sqlite, exe] := args | throw (IO.userError "expected SQLite and a ten-report producer")
  IO.FS.withTempDir fun root => do
    rollover sqlite exe (root / "legacy.sqlite")
    movement sqlite (root / "protected.sqlite")
  IO.println "Exact open frontier recovered across decimal rollover, interruption, append and seal"
