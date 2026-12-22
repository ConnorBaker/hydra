import HydraSqlSQLiteFfi.Connection
import HydraSqlSQLiteFfi.Persistent
import HydraSqlSQLiteFfi.Pool

open Hydra.Sql.SQLiteFfi

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

private def requireFailure {α : Type} (action : IO α) (message : String) : IO Unit := do
  match ← action.toBaseIO with
  | .ok _ => throw (IO.userError message)
  | .error _ => pure ()

private def withTempDb (act : System.FilePath → IO Unit) : IO Unit := do
  let pid ← IO.Process.getPID
  let now ← IO.monoMsNow
  let dir : System.FilePath := s!".lake/tmp/sql-ffi-test-{pid}-{now}"
  IO.FS.createDirAll dir
  let db := dir / "test.sqlite"
  try
    act db
  finally
    for suffix in ["", "-journal", "-wal", "-shm"] do
      let f : System.FilePath := ⟨db.toString ++ suffix⟩
      if ← f.pathExists then
        try IO.FS.removeFile f catch _ => pure ()
    try IO.FS.removeDir dir catch _ => pure ()

def main : IO Unit := do
  withTempDb fun db => do
    -- Opening nonexistent DB without create must fail (-ifexists semantics).
    requireFailure (Connection.open db (create := false)) "expected open without create to fail"

    -- Open persistently with create := true and verify default PRAGMAs.
    Connection.withConnection db (create := true) fun conn => do
      let jm ← conn.queryLines "PRAGMA journal_mode;"
      require (jm == "delete") s!"expected delete journal_mode, got {jm}"
      let sync ← conn.queryLines "PRAGMA synchronous;"
      require (sync == "3") s!"expected synchronous=EXTRA (3), got {sync}"
      let fk ← conn.queryLines "PRAGMA foreign_keys;"
      require (fk == "1") s!"expected foreign_keys=1, got {fk}"
      let bt ← conn.queryLines "PRAGMA busy_timeout;"
      require (bt == "5000") s!"expected busy_timeout=5000, got {bt}"

      -- Create parent/child schema with foreign key constraint.
      conn.exec "
        CREATE TABLE parents (
          id INTEGER PRIMARY KEY,
          label TEXT NOT NULL
        ) STRICT;
        CREATE TABLE children (
          id INTEGER PRIMARY KEY,
          parent_id INTEGER NOT NULL REFERENCES parents(id),
          payload BLOB
        ) STRICT;
      "

      -- Foreign key constraint violation must fail and keep DB clean.
      requireFailure
        (conn.exec "INSERT INTO children (id, parent_id, payload) VALUES (1, 999, X'aa');")
        "expected foreign key violation"

      -- Parameterized insert and persistent handle reuse across multiple queries.
      let payload := ByteArray.mk #[0xde, 0xad, 0xbe, 0xef]
      conn.execParams "INSERT INTO parents (id, label) VALUES (?, ?);"
        #[.int 1, .text "root"]
      conn.execParams "INSERT INTO children (id, parent_id, payload) VALUES (?, ?, ?);"
        #[.int 10, .int 1, .blob payload]
      conn.execParams "INSERT INTO children (id, parent_id, payload) VALUES (?, ?, ?);"
        #[.int 11, .int 1, .null]

      let rows ← conn.queryLinesParams
        "SELECT id, parent_id, lower(hex(payload)) FROM children WHERE parent_id = ? ORDER BY id;"
        #[.int 1]
      require (rows == "10|1|deadbeef\n11|1|")
        s!"unexpected parameterized query rows: {rows}"

      -- Multi-SELECT batch and empty/NULL-column row separators.
      let multi ← conn.queryLines "SELECT 1, 'a'; SELECT 2, 'b';"
      require (multi == "1|a\n2|b") s!"unexpected multi-SELECT result: {multi}"
      let emptyMid ← conn.queryLines "SELECT 'before'; SELECT ''; SELECT 'after';"
      require (emptyMid == "before\n\nafter") s!"unexpected empty-middle row separator result: {emptyMid}"
      let nullFirst ← conn.queryLines "SELECT NULL, 'x'; SELECT 'y';"
      require (nullFirst == "|x\ny") s!"unexpected null-first row separator result: {nullFirst}"
      let nullMid ← conn.queryLines "SELECT 'a'; SELECT NULL, NULL; SELECT 'b';"
      require (nullMid == "a\n|\nb") s!"unexpected null-middle row separator result: {nullMid}"
      let emptyLead ← conn.queryLines "SELECT ''; SELECT 'after';"
      require (emptyLead == "after") s!"unexpected empty-lead row result: {emptyLead}"
      let emptyThenNull ← conn.queryLines "SELECT ''; SELECT NULL, 'a';"
      require (emptyThenNull == "|a") s!"unexpected empty-then-null row result: {emptyThenNull}"

      -- Committed transaction persists data on the same connection.
      conn.withTransaction fun tx => do
        tx.execParams "INSERT INTO parents (id, label) VALUES (?, ?);"
          #[.int 2, .text "committed"]
      let countCommitted ← conn.queryLines "SELECT count(*) FROM parents;"
      require (countCommitted == "2") s!"expected 2 parents after commit, got {countCommitted}"

      -- Transactional query returns committed result only after COMMIT succeeds.
      let txCount ← conn.queryLinesInTransaction
        "SELECT count(*) FROM parents WHERE id <= 2;" (readOnly := true)
      require (txCount == "2") s!"expected 2 from queryLinesInTransaction, got {txCount}"

      -- Multi-statement batch inside a transaction stops at first error (-bail semantics)
      -- and rolls back earlier statements in the transaction.
      requireFailure (conn.withTransaction fun tx =>
        tx.exec "INSERT INTO parents (id, label) VALUES (99, 'ok'); INSERT INTO children (id, parent_id, payload) VALUES (99, 999, NULL); INSERT INTO parents (id, label) VALUES (100, 'never');")
        "expected multi-statement batch to abort on FK violation"
      let countAfterBail ← conn.queryLines "SELECT count(*) FROM parents WHERE id IN (99, 100);"
      require (countAfterBail == "0") s!"expected multi-statement tx rollback, got {countAfterBail}"

      -- Failed transaction rolls back earlier writes in the same transaction.
      requireFailure (conn.withTransaction fun tx => do
        tx.execParams "INSERT INTO parents (id, label) VALUES (?, ?);"
          #[.int 3, .text "rolled-back"]
        tx.exec "INSERT INTO children (id, parent_id, payload) VALUES (20, 4242, NULL);")
        "expected transaction failure on FK error"
      let inTx ← conn.inTransaction
      require (!inTx) "expected connection not to remain in transaction after rollback"
      let countAfterRollback ← conn.queryLines "SELECT count(*) FROM parents;"
      require (countAfterRollback == "2")
        s!"expected 2 parents after rollback, got {countAfterRollback}"

      -- Explicit close is idempotent and subsequent operations fail.
      conn.close
      conn.close
      requireFailure (conn.queryLines "SELECT 1;") "expected query on closed connection to fail"

    -- Reopen existing DB in read-only mode and verify persisted rows.
    Connection.withConnection db (create := false) (readOnly := true) fun ro => do
      let label ← ro.queryLines "SELECT label FROM parents WHERE id = 2;"
      require (label == "committed") s!"expected committed row in read-only handle, got {label}"
      requireFailure (ro.exec "INSERT INTO parents (id, label) VALUES (4, 'nope');")
        "expected write on read-only connection to fail"

    -- PersistentClient preserves query_only enforcement on readOnly transactions
    -- (restoring write access afterwards) and avoids double-BEGIN on explicit transactions.
    PersistentClient.withClient { path := db, create := false } fun client => do
      requireFailure
        (client.transaction "INSERT INTO parents (id, label) VALUES (4, 'ro');" true)
        "expected readOnly PersistentClient transaction write to fail"
      let explicitRow ← client.transaction
        "BEGIN IMMEDIATE; INSERT INTO parents (id, label) VALUES (5, 'explicit'); SELECT id FROM parents WHERE id = 5; COMMIT;"
        false
      require (explicitRow == "5")
        s!"expected explicit BEGIN/COMMIT batch via PersistentClient.transaction to succeed, got {explicitRow}"

  -- Existing WAL-mode databases must be rejected when requireDeleteMode := true and create := false.
  withTempDb fun walDb => do
    Connection.withConnection walDb (create := true) (requireDeleteMode := false) fun conn => do
      let mode ← conn.queryLines "PRAGMA journal_mode = WAL;"
      require (mode == "wal") s!"expected wal journal_mode setup, got {mode}"
    requireFailure (Connection.open walDb (create := false) (readOnly := true) (requireDeleteMode := true))
      "expected read-only open of WAL database with requireDeleteMode to fail"
    requireFailure (Connection.open walDb (create := false) (readOnly := false) (requireDeleteMode := true))
      "expected writable open of WAL database without create and with requireDeleteMode to fail"

  -- Atomic rename replacement must be detected by sameFile and transparently
  -- reopen pooled clients for both writable and read-only callers.
  withTempDb fun first => do
    let second : System.FilePath := ⟨first.toString ++ ".replacement"⟩
    try
      Connection.withConnection first (create := true) fun c =>
        c.exec "CREATE TABLE tag (v TEXT NOT NULL) STRICT; INSERT INTO tag VALUES ('first');"
      Connection.withConnection second (create := true) fun c =>
        c.exec "CREATE TABLE tag (v TEXT NOT NULL) STRICT; INSERT INTO tag VALUES ('second');"
      PersistentClient.withClient { path := first, create := false } fun rwClient => do
        PersistentClient.withClient { path := first, create := false, readOnly := true } fun roClient => do
          require (← rwClient.sameFile) "expected rwClient.sameFile before rename"
          require (← roClient.sameFile) "expected roClient.sameFile before rename"
          let r1 ← Pool.pooledQueryLines first "SELECT v FROM tag;" (readOnly := false)
          let r2 ← Pool.pooledQueryLines first "SELECT v FROM tag;" (readOnly := true)
          require (r1 == "first" && r2 == "first") s!"unexpected values before rename: {r1}, {r2}"
          IO.FS.rename second first
          require (!(← rwClient.sameFile)) "expected rwClient.sameFile = false after atomic rename"
          require (!(← roClient.sameFile)) "expected roClient.sameFile = false after atomic rename"
          let rwAfter ← rwClient.queryLines "SELECT v FROM tag;"
          let roAfter ← roClient.queryLines "SELECT v FROM tag;"
          require (rwAfter == "second" && roAfter == "second")
            s!"expected PersistentClient to reopen after rename, got {rwAfter}, {roAfter}"
          let pRw ← Pool.pooledQueryLines first "SELECT v FROM tag;" (readOnly := false)
          let pRo ← Pool.pooledQueryLines first "SELECT v FROM tag;" (readOnly := true)
          require (pRw == "second" && pRo == "second")
            s!"expected Pool.pooledQueryLines to reopen after rename, got {pRw}, {pRo}"
          let _ ← Pool.pooledQueryLines first "INSERT INTO tag VALUES ('after-rename');" (readOnly := false)
          let pCheck ← Pool.pooledQueryLines first "SELECT count(*) FROM tag;" (readOnly := true)
          require (pCheck == "2") s!"expected write after rename to succeed, got count={pCheck}"
    finally
      Pool.closeAll
      for suffix in ["", "-journal", "-wal", "-shm"] do
        let f : System.FilePath := ⟨second.toString ++ suffix⟩
        if ← f.pathExists then
          try IO.FS.removeFile f catch _ => pure ()

  -- In-place binary overwrite (same st_dev/st_ino and colliding file_change_counter)
  -- must never return stale cached B-tree pages or SQLITE_CORRUPT.
  withTempDb fun db => do
    try
      Connection.withConnection db (create := true) fun c =>
        c.exec "CREATE TABLE t (id INTEGER PRIMARY KEY, v TEXT NOT NULL); INSERT INTO t VALUES (1, 'orig'), (2, 'orig2'); CREATE INDEX idx_v ON t(v);"
      let snap ← IO.FS.readBinFile db
      for i in [:10] do
        let label := s!"mut{i}"
        Connection.withConnection db (create := false) fun c =>
          c.exec s!"UPDATE t SET v = '{label}' WHERE id = 1;"
        let ro ← Pool.pooledQueryLines db "SELECT v FROM t WHERE id = 1;" (readOnly := true)
        let rw ← Pool.pooledQueryLines db "SELECT v FROM t WHERE id = 1;" (readOnly := false)
        require (ro == label && rw == label)
          s!"expected fresh value {label} after mutation {i}, got ro={ro}, rw={rw}"
        IO.FS.writeBinFile db snap
        let roRestored ← Pool.pooledQueryLines db "SELECT v FROM t WHERE id = 1;" (readOnly := true)
        let rwRestored ← Pool.pooledQueryLines db "SELECT v FROM t WHERE id = 1;" (readOnly := false)
        require (roRestored == "orig" && rwRestored == "orig")
          s!"expected restored 'orig' after in-place overwrite {i}, got ro={roRestored}, rw={rwRestored}"
    finally
      Pool.closeAll

  -- Prepared-statement LRU cache hits, >64-query eviction, uncacheable SQL handling,
  -- and transactional batch execution via pooledExecBatchParams / pooledQueryLinesParams.
  withTempDb fun db => do
    try
      Connection.withConnection db (create := true) fun conn => do
        conn.exec "
          CREATE TABLE batch_items (
            id INTEGER PRIMARY KEY,
            label TEXT NOT NULL,
            data BLOB
          ) STRICT;
        "
        -- Repeated hits on the same cached parameterized statement.
        for i in [:80] do
          let r ← conn.queryLinesParams "SELECT ?, ?;" #[.int (Int64.ofInt i), .text s!"hit-{i}"]
          require (r == s!"{i}|hit-{i}") s!"unexpected cache-hit result: {r}"

        -- >64 distinct parameterized queries force LRU eviction (capacity = 64).
        for i in [:80] do
          let r ← conn.queryLinesParams s!"SELECT ?, {i}; -- distinct-{i}" #[.int (Int64.ofInt i)]
          require (r == s!"{i}|{i}") s!"unexpected distinct query {i} result: {r}"

        -- Re-run both evicted early entries (0..15) and still-cached recent entries (64..79).
        for i in [:16] do
          let r ← conn.queryLinesParams s!"SELECT ?, {i}; -- distinct-{i}" #[.int (Int64.ofInt (i + 100))]
          require (r == s!"{i + 100}|{i}") s!"unexpected re-prepared evicted query {i}: {r}"
        for offset in [:16] do
          let i := offset + 64
          let r ← conn.queryLinesParams s!"SELECT ?, {i}; -- distinct-{i}" #[.int (Int64.ofInt (i + 200))]
          require (r == s!"{i + 200}|{i}") s!"unexpected cached recent query {i}: {r}"

        -- Uncacheable SQL (PRAGMA / DDL / temp) and multi-statement rejection.
        let uv ← conn.queryLinesParams "PRAGMA user_version;" #[]
        require (uv == "0") s!"unexpected PRAGMA user_version: {uv}"
        let tv ← conn.withTransaction fun tx => do
          tx.execParams "CREATE TEMP TABLE scratch_temp (v TEXT);" #[]
          tx.execParams "INSERT INTO temp.scratch_temp (v) VALUES (?);" #[.text "ok"]
          tx.queryLinesParams "SELECT v FROM TEMP.scratch_temp;" #[]
        require (tv == "ok") s!"unexpected TEMP query result: {tv}"
        let extraSemi ← conn.queryLinesParams "SELECT ?; ;" #[.int 7]
        require (extraSemi == "7") s!"unexpected trailing semicolon query result: {extraSemi}"
        requireFailure
          (conn.queryLinesParams "SELECT ?; SELECT ?;" #[.int 1, .int 2])
          "expected multi-statement parameterized query to fail"

        -- Empty batch via Connection.execBatchParams is a clean no-op transaction.
        let emptyConnOut ← conn.execBatchParams
          "BEGIN IMMEDIATE;"
          "INSERT INTO batch_items (id, label, data) VALUES (?, ?, ?);"
          #[]
          "COMMIT;"
        require (emptyConnOut == "") s!"expected empty output for empty batch, got {emptyConnOut}"

        -- Parameterized query with embedded NUL bytes in BLOB via Connection.execBatchParams.
        let nulBlob := ByteArray.mk #[0x00, 0x41, 0x00, 0xff, 0x00]
        let retOut ← conn.execBatchParams
          "BEGIN IMMEDIATE;"
          "INSERT INTO batch_items (id, label, data) VALUES (?, ?, ?) RETURNING id, label, data;"
          #[#[.int 1, .text "first", .blob nulBlob],
            #[.int 2, .text "second", .null]]
          "COMMIT;"
        require (retOut == "1|first|004100ff00\n2|second|")
          s!"unexpected batch RETURNING output: {retOut}"

      -- Empty batch via Pool.pooledExecBatchParams.
      let emptyPoolOut ← Pool.pooledExecBatchParams db
        "BEGIN IMMEDIATE;"
        "INSERT INTO batch_items (id, label, data) VALUES (?, ?, ?);"
        #[]
        "COMMIT;"
      require (emptyPoolOut == "")
        s!"expected empty output for pooled empty batch, got {emptyPoolOut}"

      -- Valid pooled batch with embedded-NUL ByteArray blobs.
      let blobA := ByteArray.mk #[0x00, 0x00, 0xde, 0xad, 0x00]
      let blobB := ByteArray.mk #[0xbe, 0x00, 0xef]
      let poolRet ← Pool.pooledExecBatchParams db
        "BEGIN IMMEDIATE;"
        "INSERT INTO batch_items (id, label, data) VALUES (?, ?, ?) RETURNING id, lower(hex(data));"
        #[#[.int 10, .text "a", .blob blobA],
          #[.int 11, .text "b", .blob blobB]]
        "COMMIT;"
      require (poolRet == "10|0000dead00\n11|be00ef")
        s!"unexpected pooled batch RETURNING output: {poolRet}"

      let checkBlob ← Pool.pooledQueryLinesParams db
        "SELECT length(data), lower(hex(data)) FROM batch_items WHERE id = ?;"
        #[.int 10] (readOnly := true)
      require (checkBlob == "5|0000dead00")
        s!"unexpected pooled blob round-trip: {checkBlob}"

      -- Mid-batch PRIMARY KEY constraint violation must roll back the entire batch atomically.
      requireFailure
        (Pool.pooledExecBatchParams db
          "BEGIN IMMEDIATE;"
          "INSERT INTO batch_items (id, label, data) VALUES (?, ?, ?);"
          #[#[.int 20, .text "should-rollback-1", .blob blobA],
            #[.int 21, .text "should-rollback-2", .blob blobB],
            #[.int 10, .text "duplicate-pk", .null],
            #[.int 22, .text "never-reached", .null]]
          "COMMIT;")
        "expected mid-batch PK violation to fail"
      let afterFailCount ← Pool.pooledQueryLinesParams db
        "SELECT count(*) FROM batch_items WHERE id >= ?;"
        #[.int 20] (readOnly := true)
      require (afterFailCount == "0")
        s!"expected atomic rollback leaving 0 rows >= 20, got {afterFailCount}"

      -- Clean close, unlink, and reopen fresh DB at the same path.
      Pool.closeAll
      IO.FS.removeFile db
      Connection.withConnection db (create := true) fun fresh => do
        fresh.exec "CREATE TABLE reopened (id INTEGER PRIMARY KEY, b BLOB) STRICT;"
      let reopenedOut ← Pool.pooledExecBatchParams db
        "BEGIN IMMEDIATE;"
        "INSERT INTO reopened (id, b) VALUES (?, ?) RETURNING id, b;"
        #[#[.int 1, .blob (ByteArray.mk #[0x00, 0x7f, 0x00])]]
        "COMMIT;"
      require (reopenedOut == "1|007f00")
        s!"unexpected reopened batch output: {reopenedOut}"
      let reopenedCount ← Pool.pooledQueryLinesParams db
        "SELECT count(*) FROM reopened WHERE id = ?;"
        #[.int 1] (readOnly := true)
      require (reopenedCount == "1")
        s!"expected 1 row in reopened DB, got {reopenedCount}"

      -- Session-scoped PRAGMA query_only = ON must not persist across pooled writable batches.
      let qoVal ← Pool.pooledQueryLines db "PRAGMA query_only = ON;\nSELECT 1;" (readOnly := false)
      require (qoVal == "1") s!"unexpected query_only SELECT result: {qoVal}"
      discard <| Pool.pooledQueryLines db
        "CREATE TABLE after_qo (id INTEGER PRIMARY KEY); INSERT INTO after_qo VALUES (42);"
        (readOnly := false)
      let afterQo ← Pool.pooledQueryLines db "SELECT id FROM after_qo;" (readOnly := true)
      require (afterQo == "42") s!"expected writable batch after query_only=ON to succeed, got {afterQo}"
    finally
      Pool.closeAll

  IO.println "SqlFfi: all persistent sqlite-ffi tests passed"
