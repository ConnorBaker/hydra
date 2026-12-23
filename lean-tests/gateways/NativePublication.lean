import HydraCompletionSQLite.Reserved
import HydraCompletionPostgres.Reserved
import HydraDeliveryPostgres.NativePublication
import HydraCompletionSql.Codec
import HydraCompletionSQLite.History
import HydraDeliverySQLite.NativePublication
import HydraNixExecution.LaunchDescriptor
import HydraPlanning.Planning
import HydraCompletionSqlLaws.Codec

open Lean Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Store
open Hydra.Controller.NativePublication

private def key : Key := ⟨40, 2⟩

private def require (actual : Bool) (message : String) : IO Unit := do
  unless actual do throw (IO.userError message)

-- Operator code cannot turn a pre-commit receipt into a completed launch
-- or commit arbitrary bytes through a publication journal.
example (_journal : Journal) (_completed : Completed) : True := by
  fail_if_success
    suffices Completed from trivial
    constructor
  fail_if_success
    suffices Journal from trivial
    constructor
  fail_if_success
    suffices Destination from trivial
    constructor
  fail_if_success have : IO Bool := _journal.commit _completed "unrelated".toUTF8
  trivial

-- Publication capability and checkpoint descriptions are strictly separated.
-- Callers holding only `Pool` or `ManagedPool` cannot obtain `PublicationAuthority`
-- or open, read or commit publications.
open Hydra.Completion.Postgres.Evidence (Pool ManagedPool PublicationAuthority) in
open Hydra.Completion.Postgres.Publication (Target Link) in
example (_pool : Pool) (_managed : ManagedPool) (_authority : PublicationAuthority)
    (_destination : Destination) (_target : Target) (_link : Link) : True := by
  fail_if_success
    suffices PublicationAuthority from trivial
    constructor
  fail_if_success have : PublicationAuthority := _pool
  fail_if_success have : PublicationAuthority := _managed
  fail_if_success have : Pool := _authority
  fail_if_success have : IO Journal := NativePublication.Postgres.openJournal _pool _destination
  fail_if_success have : IO Bool := _pool.commitPublication _link
  fail_if_success have : IO (Option ByteArray) := _pool.readPublication _target
  fail_if_success have : IO LedgerLineage := _pool.openPublication _link.target.destination
  fail_if_success have : IO Bool := _authority.commitPublication _target
  fail_if_success have : IO Bool := _authority.commitPublication _link.reference
  fail_if_success have : IO String := _pool.adapter.execute "SELECT 1" true
  fail_if_success have : IO String := _authority.pool.adapter.execute "SELECT 1" true
  trivial

example {_destination _other : Destination} {_result _next : Completed}
    (_checked : Current _destination _result) : True := by
  fail_if_success have : Current _other _result := _checked
  fail_if_success have : Current _destination _next := _checked
  fail_if_success
    suffices Current _destination _result from trivial
    constructor
  trivial

private def rejected (action : IO Bool) (reason : String) : IO Unit := do
  if let .ok true ← action.toBaseIO then throw (IO.userError s!"published despite {reason}")

-- A different ledger must fail the read before it can answer even with absence.
private def rejectForeignRead (journal : Journal) (destination : Destination) (completed : Completed) : IO Unit := do
  let .error (.userError "native publication belongs to another completion ledger") ←
      (observe journal destination completed).toBaseIO
    | throw (IO.userError "matching receipt bytes bypassed the publication ledger check")

private def source (directory : System.FilePath) : String :=
  s!"local?root={directory / "source"}"

private def settings (directory : System.FilePath) (available := true) : Config :=
  ⟨if available then source directory else s!"local?root={directory / "missing"}",
    "receiver", s!"local?root={directory / "receiver"}", directory / "roots", 81⟩

-- Instantiate the same built-in derivation in each private source store.
-- The manifest is the output's only other closure member.
private def instantiate (nix directory : System.FilePath) : IO Unit := do
  let expression := r#"let job = derivation {
    name = "native-root"; system = "builtin"; builder = "builtin:buildenv";
    derivations = []; manifest = builtins.toFile "native-leaf" "child";
    allowSubstitutes = false; __contentAddressed = true;
  }; in job.drvPath"#
  let drv ← IO.Process.run {
    cmd := nix.toString
    args := #["--store", source directory, "eval", "--raw", "--expr", expression]}
  IO.FS.writeFile (directory / "derivation") drv

private def proposal (directory : System.FilePath) :
    IO (Hydra.GrantProposal.Call UInt64 UInt64 String) := do
  let derivation ← IO.FS.readFile (directory / "derivation")
  let launch : LaunchDescriptor.Expected :=
    ⟨"fixture", derivation, "out", none, some "/nix/store", some (source directory), some (source directory)⟩
  return ⟨key, 7, ⟨9, none, ← IO.ofExcept (LaunchDescriptor.encode launch)⟩⟩

private def ledger (sqlite directory : System.FilePath) :
    IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray) :=
  ReservedSQLite.openEvidenceStore sqlite (directory / "ledger.sqlite") "native" 1

private def openFixture (sqlite nix nixStore directory : System.FilePath) (available := true) :
    IO (Completed × Journal × Destination) := do
  let store ← ledger sqlite directory
  let call ← proposal directory
  let (.terminal .succeeded, some completed) ← readCompleted store call
    | throw (IO.userError "could not recover the first native result")
  let (_, wrong) ← readCompleted store { call with request := { call.request with claimant := 8 } }
  require wrong.isNone "a different claimant obtained the original result"
  let original ← IO.FS.readBinFile (directory / "original-receipt")
  require (original.data == completed.receipt.encode.data) "the original result receipt changed"
  let journal ← NativePublication.SQLite.openJournal sqlite (directory / "ledger.sqlite")
  let destination ← openDestination nix nixStore "/nix/store" (settings directory available)
  return (completed, journal, destination)

private def seedWith (store : ReservedEvidenceStore UInt64 UInt64 String ByteArray)
    (nix nixStore directory : System.FilePath) (beforeResolve : IO Unit) : IO Unit := do
  let expected ← proposal directory
  let blocked := { expected with operation := 6, request.claimant := 8 }
  let offers ← IO.ofExcept <| Planning.Offers.capture "native" #[⟨"slot", 1, (← store.held).size⟩]
    #[⟨expected.key, .realization, #[⟨⟨"large", "other", #[2]⟩, blocked, rfl⟩,
      ⟨⟨"one", "fixture", #[1]⟩, expected, rfl⟩]⟩]
  let .ok #[call] ← Planning.candidates offers (fun snapshot => pure snapshot.plan)
    | throw (IO.userError "expected one feasible proposal")
  require (call == expected) "planning changed the selected grant"
  store.reserve call.key
  let .grant (.recorded (.granted assignment)) ← store.grant call.key call.operation call.request
    | throw (IO.userError "the native grant was refused")
  let (_, early) ← readCompleted store call
  require early.isNone "a pending grant became completed"
  let handle : NativeResult.Dispatch :=
    ⟨call.key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩
  let drv ← IO.FS.readFile (directory / "derivation")
  let paths ← IO.Process.run {
    cmd := nix.toString
    args := #["--store", source directory, "path-info", "--all"] }
  let cold := paths.trimAscii.toString.splitOn "\n"
  require (cold.length == 2 && cold.contains drv && cold.any (·.endsWith "-native-leaf"))
    "source store must contain only the derivation and manifest before start"
  let client : Nix.Client := ⟨nixStore, source directory⟩
  let job : ExecutionAuthority.NixSelection := ⟨client, client, "/nix/store", ⟨drv, #[("out", none)]⟩, "out"⟩
  let worker ← ExecutionAuthority.openNix store nix (fun descriptor => do
    let some selected := LaunchDescriptor.resolve (fun p => if p == "fixture" then some job else none) descriptor
      | throw (IO.userError "dispatch does not match the selected derivation")
    return selected) (fun _ => pure false)
  let .bound ← worker.bind handle | throw (IO.userError "binding failed")
  let .started ← worker.start handle | throw (IO.userError "worker did not start")
  let .existing ← worker.start handle | throw (IO.userError "duplicate start did not reuse the launch")
  for _ in [:1500] do
    if let some ⟨_, some _⟩ ← worker.observe handle then break
    IO.sleep 10
  let some ⟨_, some reply⟩ ← worker.observe handle | throw (IO.userError "timed out waiting for worker")
  discard <| IO.ofExcept reply
  let .abstained ← worker.complete handle (fun _ => pure none)
    | throw (IO.userError "an unclassified realization reached resolution")
  let .pending ← store.read key | throw (IO.userError "abstention decided the generation")
  require ((← store.held) == #[(key, assignment)]) "abstention settled the assignment"
  let uncertain := (do
    let .proposed (.succeeded _) (.ok .committed) ← worker.complete handle (fun reply => do
      let bundle ← IO.ofExcept reply
      let some evidence := NativeResult.evidenceOf bundle
        | throw (IO.userError "expected one realized output")
      require (evidence.derivationPath == drv && evidence.outputName == "out" &&
        !cold.contains evidence.outputPath) "wrong realized output"
      let some receipt ← NativeResult.capture nix handle evidence bundle
        | throw (IO.userError "Nix did not supply the exact native receipt")
      IO.FS.writeBinFile (directory / "original-receipt") receipt.encode
      beforeResolve
      return some (.succeeded receipt.encode))
      | throw (IO.userError "native completion refused")
    throw (IO.userError "native success reply lost") : IO Unit)
  let .error (.userError "native success reply lost") ← uncertain.toBaseIO
    | throw (IO.userError "expected the worker's lost outcome reply")

private def seed (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  seedWith (← ledger sqlite directory) nix nixStore directory do
    -- Retain a copy with the same identity and grant but without the receipt.
    IO.FS.writeBinFile (directory / "pending.sqlite") (← IO.FS.readBinFile (directory / "ledger.sqlite"))

-- Keep the grant and output NAR fixed. In a separate ledger copy, record
-- a worker view in which only the manifest NAR hash differs from the source.
private def changedDependency (sqlite nix nixStore directory : System.FilePath)
    (completed : Completed) : IO (Completed × Journal) := do
  let config := settings directory
  let root := completed.receipt.result.artifact
  let captured ← PublicationEvidence.capture nix ⟨nixStore, config.sourceStore⟩
    ⟨config.sourceStore, "restart", "/nix/store"⟩ #[root]
  let table := captured.table
  let some (child, row) := table.toList.find? fun (path, _) => path != root.path
    | throw (IO.userError "missing dependency")
  let digest := PublicationEvidence.closureSha256 table
  require (completed.receipt.closureSha256? == some digest) "worker did not commit the full closure"
  let extra := table.insert child { row with references := #[child, root.path] }
  let reordered := table.insert child { row with references := #[root.path, child, root.path] }
  require (PublicationEvidence.closureSha256 extra == PublicationEvidence.closureSha256 reordered &&
    PublicationEvidence.closureSha256 extra != digest) "digest failed to compare direct reference sets"
  let alternate := table.insert child { row with narHash := root.narHash }
  let changed := PublicationEvidence.closureSha256 alternate
  require (changed != digest) "changing a dependency did not change the digest"
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "original-receipt")))
  let bytes := (raw.setObjVal! "closureSha256" (toJson changed)).compress.toUTF8
  let large := (List.range 160).foldl (fun t i => t.insert (child ++ toString i) row) table
  let largeBytes := (raw.setObjVal! "closureSha256" (toJson (PublicationEvidence.closureSha256 large))).compress.toUTF8
  require ((toJson large.toList).compress.utf8ByteSize > SQLiteHistory.referenceLimit &&
    largeBytes.size == bytes.size && largeBytes.size ≤ SQLiteHistory.referenceLimit)
    "closure growth exceeded the fixed receipt budget"
  let legacy := Json.mkObj [("version", toJson 1), ("binding", ← IO.ofExcept (raw.getObjVal? "binding")),
    ("result", toJson completed.receipt.result)]
  let some v1 := NativeResult.read completed.handle legacy.compress.toUTF8
    | throw (IO.userError "version 1 receipt no longer decodes")
  require (v1.closureSha256?.isNone && v1.encode == legacy.compress.toUTF8)
    "version 1 replay changed evidence or bytes"
  for invalid in [legacy.setObjVal! "version" (toJson 2), raw.setObjVal! "version" (toJson 1),
      raw.setObjVal! "closureSha256" (toJson "short"), raw.setObjVal! "version" (toJson 3)] do
    require (NativeResult.read completed.handle invalid.compress.toUTF8).isNone "invalid receipt version or digest"
  let fork := directory / "different-dependency.sqlite"
  IO.FS.writeBinFile fork (← IO.FS.readBinFile (directory / "ledger.sqlite"))
  discard <| SQLiteHistory.query sqlite fork s!"UPDATE hydra_reserved_evidenced_requests
    SET success_reference = X'{Sql.encodeBlob bytes}' WHERE state = 'succeeded';"
  let store ← ReservedSQLite.openEvidenceStore sqlite fork "native" 1
  let (_, some other) ← readCompleted store (← proposal directory)
    | throw (IO.userError "could not reopen alternate receipt")
  require (other.receipt.encode == bytes && other.receipt.result.artifact == root)
    "reopening changed the worker evidence"
  return (other, ← NativePublication.SQLite.openJournal sqlite fork)

private def prepare (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (completed, journal, destination) ← openFixture sqlite nix nixStore directory
  require (← (·.isNone) <$> observe journal destination completed)
    "native success alone implied current publication"
  let stale ← NativePublication.SQLite.openJournal sqlite (directory / "pending.sqlite")
  rejected (publish stale destination completed) "missing terminal success"
  let other := directory / "other.sqlite"
  IO.FS.writeBinFile other (← IO.FS.readBinFile (directory / "ledger.sqlite"))
  discard <| SQLiteHistory.query sqlite other
    "UPDATE hydra_reserved_evidenced_lineage SET identity = randomblob(32);"
  let unrelated ← NativePublication.SQLite.openJournal sqlite other
  rejected (publish unrelated destination completed) "matching bytes under another ledger identity"
  rejectForeignRead unrelated destination completed
  require (!(← (directory / "receiver").pathExists) && (← (directory / "roots").readDir).isEmpty)
    "retention started before terminal receipt and ledger checks"
  let (otherResult, otherJournal) ← changedDependency sqlite nix nixStore directory completed
  let .error (.userError "source closure differs from the worker receipt") ←
      (publish otherJournal destination otherResult).toBaseIO
    | throw (IO.userError "a changed dependency passed the pre-copy check")
  require (!(← (directory / "receiver").pathExists) &&
      (← (directory / "roots").readDir).all (·.fileName == ".lock"))
    "a rejected closure reached the receiver"
  let (_, _, missing) ← openFixture sqlite nix nixStore directory false
  let .error _ ← (publish journal missing completed).toBaseIO
    | throw (IO.userError "the unavailable source yielded a publication")
  require (← (·.isNone) <$> journal.read completed) "the failed transfer changed the publication history"
  let sql := fun command => SQLiteHistory.query sqlite (directory / "ledger.sqlite") command
  discard <| sql "CREATE TRIGGER interrupt BEFORE INSERT ON hydra_native_publications
    BEGIN SELECT RAISE(ABORT, 'interrupted publication'); END;"
  let .error error ← (publish journal destination completed).toBaseIO
    | throw (IO.userError "the fixture did not stop between retention and publication")
  require (error.toString.contains "interrupted publication") "publication failed before commit"
  discard <| sql "DROP TRIGGER interrupt;"
  let .error (.userError "prepared closure differs from the native result") ←
      (publish otherJournal destination otherResult).toBaseIO
    | throw (IO.userError "prepared recovery ignored a changed dependency")
  require (← (·.isNone) <$> observe journal destination completed) "an uncommitted preparation was exposed"
  -- In a fork of the database, manufacture the missing row using the
  -- genuine prepared reference. Replay checks the row and binding, but
  -- cannot establish that the publisher committed it.
  let fork := directory / "fork.sqlite"
  IO.FS.writeBinFile fork (← IO.FS.readBinFile (directory / "ledger.sqlite"))
  let config := settings directory
  let (registry, _) ← Retention.openLocal nix ⟨nixStore, config.store⟩ config.rootDirectory
    config.destination "/nix/store"
  let some manifest := (← config.rootDirectory.readDir).find? (·.fileName.endsWith ".json")
    | throw (IO.userError "missing prepared binding")
  let key ← IO.ofExcept ((← IO.ofExcept (Json.parse (← IO.FS.readFile manifest.path))).getObjValAs? String "key")
  let some ref ← registry.lookupReference key | throw (IO.userError "missing prepared reference")
  discard <| SQLiteHistory.query sqlite fork s!"INSERT INTO hydra_native_publications
    SELECT request_id, generation, success_reference, X'{Sql.encodeBlob ref}'
    FROM hydra_reserved_evidenced_requests WHERE state = 'succeeded';"
  let copied ← NativePublication.SQLite.openJournal sqlite fork
  require (← publish copied destination completed) "fork did not reproduce an accepted replay"
  require (← (·.isNone) <$> journal.read completed) "fork changed the original journal"
  IO.FS.rename (directory / "source") (directory / "offline")

private def commit (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  -- Recovery must use the retained preparation, even with no source.
  let (completed, journal, destination) ← openFixture sqlite nix nixStore directory false
  require (← (·.isNone) <$> journal.read completed) "expected the original missing link"
  -- This fixture owns the only writer. A successful existence check after
  -- ON CONFLICT DO NOTHING would give no evidence of an insertion.
  discard <| SQLiteHistory.query sqlite (directory / "ledger.sqlite") "
    CREATE TABLE inserted AS SELECT * FROM hydra_native_publications WHERE false;
    CREATE TRIGGER witness AFTER INSERT ON hydra_native_publications BEGIN
      INSERT INTO inserted VALUES (NEW.request_id, NEW.generation, NEW.native_result, NEW.retention_reference);
    END;"
  let .error cause ← (publish journal destination completed).toBaseIO
    | throw (IO.userError "publication returned despite the interrupted SQLite reply")
  require (cause.toString.contains "lost SQLite publication reply")
    "cold preparation recovery did not reach the guarded publication commit"

-- Compare the application-visible assignment and retained closure. Each
-- receipt has already been checked locally against its own store selector.
private def recordResult (directory : System.FilePath) (completed : Completed)
    (table : PublicationEvidence.Table) : IO Unit := do
  let h := completed.handle
  let result := completed.receipt.result
  require (result.targetStore == source directory && table.size == 2 &&
    table[result.path]?.any (fun row => row.references.size == 1 &&
      row.references.all (·.endsWith "-native-leaf"))) "unexpected source or retained manifest"
  let record := Json.mkObj [
    ("request", toJson h.key.request), ("generation", toJson h.key.generation),
    ("operation", toJson h.dispatch.operation), ("claimant", toJson h.dispatch.claimant),
    ("assignment", toJson h.dispatch.assignment), ("derivation", toJson result.derivationPath),
    ("output", toJson result.outputName), ("path", toJson result.path), ("closure", toJson table.toList)]
  IO.FS.writeFile (directory / "comparison.json") record.compress

private def verifyAfterCollection (store : ReservedEvidenceStore UInt64 UInt64 String ByteArray)
    (nixStore : System.FilePath) (config : Config) (journal : Journal) (destination : Destination)
    (completed : Completed) (current : Current destination completed) : IO Unit := do
  -- The same acknowledgment survives actual collection. Neither the
  -- selected artifact nor its single dependency remains registered.
  let paths := current.retained.observation.table.toList.map Prod.fst
  discard <| IO.Process.run { cmd := nixStore.toString, args := #["--store", config.store, "--gc"] }
  let missing ← IO.Process.run {
    cmd := nixStore.toString
    args := #["--store", config.store, "--check-validity", "--print-invalid", "--"] ++ paths.toArray }
  require (((missing.splitOn "\n").filter (!·.isEmpty)).mergeSort == paths.mergeSort)
    "collection left part of the native closure registered"
  require (← publish journal destination completed) "collection changed historical acknowledgment"
  require ((← journal.read completed) == some current.retained.handle.reference)
    "collection changed the recorded receiving reference"
  require (← (·.isNone) <$> observe journal destination completed)
    "historical acknowledgment exposed collected artifacts"
  -- The private store runs the built-in builder locally and synchronously.
  -- Its successful return joined the build before the terminal write.
  let dispatch := completed.handle.dispatch
  let receipt := completed.receipt.encode
  let replay := store.resolve key dispatch.claimant dispatch.assignment
  require ((← store.held) == #[(key, dispatch.assignment)]) "collection released the attempt"
  require (← store.release key dispatch.assignment) "first settlement did not release its slot"
  let .alreadyCommitted ← replay (.succeeded receipt) | throw (IO.userError "settlement erased the result")
  let .conflict ← replay (.succeeded (receipt.push 0)) | throw (IO.userError "changed reference replayed")
  let .conflict ← replay .failed | throw (IO.userError "changed status replayed")
  let .stale ← store.resolve key (dispatch.claimant + 1) dispatch.assignment (.succeeded receipt)
    | throw (IO.userError "wrong claimant replayed the result")
  let .stale ← store.resolve key dispatch.claimant (dispatch.assignment + 1) (.succeeded receipt)
    | throw (IO.userError "wrong stamp replayed the result")
  let .terminal (.succeeded saved) ← store.read key | throw (IO.userError "missing historical result")
  require (saved == receipt && (← store.dispatch key).isNone && (← store.held).isEmpty)
    "retries changed the retained decision or reacquired the physical slot"
  require (!(← store.release key dispatch.assignment)) "a duplicate settlement released capacity"
  require (← publish journal destination completed) "settlement erased historical acknowledgment"
  require (← (·.isNone) <$> observe journal destination completed)
    "replay after settlement exposed collected artifacts"

private def verify (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (completed, journal, destination) ← openFixture sqlite nix nixStore directory false
  let some ref ← journal.read completed | throw (IO.userError "missing committed link after reply loss")
  let sql := fun command => SQLiteHistory.query sqlite (directory / "ledger.sqlite") command
  let witness ← sql s!"
    SELECT count(*) FROM inserted;
    SELECT count(*) FROM inserted WHERE request_id = '{completed.handle.key.request}'
      AND generation = '{completed.handle.key.generation}'
      AND native_result = X'{Sql.encodeBlob completed.receipt.encode}'
      AND retention_reference = X'{Sql.encodeBlob ref}';
    CREATE TRIGGER forbid_retry BEFORE INSERT ON hydra_native_publications BEGIN
      SELECT RAISE(ABORT, 'retry attempted another insertion');
    END;"
  require (witness == "1\n1") "retry lacked the original exact publication insertion"
  require (← publish journal destination completed) "lost publication reply did not recover by replay"
  let some current ← observe journal destination completed
    | throw (IO.userError "cold observation did not recover current retention")
  let root := completed.receipt.result.artifact
  require (current.retained.observation.roots == #[root] && current.retained.observation.table.toList.length == 2)
    "publication did not confirm the exact root and its dependency"
  recordResult directory completed current.retained.observation.table
  -- Neither a root nor a dependency can change NAR identity at the
  -- same path while satisfying the retained receiving observation.
  let some binding := (← (directory / "roots").readDir).find? (·.fileName.endsWith ".json")
    | throw (IO.userError "no retained manifest")
  let text ← IO.FS.readFile binding.path
  let original ← IO.ofExcept (Json.parse text)
  let rows ← IO.ofExcept (original.getObjValAs? (Array Json) "entries")
  require (rows.size == 2) "expected the complete two-row closure"
  for h : i in [:rows.size] do
    let row := rows[i]
    let size ← IO.ofExcept (row.getObjValAs? Nat "narSize")
    let changed := rows.set i (row.setObjVal! "narSize" (toJson (size + 1)))
    try
      IO.FS.writeFile binding.path (original.setObjVal! "entries" (Json.arr changed)).compress
      rejected (Option.isSome <$> observe journal destination completed) "a changed same-path NAR"
      rejected (publish journal destination completed) "changed historical closure metadata"
    finally
      IO.FS.writeFile binding.path text
  let some restored ← observe journal destination completed
    | throw (IO.userError "restoring the manifest did not restore the observation")
  require (restored.retained.handle == current.retained.handle &&
    restored.retained.observation.roots == #[root] &&
    PublicationEvidence.sameMetadata restored.retained.original current.retained.original)
    "replay changed the handle, selected artifact or retained closure"
  discard <| sql "CREATE TABLE saved AS SELECT retention_reference FROM hydra_native_publications;
    UPDATE hydra_native_publications SET retention_reference = CAST(X'20' || retention_reference AS BLOB);"
  rejected (publish journal destination completed) "noncanonical historical reference"
  rejected (Option.isSome <$> observe journal destination completed) "noncanonical current reference"
  discard <| sql "UPDATE hydra_native_publications SET retention_reference = (SELECT retention_reference FROM saved);"
  let some link := (← (directory / "roots").readDir).find? (·.fileName.endsWith ".root-0")
    | throw (IO.userError "no exact publication root was installed")
  IO.FS.removeFile link.path
  let some basename := (System.FilePath.mk root.path).fileName
    | throw (IO.userError "the output path had no Nix basename")
  require (← (directory / "receiver" / "nix" / "store" / basename).pathExists)
    "removing the root unexpectedly removed the artifact bytes"
  require (← (·.isNone) <$> observe journal destination completed)
    "unrooted bytes were exposed as current retention"
  let config := settings directory false
  for (reason, changed) in [
      ("authority", { config with authority := 82 }),
      ("destination", { config with destination := "different" }),
      ("selector", { config with store := s!"local?root={directory / "elsewhere"}" }),
      ("registry", { config with rootDirectory := directory / "other-roots" })] do
    let other ← openDestination nix nixStore "/nix/store" changed
    rejected (publish journal other completed) reason
  let otherNamespace ← openDestination nix nixStore "/other/store" config
  rejected (publish journal otherNamespace completed) "changed store directory"
  let some binding := (← config.rootDirectory.readDir).find? (·.fileName.endsWith ".json")
    | throw (IO.userError "missing binding")
  let saved := directory / "saved-binding"
  IO.FS.rename binding.path saved
  rejected (publish journal destination completed) "missing binding"
  let raw ← IO.FS.readFile saved
  let fields ← IO.ofExcept ((← IO.ofExcept (Json.parse raw)).getObj?)
  IO.FS.writeFile binding.path (Json.obj (fields.insert "rootPaths" (Json.arr #[]))).compress
  rejected (publish journal destination completed) "changed historical roots"
  IO.FS.rename saved binding.path
  discard <| sql "UPDATE hydra_native_publications SET retention_reference = X'FF';"
  rejected (publish journal destination completed) "malformed stored reference"
  discard <| sql "UPDATE hydra_native_publications SET retention_reference = (SELECT retention_reference FROM saved);
    DROP TABLE saved;"
  require (← publish journal destination completed) "the historical publication link was lost"
  -- The indirect link targets /nix/store in the relocated store. Following
  -- that link on the host can report absence even when Nix installed it.
  require (!((← config.rootDirectory.readDir).any (·.fileName == link.fileName)))
    "historical publication replay reinstalled the lost root"
  let store ← ledger sqlite directory
  let next : Key := ⟨key.request + 1, key.generation⟩
  let call ← proposal directory
  store.reserve next
  let .reservationRefused ← store.grant next call.operation call.request
    | throw (IO.userError "the second grant consumed the unsettled first slot")
  verifyAfterCollection store nixStore config journal destination completed current
  let .grant (.recorded (.granted assignment)) ← store.grant next call.operation call.request
    | throw (IO.userError "the refused grant did not advance after exact settlement")
  require (!(← store.release key completed.handle.dispatch.assignment)) "repeat settlement released a second slot"
  require ((← store.held) == #[(next, assignment)]) "the wrong grant holds the reused slot"
  let (_, _, _) ← openFixture sqlite nix nixStore directory
  IO.println "Native publication reopens the exact first success and withholds its path after root loss."

private def fails (action : IO α) (message : String) : IO Unit := do
  if let .ok _ ← action.toBaseIO then throw (IO.userError message)

private def fenced (action : IO α) : IO Unit := do
  let .error error ← action.toBaseIO | throw (IO.userError "cached client passed a closed writer gate")
  require (error.toString.contains "Hydra writer incarnation is closed or stale")
    s!"operation failed outside the writer gate: {error}"

private def pgScope := "native-publication"
private def primary : Promotion.Route := ⟨"writer", 0⟩

private def pgTest (mode : String) (psql nix nixStore directory : System.FilePath) : IO Unit := do
  let some database ← IO.getEnv "PGDATABASE" | throw (IO.userError "expected PGDATABASE")
  let admin : Postgres.Gate.Connection := ⟨psql, database⟩
  let client : IO.Process.SpawnArgs := { cmd := psql.toString }
  let scope := RecoveryPostgres.LaunchAuthority.routed pgScope (pure (some (primary, client)))
  let sql := fun command => Hydra.Sql.Postgres.transactionOn client command false
  let call ← proposal directory
  if mode == "pg-seed" then
    require (← Postgres.Gate.provision admin pgScope primary "") "could not provision the writer"
    -- A status-only success under the identical key has no receipt.
    let plain ← ReservedPostgres.openStore psql "native" 1
    plain.reserve key
    let .grant (.recorded (.granted assignment)) ← plain.grant key call.operation call.request
      | throw (IO.userError "missing scalar grant")
    let .committed ← plain.resolve key call.request.claimant assignment .succeeded
      | throw (IO.userError "missing scalar success")
  let (pool, pub) ← Postgres.Evidence.openPool scope "native" 1
  let store := pool.store
  if mode == "pg-seed" then
    let .unknown ← store.read key | throw (IO.userError "status-only success supplied evidence")
    seedWith store nix nixStore directory (pure ())
    return
  let (.terminal .succeeded, some completed) ← readCompleted store call
    | throw (IO.userError "lost exact native success")
  let receipt := completed.receipt.encode
  require (receipt == (← IO.FS.readBinFile (directory / "original-receipt"))) "native result changed"
  let destination ← openDestination nix nixStore "/nix/store" (settings directory)
  let journal ← NativePublication.Postgres.openJournal pub destination
  let assignment := completed.handle.dispatch.assignment
  let resolve := store.resolve key call.request.claimant assignment
  match mode with
  | "pg-prepare" =>
    let .alreadyCommitted ← resolve (.succeeded receipt) | throw (IO.userError "lost completion replay")
    let .conflict ← resolve (.succeeded (receipt.push 0)) | throw (IO.userError "changed receipt replayed")
    let .stale ← store.resolve key 8 assignment (.succeeded receipt) | throw (IO.userError "wrong claimant")
    let .stale ← store.resolve key 9 (assignment + 1) (.succeeded receipt) | throw (IO.userError "wrong stamp")
    fails (Postgres.Evidence.openPool (.fixedTransaction (Hydra.Sql.Postgres.transactionOn client)) "native" 1) "fixed client adopted a routed pool"
    fails (Postgres.Evidence.openManagedPool scope "native" 1) "managed journal adopted a standalone pool"
    fails (Postgres.Evidence.openPool scope "native" 2) "quota changed across reopen"
    let other ← openDestination nix nixStore "/nix/store" { settings directory with authority := 82 }
    fails (NativePublication.Postgres.openJournal pub other) "changed destination policy reopened"
    rejected (publish journal other completed) "changed destination policy"
    discard <| sql "CREATE TABLE hydra_reserved_evidenced.saved AS SELECT lineage FROM hydra_reserved_evidenced.slot_pool;
      UPDATE hydra_reserved_evidenced.slot_pool SET lineage = gen_random_uuid();"
    fails (store.read key) "stale completion handle read another history"
    rejected (publish journal destination completed) "stale publication handle"
    let (_, otherPub) ← Postgres.Evidence.openPool scope "native" 1
    let foreignJournal ← NativePublication.Postgres.openJournal otherPub destination
    rejected (publish foreignJournal destination completed) "matching bytes under another ledger identity"
    rejectForeignRead foreignJournal destination completed
    discard <| sql "UPDATE hydra_reserved_evidenced.slot_pool SET lineage = (SELECT lineage FROM hydra_reserved_evidenced.saved);
      UPDATE hydra_reserved_evidenced.recoverable_requests SET success_reference = 'changed';"
    rejected (publish journal destination completed) "changed terminal receipt"
    require (!(← (directory / "receiver").pathExists) && (← (directory / "roots").readDir).isEmpty)
      "retention began before authority checks"
    discard <| sql s!"UPDATE hydra_reserved_evidenced.recoverable_requests
      SET success_reference = decode('{Sql.encodeBlob receipt}', 'hex');
      CREATE FUNCTION hydra_reserved_evidenced.interrupt() RETURNS trigger LANGUAGE plpgsql AS $$
      BEGIN RAISE EXCEPTION 'interrupted publication'; END $$;
      CREATE TRIGGER interrupt BEFORE INSERT ON hydra_reserved_evidenced.publications
        FOR EACH ROW EXECUTE FUNCTION hydra_reserved_evidenced.interrupt();"
    let .error error ← (publish journal destination completed).toBaseIO
      | throw (IO.userError "expected publication commit failure")
    require (error.toString.contains "interrupted publication") "transfer failed before publication commit"
    discard <| sql "DROP TRIGGER interrupt ON hydra_reserved_evidenced.publications"
    require (← (·.isNone) <$> observe journal destination completed) "preparation implied publication"
    IO.FS.rename (directory / "source") (directory / "offline")
  | "pg-commit" =>
    require (← publish journal destination completed) "could not commit from the retained preparation"
    -- Lose the successful operator reply before the next process opens.
  | "pg-verify" =>
    require (← publish journal destination completed) "lost exact publication replay"
    let some current ← observe journal destination completed | throw (IO.userError "lost live publication")
    require (current.retained.observation.roots == #[completed.receipt.result.artifact] &&
      current.retained.observation.table.toList.length == 2) "wrong retained closure"
    recordResult directory completed current.retained.observation.table
    let some link := (← (directory / "roots").readDir).find? (·.fileName.endsWith ".root-0")
      | throw (IO.userError "missing publication root")
    IO.FS.removeFile link.path
    require (← (·.isNone) <$> observe journal destination completed) "missing root still available"
    require (← publish journal destination completed) "root loss erased publication history"
    require (!(← (directory / "roots").readDir).any (·.fileName == link.fileName)) "replay recreated lost root"
    require ((← store.held) == #[(key, assignment)]) "publication released physical capacity"
    verifyAfterCollection store nixStore (settings directory) journal destination completed current
    -- A partial restore must not let an opener rebind retained history.
    discard <| sql "CREATE TABLE hydra_reserved_evidenced.policy_copy AS
      TABLE hydra_reserved_evidenced.publication_policy;
      DELETE FROM hydra_reserved_evidenced.publication_policy"
    fails (NativePublication.Postgres.openJournal pub destination) "replaced a missing publication policy"
    discard <| sql "INSERT INTO hydra_reserved_evidenced.publication_policy
      TABLE hydra_reserved_evidenced.policy_copy"
    -- Missing relations must never be silently replaced with empty
    -- history. Older pools with neither journal table still serve receipts.
    let other ← openDestination nix nixStore "/nix/store" { settings directory with authority := 82 }
    discard <| sql "ALTER TABLE hydra_reserved_evidenced.publications RENAME TO lost_links"
    fails (NativePublication.Postgres.openJournal pub destination) "recreated missing links"
    discard <| sql "ALTER TABLE hydra_reserved_evidenced.publication_policy RENAME TO lost_policy"
    let (reopened, reopenedPub) ← Postgres.Evidence.openPool scope "native" 1
    let .terminal (.succeeded original) ← reopened.store.read key
      | throw (IO.userError "missing publication metadata hid completion")
    require (original == receipt) "changed completion while reopening without publication"
    fails (NativePublication.Postgres.openJournal reopenedPub other) "rebound a missing journal"
    discard <| sql "ALTER TABLE hydra_reserved_evidenced.lost_links RENAME TO publications"
    fails (NativePublication.Postgres.openJournal reopenedPub destination) "replaced missing policy table"
    discard <| sql "ALTER TABLE hydra_reserved_evidenced.lost_policy RENAME TO publication_policy;
      ALTER TABLE hydra_reserved_evidenced.slot_grants RENAME TO lost_holds"
    fails (Postgres.Evidence.openPool scope "native" 1) "recreated missing capacity history"
    discard <| sql "ALTER TABLE hydra_reserved_evidenced.lost_holds RENAME TO slot_grants"
    require (← publish journal destination completed) "lost restored journal"
    let request : Promotion.Request := ⟨"close", pgScope, primary, ⟨"next", 1⟩, ⟨"publication", 0⟩⟩
    let some _ ← Postgres.Gate.close admin request "" | throw (IO.userError "failed to close writer")
    fenced (journal.read completed)
    fenced (store.release key assignment)
    fenced (resolve (.succeeded receipt))
    discard <| sql "DELETE FROM hydra_reserved_evidenced.slot_pool"
    fails (Postgres.Evidence.openPool (.fixedTransaction (Hydra.Sql.Postgres.transactionOn client)) "new" 2) "relabelled retained grants"
    IO.println "PostgreSQL native publication preserved the exact success and detected root loss and fencing."
  | _ => throw (IO.userError "unexpected PostgreSQL publication fixture mode")

def main : List String → IO Unit
  | [mode, client, nix, nixStore, directory] => do
    let directory ← IO.FS.realPath directory
    if mode == "seed" || mode == "pg-seed" then instantiate nix directory
    match mode with
    | "seed" => seed client nix nixStore directory
    | "prepare" => prepare client nix nixStore directory
    | "commit" => commit client nix nixStore directory
    | "verify" => verify client nix nixStore directory
    | _ => pgTest mode client nix nixStore directory
  | _ => throw (IO.userError "expected MODE SQL_CLIENT NIX NIX_STORE DIRECTORY")
