import Hydra.Completion.ReservedSQLite
import Hydra.Completion.SQLiteHistory
import Hydra.Controller.NativePublication.SQLite
import Hydra.Store.Realization

open Lean Hydra.Agent Hydra.Completion Hydra.Controller Hydra.Store
open Hydra.Controller.NativePublication

private def key : Key := ⟨40, 2⟩
private def derivation := "/nix/store/fixture.drv"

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

private def source (directory : System.FilePath) : String :=
  s!"local?root={directory / "source"}"

private def settings (directory : System.FilePath) (available := true) : Config :=
  ⟨if available then source directory else s!"local?root={directory / "missing"}",
    "receiver", s!"local?root={directory / "receiver"}", directory / "roots", 81⟩

private def proposal (directory : System.FilePath) :
    IO (Hydra.GrantProposal.Call UInt64 UInt64 String) := do
  let launch : LaunchDescriptor.Expected :=
    ⟨"fixture", derivation, "out", none, some "/nix/store", some "evaluator", some (source directory)⟩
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

private def seed (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let root ← IO.Process.run {
    cmd := nix.toString
    args := #["--store", source directory, "eval", "--raw", "--expr",
      "let leaf = builtins.toFile \"native-leaf\" \"child\"; in builtins.toFile \"native-root\" \"reference ${leaf}\""] }
  let document : Hydra.Evaluator.DerivationJson.Document :=
    ⟨#[("fixture.drv", ⟨"fixture-system", #[("out", .deferred)], #[], #[]⟩)]⟩
  let report := (toJson #[Json.mkObj [
    ("drvPath", toJson derivation), ("outputs", Json.mkObj [("out", toJson root)])]]).compress
  let bundle ← IO.ofExcept (Realization.observeBuild ⟨nixStore, source directory⟩ "/nix/store"
    document derivation report)
  let store ← ledger sqlite directory
  let call ← proposal directory
  store.reserve key
  let .grant (.recorded (.granted assignment)) ← store.grant key call.operation call.request
    | throw (IO.userError "the native grant was refused")
  let (_, early) ← readCompleted store call
  require early.isNone "a pending grant became completed"
  let handle : NativeResult.Dispatch :=
    ⟨key, ⟨call.operation, call.request.claimant, assignment, call.request.descriptor⟩⟩
  let some receipt ← NativeResult.capture nix handle ⟨derivation, "out", root⟩ bundle
    | throw (IO.userError "Nix did not supply the exact native receipt")
  IO.FS.writeBinFile (directory / "original-receipt") receipt.encode
  -- No other writer runs in this fixture. Retain a stale copy with the
  -- same identity and grant but without the terminal receipt.
  IO.FS.writeBinFile (directory / "pending.sqlite") (← IO.FS.readBinFile (directory / "ledger.sqlite"))
  let uncertain := (do
    let .committed ← store.resolve key call.request.claimant assignment (.succeeded receipt.encode)
      | throw (IO.userError "native completion refused")
    throw (IO.userError "native success reply lost") : IO Unit)
  let .error (.userError "native success reply lost") ← uncertain.toBaseIO
    | throw (IO.userError "expected the worker's lost outcome reply")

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
  require (!(← (directory / "receiver").pathExists) && (← (directory / "roots").readDir).isEmpty)
    "retention started before terminal receipt and ledger checks"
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
  require (← (·.isNone) <$> observe journal destination completed) "an uncommitted preparation was exposed"

private def commit (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  -- Recovery must use the retained preparation, even with no source.
  let (completed, journal, destination) ← openFixture sqlite nix nixStore directory false
  let lost := (do
    require (← publish journal destination completed) "the exact publication link did not commit"
    throw (IO.userError "publication reply lost after commit") : IO Unit)
  let .error (.userError "publication reply lost after commit") ← lost.toBaseIO
    | throw (IO.userError "cold preparation recovery did not reach the guarded publication commit")

private def verify (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (completed, journal, destination) ← openFixture sqlite nix nixStore directory false
  let some current ← observe journal destination completed
    | throw (IO.userError "cold observation did not recover current retention")
  let root := completed.receipt.result.artifact
  require (current.retained.observation.roots == #[root] && current.retained.observation.table.toList.length == 2)
    "publication did not confirm the exact root and its dependency"
  let sql := fun command => SQLiteHistory.query sqlite (directory / "ledger.sqlite") command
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
  -- This fixture issued no physical launch. It can settle the first grant
  -- independently of both historical success and current retention.
  let store ← ledger sqlite directory
  let next : Key := ⟨key.request + 1, key.generation⟩
  let call ← proposal directory
  store.reserve next
  let .reservationRefused ← store.grant next call.operation call.request
    | throw (IO.userError "the second grant consumed the unsettled first slot")
  require (← store.release key completed.handle.dispatch.assignment) "first settlement did not release its slot"
  let .grant (.recorded (.granted assignment)) ← store.grant next call.operation call.request
    | throw (IO.userError "the refused grant did not advance after exact settlement")
  require (!(← store.release key completed.handle.dispatch.assignment)) "repeat settlement released a second slot"
  require ((← store.held) == #[(next, assignment)]) "the wrong grant holds the reused slot"
  let (_, _, _) ← openFixture sqlite nix nixStore directory
  IO.println "Native publication reopens the exact first success and withholds its path after root loss."

def main : List String → IO Unit
  | [mode, sqlite, nix, nixStore, directory] => do
    let directory ← IO.FS.realPath directory
    match mode with
    | "seed" => seed sqlite nix nixStore directory
    | "prepare" => prepare sqlite nix nixStore directory
    | "commit" => commit sqlite nix nixStore directory
    | "verify" => verify sqlite nix nixStore directory
    | _ => throw (IO.userError "expected seed, prepare, commit, or verify")
  | _ => throw (IO.userError "expected MODE SQLITE NIX NIX_STORE DIRECTORY")
