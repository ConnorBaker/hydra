import HydraCompletionSQLite.Evidence
import HydraCompletionSQLite.History
import HydraDeliveryNix.RetainedPublication.Nix

open Hydra.Completion
open Hydra.Controller.RetainedPublication

private abbrev Work := GrantRecovery.Dispatch UInt64 UInt64 String
private abbrev FixtureRetention := Retention Work ByteArray ByteArray ByteArray

private def key : Key := ⟨12, 3⟩
private def artifact : ByteArray := ByteArray.mk #[0, 255, 63, 128]

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def referenceFor (key : Key) (work : Work) : ByteArray :=
  s!"{key.request}/{key.generation}/{work.operation}/{work.claimant}/{work.assignment}/{work.descriptor}".toUTF8

private def openRetention (sqlite database : System.FilePath) : IO FixtureRetention := do
  let database ← SQLiteHistory.initializeStore sqlite database "
    CREATE TABLE IF NOT EXISTS preparations (reference BLOB PRIMARY KEY, publication BLOB NOT NULL);"
  let literal := fun (value : ByteArray) => s!"X'{Sql.encodeBlob value}'"
  let observe := fun reference => do
    let row ← SQLiteHistory.query sqlite database s!"
      SELECT COALESCE((SELECT lower(hex(publication)) FROM preparations
        WHERE reference = {literal reference}), 'missing');"
    if row == "missing" then return none
    let some publication := Sql.decodeBlob row | throw (IO.userError "invalid fixture publication")
    return some publication
  return {
    observe
    prepared := fun key work => do
      let reference := referenceFor key work
      return (← observe reference).map fun _ => reference
    prepare := fun key work publication => do
      let reference := referenceFor key work
      let disposition ← SQLiteHistory.query sqlite database s!"
        BEGIN IMMEDIATE;
        INSERT OR IGNORE INTO preparations VALUES ({literal reference}, {literal publication});
        SELECT publication IS {literal publication} FROM preparations WHERE reference = {literal reference};
        COMMIT;"
      require (disposition = "1") "conflicting fixture preparation"
      return reference
  }

private def record (sqlite database : System.FilePath) : IO Unit := do
  let completion ← SQLiteEvidence.openStore sqlite database
  let retention ← openRetention sqlite (database.withExtension "retention.sqlite")
  completion.reserve key
  require ((← completion.grant key 8 ⟨7, none, "selected path"⟩) = .recorded (.granted 0))
    "original assignment refused"
  let uncertain := { retention with prepare := fun key work publication => do
    let _ ← retention.prepare key work publication
    throw (IO.userError "preparation reply lost after commit") }
  let observed ← run completion uncertain key (fun _ _ => pure (some artifact))
  let .workFailed _ (.userError "preparation reply lost after commit") := observed.result
    | throw (IO.userError "preparation should be uncertain")
  require ((← completion.read key) = .pending) "completion resolved before confirmed preparation"

private def recover (sqlite database : System.FilePath) : IO Unit := do
  let completion ← SQLiteEvidence.openStore sqlite database
  let retention ← openRetention sqlite (database.withExtension "retention.sqlite")
  let some dispatch ← completion.dispatch key | throw (IO.userError "expected original assignment")
  let reference := referenceFor key dispatch
  let noWork := fun (_ : Key) (_ : Work) =>
    (throw (IO.userError "durable preparation repeated work") : IO (Option ByteArray))
  let unavailable : FixtureRetention := { retention with observe := fun _ => pure none }
  let checked ← run completion unavailable key noWork
  let .rejectedEvidence _ rejected := checked.result
    | throw (IO.userError "unconfirmed retention reached resolution or repeated work")
  require (rejected = reference ∧ (← completion.read key) = .pending)
    "unconfirmed reference changed the pending decision"

  let uncertain := { completion with resolve := fun key claimant assignment decision => do
    require ((← completion.resolve key claimant assignment decision) = .committed)
      "guard refused the retained reference"
    throw (IO.userError "resolution reply lost after commit") }
  let attempted ← run uncertain retention key noWork
  let ⟨.resolutionAttempted _ submitted (.error (.userError "resolution reply lost after commit")), decision⟩ :=
    attempted | throw (IO.userError "resolution should be uncertain")
  require (submitted = reference ∧ decision = .succeeded reference)
    "runner changed the retained reference at resolution"

private def verifyReplacement (completion : EvidenceStore UInt64 UInt64 String ByteArray)
    (retention : FixtureRetention) : IO Unit := do
  let key : Key := ⟨13, 0⟩
  completion.reserve key
  require ((← completion.grant key 8 ⟨7, none, "original"⟩) = .recorded (.granted 0))
    "original assignment refused"
  let superseded := { completion with resolve := fun key claimant assignment decision => do
    require ((← completion.grant key 9 ⟨8, some assignment, "replacement"⟩) = .recorded (.granted 1))
      "replacement did not acquire pending generation"
    completion.resolve key claimant assignment decision }
  let attempted ← run superseded retention key (fun _ _ => pure (some artifact))
  let .resolutionAttempted old reference (.ok .stale) := attempted.result
    | throw (IO.userError "the superseded publication unexpectedly resolved")
  require (reference = referenceFor key old ∧ (← retention.observe reference) = some artifact)
    "a superseded resolution lost its preparation"
  let some current ← completion.dispatch key | throw (IO.userError "replacement dispatch was lost")
  require (current.operation = 9 ∧ (← retention.prepared key current).isNone)
    "the replacement inherited an incompatible preparation"

private def verify (sqlite database : System.FilePath) : IO Unit := do
  let completion ← SQLiteEvidence.openStore sqlite database
  let retention ← openRetention sqlite (database.withExtension "retention.sqlite")
  let expected := referenceFor key ⟨8, 7, 0, "selected path"⟩
  let ⟨.terminal (.succeeded reference), .ok (some current)⟩ ← read completion retention key
    | throw (IO.userError "success could not recover its current retention")
  require (reference = expected ∧ current = artifact) "recovery changed the original reference or publication"
  let unavailable : FixtureRetention := { retention with observe := fun _ => pure none }
  let ⟨.terminal (.succeeded historical), .ok none⟩ ← read completion unavailable key
    | throw (IO.userError "the current retention check was confused with historical success")
  require (historical = expected) "a missing observation erased historical success"
  let broken : FixtureRetention :=
    { retention with observe := fun _ => throw (IO.userError "retention reader disconnected") }
  let ⟨.terminal (.succeeded historical), .error (.userError "retention reader disconnected")⟩ ←
    read completion broken key | throw (IO.userError "a retention error hid historical success")
  require (historical = expected) "a retention error changed the historical reference"
  let resumed ← run completion retention key (fun _ _ => throw (IO.userError "settled work redispatched"))
  let .noDispatch := resumed.result | throw (IO.userError "settled generation did not stop on replay")
  verifyReplacement completion retention
  IO.println "Retained publication preserves exact references across replay and supersession."

private def live (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let directory ← IO.FS.realPath directory
  let client : Hydra.Store.Nix.Client := ⟨nixStore, s!"local?root={directory / "store-root"}"⟩
  let scope : Hydra.Store.PublicationEvidence.Scope := ⟨"private-nix", "transfer", "/nix/store"⟩
  let invoke := fun args => IO.Process.run {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ args
  }
  let input := directory / "fixture-output"
  IO.FS.writeFile input "verified publication closure"
  let path := (← invoke #["store", "add-file", input.toString]).trimAscii.toString
  let metadata ← invoke #["path-info", "--json", "--json-format", "2", "--", path]
  let table ← IO.ofExcept (Hydra.Store.PublicationEvidence.readMetadata scope.storeDir metadata)
  let some root := Hydra.Store.PublicationEvidence.resolve table path
    | throw (IO.userError "private store did not report the added path")
  let publication ← Hydra.Store.PublicationEvidence.capture nix client scope #[root] (some table)
  let (registry, _) ← Hydra.Store.Retention.openLocal nix client (directory / "roots")
    scope.destination scope.storeDir
  let completion ← SQLiteEvidence.openStore sqlite (directory / "completion.sqlite")
  completion.reserve key
  require ((← completion.grant key 8 ⟨7, none, "selected output"⟩) = .recorded (.granted 0))
    "the live assignment was refused"
  let retainer := nixRetention registry 52 (pure "confirmed-before-completion")
  let uncertain := { retainer with prepare := fun key dispatch publication => do
    let _ ← retainer.prepare key dispatch publication
    throw (IO.userError "live preparation reply lost") }
  let attempted ← run completion uncertain key (fun _ _ => pure (some publication))
  let .workFailed _ (.userError "live preparation reply lost") := attempted.result
    | throw (IO.userError "the live preparation did not survive a lost reply")
  let (reopened, _) ← Hydra.Store.Retention.openLocal nix client (directory / "roots")
    scope.destination scope.storeDir
  let completion ← SQLiteEvidence.openStore sqlite (directory / "completion.sqlite")
  let recovered ← run completion (nixRetention reopened 52 (pure "confirmed-after-replay")) key
    (fun _ _ => throw (IO.userError "live preparation repeated the publication"))
  let .resolutionAttempted _ prepared (.ok .committed) := recovered.result
    | throw (IO.userError "the recovered preparation did not commit")
  let ⟨.terminal (.succeeded recorded), .ok (some receipt)⟩ ←
    read completion (nixRetention reopened 52 (pure "confirmed-after-reopen")) key
    | throw (IO.userError "the reopened completion did not observe the Nix root")
  require (recorded = prepared ∧ receipt.handle.reference = recorded ∧
    receipt.observation.roots = #[root] ∧ receipt.observation.scope.observation = "confirmed-after-reopen")
    "the reopened completion changed the recorded reference or exact live observation"
  IO.println "Retained publication reopens its SQLite decision and verified private Nix root."

def main : List String → IO Unit
  | ["record", sqlite, database] => record sqlite database
  | ["recover", sqlite, database] => recover sqlite database
  | ["verify", sqlite, database] => verify sqlite database
  | ["nix", sqlite, nix, nixStore, directory] => live sqlite nix nixStore directory
  | _ => throw (IO.userError "expected record|recover|verify SQLITE DATABASE or nix SQLITE NIX NIX-STORE DIRECTORY")
