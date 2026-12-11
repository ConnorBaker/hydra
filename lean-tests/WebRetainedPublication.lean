import Hydra.Web.Jobsets.Publication
import Hydra.Web.Jobsets.Remote
import Hydra.Web.Jobsets.SQLiteMode
import Hydra.Web.Http
import Hydra.Controller.SQLiteJobsetRunRegistry
import Hydra.Controller.SQLiteRealizationRegistration
import Hydra.Controller.SharedRealization
import Hydra.Completion.SQLite

open Lean Hydra.Completion Hydra.Controller Hydra.Store Hydra.Web.Jobsets

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def key : Key := ⟨0, 0⟩
private def last : UInt64 := UInt64.ofNatLT (UInt64.size - 1) (by decide)

private def jobset : Jobset := {
  project := "fixture"
  name := "publication"
  source := "fixture"
  selections := #[⟨["job"], "out"⟩]
}

private def admissionFor (path : String) : Admission :=
  ⟨⟨1, "fixture", #[]⟩, ⟨["job"], "out"⟩, ⟨"/nix/store/fixture.drv", #[("out", some path)]⟩⟩

private def openFixture (sqlite nix nixStore directory : System.FilePath) : IO (Tools × Publication.Config) := do
  let database := directory / "gateway.sqlite"
  let tools : Tools := ⟨nix.toString, nix, nixStore, s!"local?root={directory / "worker-store"}", "/nix/store"⟩
  let destination : Publication.Config ← IO.ofExcept (fromJson? (Json.mkObj [
    ("destination", toJson "publication"), ("store", toJson s!"local?root={directory / "publication-store"}"),
    ("rootDirectory", toJson (directory / "roots")), ("authority", toJson (17 : Nat))]))
  let _ ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let _ ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last
  let _ ← SQLite.openGuardedStore sqlite database
  return (tools, destination)

private def openGateway (sqlite nix nixStore directory : System.FilePath) : IO (Tools × Publication.Gateway) := do
  let (tools, destination) ← openFixture sqlite nix nixStore directory
  let database := directory / "gateway.sqlite"
  let gateway ← Publication.openGateway sqlite database tools destination
  SQLiteMode.bind sqlite database (.retained gateway.binding)
  return (tools, gateway)

private def checkedBuild (tools : Tools) (path : String) : IO Realization.Bundle := do
  let document : Hydra.Evaluator.DerivationJson.Document := ⟨#[
    ("fixture.drv", ⟨"fixture", #[("out", .deferred)], #[], #[]⟩)]⟩
  let report := toJson #[Json.mkObj [("drvPath", toJson (admissionFor path).job.drvPath),
    ("outputs", Json.mkObj [("out", toJson path)])]]
  IO.ofExcept (Realization.observeBuild ⟨tools.nixStore, tools.store⟩ tools.storeDir document
    (admissionFor path).job.drvPath report.compress)

private def addArtifact (tools : Tools) (expression : String) : IO String :=
  IO.Process.run {
    cmd := tools.nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", tools.store,
      "eval", "--raw", "--expr", expression] }

private def addFixture (tools : Tools) (directory : System.FilePath) :
    IO (String × Runtime) := do
  let root ← addArtifact tools ("let leaf = builtins.toFile \"leaf\" \"contents\"; " ++
    "in builtins.toFile \"root\" \"reference ${leaf}\"")
  IO.FS.writeFile (directory / "root-path") root
  let bundle ← checkedBuild tools root
  let runtime := { tools.runtime with dispatch := fun _ => pure (.ok bundle) }
  return (root, runtime)

private def record (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (tools, gateway) ← openGateway sqlite nix nixStore directory
  let (root, runtime) ← addFixture tools directory
  let admission := admissionFor root
  let .error (.unconfirmed _) ← runtime.observeBundle (admissionFor (root ++ "-different"))
    | throw (IO.userError "a mismatched accepted output was treated as verified work")
  let some _ ← gateway.acquire key admission | throw (IO.userError "fresh grant was refused")
  require (← (·.isNone) <$> gateway.acquire key admission) "exact replay issued a second launch"
  require (← (·.isNone) <$> gateway.resume key admission) "unprepared work should remain pending"
  let (.pending, none) ← gateway.read key
    | throw (IO.userError "worker registration alone recorded destination success")
  let .ok accepted ← runtime.observeBundle admission
    | throw (IO.userError "expected exact named realization")
  if let some cause ← gateway.complete key admission accepted then throw (IO.userError cause)

private def removeRoot (directory : System.FilePath) (root : String) : IO Unit := do
  let some link := (← (directory / "roots").readDir).find? (·.fileName.endsWith ".root-0")
    | throw (IO.userError "publication installed no persistent root")
  IO.FS.removeFile link.path
  let some basename := (System.FilePath.mk root).fileName
    | throw (IO.userError "publication returned no store basename")
  let privateStore := directory / "publication-store" / "nix" / "store"
  let artifact ← IO.FS.readBinFile (privateStore / basename)
  require (!artifact.isEmpty) "removing a root should leave the artifact bytes present in this fixture"

private def reopen (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (_, gateway) ← openGateway sqlite nix nixStore directory
  let expected ← IO.FS.readFile (directory / "root-path")
  let (.terminal .succeeded, some (current, some root)) ← gateway.read key
    | throw (IO.userError "cold read missed the retained publication")
  require (root == expected && current.retained && current.destination == "publication")
    "cold read did not return the exact destination artifact"
  require (← (·.isNone) <$> gateway.acquire key (admissionFor expected)) "cold read reissued a launch"
  let .error _ ← (SQLiteMode.bind sqlite (directory / "gateway.sqlite") .ordinary).toBaseIO
    | throw (IO.userError "opening another completion policy could forget accepted generations")
  let .error _ ← (SQLiteMode.bind sqlite (directory / "gateway.sqlite") (.retained "changed".toUTF8)).toBaseIO
    | throw (IO.userError "opening another destination could hide the accepted reference")
  removeRoot directory root
  let (.terminal .succeeded, some (current, none)) ← gateway.read key
    | throw (IO.userError "losing a root should only change the current observation")
  require (!current.retained && current.destination == "publication")
    "historical success implied current retention or changed destination"
  IO.println "Web publication requires destination retention, reopens exact success, and keeps history after root loss."

private abbrev EvidencedPool := SharedRealization.Pool
  (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)

private def openReserved (sqlite nix nixStore directory : System.FilePath) :
    IO (Tools × Publication.Destination × EvidencedPool) := do
  let (tools, config) ← openFixture sqlite nix nixStore directory
  let database := directory / "gateway.sqlite"
  let destination ← Publication.openDestination tools config
  SQLiteMode.bind sqlite database (.reservedRetained destination.binding)
  let pool ← SharedRealization.openEvidenceSQLite sqlite database "realization" 1
  return (tools, destination, pool)

private def other : Key := ⟨43, 0⟩

private def registerWork (sqlite database : System.FilePath) (admission : Admission) : IO Unit := do
  let registrations ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let service ← openDurable #[jobset] registrations
    ⟨fun _ _ _ => throw (IO.userError "this observation fixture has no evaluator")⟩
    (fun _ => pure { profile := "fixture", journalSource := .empty })
  let .accepted run false ← service.register (jobset.project, jobset.name) "fixture-trigger" false
    | throw (IO.userError "fixture trigger registration failed")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last
  let evidence := (Json.mkObj [("derivationPath", toJson admission.job.drvPath),
    ("outputs", toJson admission.job.outputs)]).compress.toUTF8
  let .registered registered ← intents.ensure ⟨⟨run.attempt, ["job"], "out"⟩, 0, evidence⟩
    | throw (IO.userError "fixture realization registration failed")
  require (registered == key) "fixture resolved a different generation"

private def recordReserved (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory
  let (root, runtime) ← addFixture tools directory
  let admission := admissionFor root
  let expected := Publication.describe tools.store 0 admission
  let description := expected.encode
  let original := (Json.mkObj [
    ("derivationPath", toJson admission.job.drvPath), ("origin", toJson tools.store),
    ("ordinal", toJson (0 : Nat)), ("name", toJson admission.selection.name),
    ("output", toJson admission.selection.output), ("reportedPath", toJson (some root))]).compress
  require (description == original) "the typed gate changed the retained descriptor's format"
  registerWork sqlite (directory / "gateway.sqlite") admission
  let .acquired lease ← pool.acquire key description
    | throw (IO.userError "fresh guarded launch was denied")
  let otherRoot ← addArtifact tools "builtins.toFile \"elsewhere\" \"different build\""
  let otherAdmission := admissionFor otherRoot
  let otherBundle ← checkedBuild tools otherRoot
  let .ok unrelated ← ({ runtime with dispatch := fun _ => pure (.ok otherBundle) }).observeBundle otherAdmission
    | throw (IO.userError "expected an independently checked different realization")
  let .error _ ← (destination.propose lease tools.store 0 otherAdmission unrelated).toBaseIO
    | throw (IO.userError "a different realization was allowed to prepare the retained grant")
  let some otherName := (System.FilePath.mk otherRoot).fileName
    | throw (IO.userError "the unrelated build lacks a store basename")
  require (!(← (directory / "publication-store" / "nix" / "store" / otherName).pathExists))
    "the mismatched proposal already copied an unrelated object"
  require (!(← destination.recover pool key expected))
    "a claimed permit without a prepared result settled the attempt"
  let .ok accepted ← runtime.observeBundle admission
    | throw (IO.userError "expected the issued attempt's exact named realization")
  let some (.succeeded _) ← destination.propose lease tools.store 0 admission accepted
    | throw (IO.userError "the returned result did not prepare verified retention")
  let .pending ← pool.read key | throw (IO.userError "preparation implicitly wrote terminal history")
  let .full ← pool.acquire other "another request"
    | throw (IO.userError "preparing retention released the original slot")

private def checkHttp (curl : System.FilePath) (url : String) (path : Option String) : IO Unit := do
  let raw ← IO.Process.run {
    cmd := curl.toString
    args := #["--noproxy", "*", "--fail", "--silent", "--show-error", "--max-time", "10", url] }
  let build ← IO.ofExcept do
    let payload ← Json.parse raw
    let detail ← payload.getObjVal? "jobset"
    let latest ← detail.getObjVal? "latest"
    let #[build] ← latest.getObjValAs? (Array Json) "builds" | throw "expected one HTTP build"
    return build
  let status ← IO.ofExcept (build.getObjValAs? String "status")
  let actualPath ← IO.ofExcept (build.getObjValAs? (Option String) "outputPath")
  let publication ← IO.ofExcept (build.getObjVal? "publication")
  let destination ← IO.ofExcept (publication.getObjValAs? String "destination")
  let retained ← IO.ofExcept (publication.getObjValAs? Bool "retained")
  require (status == "succeeded" && actualPath == path && retained == path.isSome && destination == "publication")
    "HTTP output disagreed with historical success or the current publication"

private def reopenReserved (sqlite nix nixStore directory curl : System.FilePath) : IO Unit := do
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory
  let expected := Publication.describe tools.store 0 (admissionFor (← IO.FS.readFile (directory / "root-path")))
  let description := expected.encode
  let .alreadyAccounted ← pool.acquire key description
    | throw (IO.userError "reopening issued another launch for the retained publication")
  let .full ← pool.acquire other "another request"
    | throw (IO.userError "the original slot was lost on reopen")
  let .error _ ← (destination.recover pool key { expected with ordinal := 1 }).toBaseIO
    | throw (IO.userError "a different report ordinal recovered the original preparation")
  require (← destination.recover pool key expected)
    "the exact retained preparation did not recover the issued call"
  let (.terminal .succeeded, some (current, some root)) ← destination.read pool.read key
    | throw (IO.userError "recovery did not bind the verified publication to its reserved success")
  require (current.retained && root == (← IO.FS.readFile (directory / "root-path")))
    "reserved completion returned a different or unverified publication"
  let .acquired _ ← pool.acquire other "another request"
    | throw (IO.userError "the reconciled returned call left its old slot occupied")
  let (_, config) ← openFixture sqlite nix nixStore directory
  let service ← openRemoteService { tools, jobsets := #[jobset] } {
    evaluator := some { authority := "fixture", host := "127.0.0.1", port := 1, iets := none }
    profiles := #[{ project := jobset.project, jobset := jobset.name, profile := "fixture" }]
    registry := .sqlite (directory / "gateway.sqlite") (some sqlite)
    reservations := some { pool := "realization", slots := 1 }
    publication := some config
  }
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let url := s!"http://127.0.0.1:{address.port}/api/v1/jobsets/fixture/publication"
    checkHttp curl url (some root)
    removeRoot directory root
    checkHttp curl url none
  let (.terminal .succeeded, some (current, none)) ← destination.read pool.read key
    | throw (IO.userError "the combined read confused historical success and current retention")
  require (!current.retained && current.destination == "publication")
    "the missing indirect GC root changed the destination or exposed a retained path"
  IO.println "Reserved web publication recovers an exact preparation without another launch and releases its slot."

def main : List String → IO Unit
  | ["reopen-reserved", sqlite, nix, nixStore, directory, curl] =>
    do reopenReserved sqlite nix nixStore (← IO.FS.realPath directory) curl
  | [mode, sqlite, nix, nixStore, directory] => do
    let directory ← IO.FS.realPath directory
    match mode with
    | "record" => record sqlite nix nixStore directory
    | "reopen" => reopen sqlite nix nixStore directory
    | "record-reserved" => recordReserved sqlite nix nixStore directory
    | _ => throw (IO.userError "unknown retained gateway fixture phase")
  | _ => throw (IO.userError "expected MODE SQLITE NIX NIX-STORE DIRECTORY [CURL]")
