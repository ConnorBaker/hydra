import Batteries.Tactic.OpenPrivate
import HydraWeb.Jobsets.Publication
import HydraWeb.Jobsets.Remote
import HydraWeb.Jobsets.SQLiteMode
import HydraWebLocal.Http
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraAdmissionSQLite.SharedRealization
import HydraCompletionSQLite.Store
import HydraWebGatewayLaws.Jobsets.Remote
import HydraCompletionSQLiteLaws.Store
import HydraTestSupport.Assertions

open Lean Hydra.Completion Hydra.Controller Hydra.Store Hydra.Web.Jobsets
open Hydra.TestSupport (require)

private def key : Key := ⟨0, 0⟩
private def second : Key := ⟨1, 0⟩
private def last : UInt64 := UInt64.ofNatLT (UInt64.size - 1) (by decide)

private def jobset : Jobset := {
  project := "fixture"
  name := "publication"
  source := "fixture"
  selections := #[⟨["job"], "out"⟩, ⟨["alias"], "out"⟩]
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
  let runtime := { tools.runtime with dispatch := fun _ _ => pure (.ok bundle) }
  return (root, runtime)

-- The first claimant and assignment are both zero for both keys. Reporting
-- one job's failure must never let the caller choose the other generation.
private def failureAttribution (gateway : Publication.Gateway) : IO Unit := do
  let a : Key := ⟨2, 0⟩
  let b : Key := ⟨3, 0⟩
  let some left ← gateway.acquire a (admissionFor "/nix/store/a") | throw (IO.userError "no A")
  let some right ← gateway.acquire b (admissionFor "/nix/store/b") | throw (IO.userError "no B")
  require (← left.fail) "first failure was refused"
  require (← left.fail) "exact failure replay was refused"
  let (.terminal .failed, none) ← gateway.read a | throw (IO.userError "A did not fail")
  let (.pending, none) ← gateway.read b | throw (IO.userError "A's failure changed B")
  require (← right.fail) "second failure was refused"

private def record (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (tools, gateway) ← openGateway sqlite nix nixStore directory
  failureAttribution gateway
  let (root, runtime) ← addFixture tools directory
  let admission := admissionFor root
  let .error (.unconfirmed _) ← runtime.observeBundle (admissionFor (root ++ "-different"))
    | throw (IO.userError "a mismatched accepted output was treated as verified work")
  let some acquired ← gateway.acquire key admission | throw (IO.userError "fresh grant was refused")
  require (← (·.isNone) <$> gateway.acquire key admission) "exact replay issued a second launch"
  require (← (·.isNone) <$> gateway.resume key admission) "unprepared work should remain pending"
  let (.pending, none) ← gateway.read key
    | throw (IO.userError "worker registration alone recorded destination success")
  let .ok accepted ← runtime.observeBundle admission
    | throw (IO.userError "expected exact named realization")
  if let some cause ← acquired.complete accepted then throw (IO.userError cause)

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

open Publication (EvidencedPool)

private def openReserved (sqlite nix nixStore directory : System.FilePath) (legacy := false) :
    IO (Tools × Publication.Destination × EvidencedPool) := do
  let (tools, config) ← openFixture sqlite nix nixStore directory
  let database := directory / "gateway.sqlite"
  let destination ← Publication.openDestination tools config
  let binding ← if legacy then pure destination.binding else
    IO.ofExcept (SharedResult.reservedBinding { tools, jobsets := #[jobset] } destination.binding)
  SQLiteMode.bind sqlite database (.reservedRetained binding)
  let pool ← SharedRealization.openEvidenceSQLite sqlite database "realization" 1
  return (tools, destination, pool)

private def other : Key := ⟨43, 0⟩

private def registerWork (sqlite database : System.FilePath) (jobset : Jobset) (admission : Admission) : IO Unit := do
  let registrations ← SQLiteJobsetRunRegistry.openRegistry sqlite database
  let service ← openDurable #[jobset] registrations
    (fun _ => pure { profile := "fixture", journalSource := .empty })
  let .accepted run false ← service.register (jobset.project, jobset.name) "fixture-trigger" false
    | throw (IO.userError "fixture trigger registration failed")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last
  let evidence := (Json.mkObj [("derivationPath", toJson admission.job.drvPath),
    ("outputs", toJson admission.job.outputs)]).compress.toUTF8
  for selection in jobset.selections, index in [:jobset.selections.size] do
    let ordinal := if selection.name == admission.selection.name then 0 else index
    let .registered registered ← intents.ensure
        ⟨⟨run.attempt, selection.name, selection.output⟩, ordinal, evidence⟩
      | throw (IO.userError "fixture realization registration failed")
    require (registered == if index == 0 then key else second) "fixture resolved a different generation"

private def remote (sqlite directory : System.FilePath) (config : Publication.Config)
    (jobset : Jobset) : IO RemoteConfig := IO.ofExcept <| RemoteConfig.check {
    profiles := #[{ project := jobset.project, jobset := jobset.name, profile := "fixture" }]
    registry := .sqlite (directory / "gateway.sqlite") (some sqlite)
    evaluator := some { authority := "fixture", host := "127.0.0.1", port := 1, iets := none }
    reservations := some { pool := "realization", slots := 1 }
    publication := some config
  }

open Hydra.Web.Jobsets (openDirect)

-- Revisit through the gateway that supplies the recovery task's completion bit.
private def revisit (sqlite nix nixStore directory : System.FilePath) : IO Bool := do
  let (tools, config) ← openFixture sqlite nix nixStore directory
  let service ← openDirect { tools, jobsets := #[jobset] } (← remote sqlite directory config jobset)
  let some run ← (RemoteService.durable service).latest (jobset.project, jobset.name)
    | throw (IO.userError "missing retained trigger")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite (directory / "gateway.sqlite") 0 last
  let some (intent, _) := (← intents.observe).find? (·.2 == key)
    | throw (IO.userError "missing retained realization")
  RemoteService.build service run intent key

private def checkSupport (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  IO.FS.createDirAll directory
  let (tools, config) ← openFixture sqlite nix nixStore directory
  let route ← remote sqlite directory config jobset
  let database := directory / "gateway.sqlite"
  let original : Config := { tools, jobsets := #[jobset], workers := some #[
    ⟨"first", "local", #["x86_64-linux"], 1⟩, ⟨"second", tools.store, #["aarch64-linux"], 1⟩] }
  discard <| openDirect original route
  let drv ← addArtifact tools
    "(derivation { name = \"support\"; system = \"x86_64-linux\"; builder = \"/bin/sh\"; }).drvPath"
  let path ← IO.Process.run {
    cmd := tools.nixStore.toString
    args := #["--store", tools.store, "-q", "--outputs", drv] }
  let admission := { admissionFor path.trimAscii.toString with
    job := ⟨drv, #[("out", some path.trimAscii.toString)]⟩ }
  registerWork sqlite database jobset admission
  let renamed := { original with workers := some #[
    ⟨"moved", tools.store, #["aarch64-linux", "x86_64-linux", "x86_64-linux"], 3⟩] }
  let service ← openDirect renamed route
  let some run ← (RemoteService.durable service).latest (jobset.project, jobset.name)
    | throw (IO.userError "missing support trigger")
  let intents ← SQLiteRealizationRegistration.openRegistration sqlite database 0 last
  let some (intent, _) := (← intents.observe).find? (·.2 == key)
    | throw (IO.userError "missing supported work")
  let required ← Hydra.Agent.requiredSystem tools.nix ⟨tools.nixStore, tools.store⟩ tools.storeDir
    admission.job admission.selection.output
  require (required == "x86_64-linux") "wrong requirement at original store"
  let crossed := { intent with origin := { intent.origin with name := ["unselected"] } }
  require (!(← RemoteService.build service run crossed key)) "unselected work was dispatched"
  for replacement in [
      { original with workers := some #[⟨"second", "local", #["aarch64-linux"], 1⟩] },
      { original with workers := none },
      { original with tools := { tools with store := "local" } }] do
    let .error reason ← (openDirect replacement route).toBaseIO
      | throw (IO.userError "reserved gateway reopened under a different direct policy")
    require (reason.toString.contains "reserved-retained: different") "unexpected replacement error"
  let pool ← SharedRealization.openEvidenceSQLite sqlite database "realization" 1
  let .unknown ← pool.read key | throw (IO.userError "incompatible replacement touched the request")

private def recordReserved (sqlite nix nixStore directory : System.FilePath) (legacy := false) : IO Unit := do
  IO.FS.createDirAll directory
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory legacy
  let (root, runtime) ← addFixture tools directory
  let admission := admissionFor root
  let expected := Publication.describe tools.store 0 admission
  let description := expected.encode
  let original := (Json.mkObj [
    ("derivationPath", toJson admission.job.drvPath), ("origin", toJson tools.store),
    ("ordinal", toJson (0 : Nat)), ("name", toJson admission.selection.name),
    ("output", toJson admission.selection.output), ("reportedPath", toJson (some root))]).compress
  require (description == original) "the typed gate changed the retained descriptor's format"
  registerWork sqlite (directory / "gateway.sqlite") jobset admission
  let .acquired lease ← pool.acquire key description
    | throw (IO.userError "fresh guarded launch was denied")
  let otherRoot ← addArtifact tools "builtins.toFile \"elsewhere\" \"different build\""
  let otherAdmission := admissionFor otherRoot
  let otherBundle ← checkedBuild tools otherRoot
  let .ok unrelated ← ({ runtime with dispatch := fun _ _ => pure (.ok otherBundle) }).observeBundle otherAdmission
    | throw (IO.userError "expected an independently checked different realization")
  let .error _ ← (destination.propose lease tools.store 0 otherAdmission unrelated).toBaseIO
    | throw (IO.userError "a different realization was allowed to prepare the retained grant")
  let some otherName := (System.FilePath.mk otherRoot).fileName
    | throw (IO.userError "the unrelated build lacks a store basename")
  require (!(← (directory / "publication-store" / "nix" / "store" / otherName).pathExists))
    "the mismatched proposal already copied an unrelated object"
  require (!(← destination.recover pool key expected))
    "a claimed permit without a prepared result settled the attempt"
  if legacy then
    let .error reason ← (revisit sqlite nix nixStore directory).toBaseIO
      | throw (IO.userError "a writer silently adopted a destination-only publication history")
    require (reason.toString.contains "reserved-retained: different") "unexpected legacy error"
  else
    require (!(← revisit sqlite nix nixStore directory))
      "recovery would cache a claimed publication before its result was prepared"
  let .ok accepted ← runtime.observeBundle admission
    | throw (IO.userError "expected the issued attempt's exact named realization")
  let some (.succeeded _) ← destination.propose lease tools.store 0 admission accepted
    | throw (IO.userError "the returned result did not prepare verified retention")
  let .pending ← pool.read key | throw (IO.userError "preparation implicitly wrote terminal history")
  let .full ← pool.acquire other "another request"
    | throw (IO.userError "preparing retention released the original slot")

-- A destination-only registry retains its original read and exact recovery
-- operations. The replacement writer cannot assign it a new refusal policy.
private def reopenLegacy (sqlite nix nixStore directory : System.FilePath) : IO Unit := do
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory true
  let root ← IO.FS.readFile (directory / "root-path")
  require (← destination.recover pool key (Publication.describe tools.store 0 (admissionFor root)))
    "the legacy prepared result could not be recovered"
  let (.terminal .succeeded, some (current, some path)) ← destination.read pool.read key
    | throw (IO.userError "legacy completion lost its receiving evidence")
  require (current.retained && root == path) "legacy publication evidence changed"

private def checkHttp (curl : System.FilePath) (url : String) (jobset : Jobset)
    (paths : Option (Array String)) : IO Unit := do
  let raw ← IO.Process.run {
    cmd := curl.toString
    args := #["--noproxy", "*", "--fail", "--silent", "--show-error", "--max-time", "10", url] }
  let builds ← IO.ofExcept do
    let payload ← Json.parse raw
    let detail ← payload.getObjVal? "jobset"
    let latest ← detail.getObjVal? "latest"
    latest.getObjValAs? (Array Json) "builds"
  require (builds.size == jobset.selections.size && paths.all (·.size == builds.size))
    "HTTP lost an accepted selection or received the wrong path inventory"
  for build in builds, selection in jobset.selections, i in [:builds.size] do
    let path := paths.bind (·[i]?)
    let shown ← IO.ofExcept (build.getObjValAs? Hydra.Jobset.Selection "selection")
    let status ← IO.ofExcept (build.getObjValAs? String "status")
    let actualPath ← IO.ofExcept (build.getObjValAs? (Option String) "outputPath")
    let publication ← IO.ofExcept (build.getObjVal? "publication")
    let destination ← IO.ofExcept (publication.getObjValAs? String "destination")
    let retained ← IO.ofExcept (publication.getObjValAs? Bool "retained")
    require (shown == selection && status == "succeeded" && actualPath == path &&
      retained == path.isSome && destination == "publication")
      s!"HTTP disagreed with historical success or joint retention for {selection.name}: {build.compress}"

private def links (directory : System.FilePath) : IO (Array System.FilePath) := do
  return ((← (directory / "roots").readDir).filter (·.fileName.endsWith ".root-0")).map (·.path)

-- A floating declaration is not an absent declaration. A successful
-- cache hit may constrain the receiving path; a cache failure does not.
open PublicationEvidence in
private def displayControls : IO Unit := do
  let roots : Array Artifact := #[⟨"A", "narA", 1⟩, ⟨"B", "narB", 1⟩]
  let table := roots.foldl (fun (m : Table) a => m.insert a.path ⟨a.narHash, a.narSize, #[]⟩) {}
  let receipt ← if h : checkClosure table roots then
    pure (⟨⟨"pub", "cut", "/store"⟩, "selected", table, roots, h⟩ : Receipt)
    else throw (IO.userError "invalid receiving fixture")
  let outputs : Array (String × Option String) := #[("out", none), ("dev", none)]
  let request (k : Key) (output : String) : Publication.Request :=
    {key := k, work := ⟨"drv", "worker", 0, ["job"], output, none⟩, outputs}
  let first := request key "out"
  let next := request second "dev"
  let history : Array Hydra.Jobset.Build := #["out", "dev"].map fun output =>
    { selection := ⟨["job"], output⟩, status := .succeeded, derivationPath := "drv" }
  let shown := fun x y => (Publication.display "pub" #[x, y] history receipt).map
    (·.map (·.outputPath))
  let expected := some #[some "A", some "B"]
  require (shown first next == expected && shown {first with cached := some (.error "lost")} next == expected &&
    shown {first with cached := some (.ok ⟨"A", none⟩)} next == expected) "lost a floating declaration"
  require ((shown {first with cached := some (.ok ⟨"B", none⟩)} next).isNone) "crossed cache entry"
  for invalid in #[outputs.pop, outputs.push ("dev", none)] do
    require ((shown {first with outputs := invalid} {next with outputs := invalid}).isNone)
      "missing or ambiguous declaration"

private def checkIncomplete (destination : Publication.Destination) (pool : EvidencedPool)
    (requests : Array Publication.Request) (cause : String) : IO Unit := do
  let builds ← destination.readSelected pool jobset.selections requests
  require (builds.size == requests.size && builds.all fun build =>
    build.status == .succeeded && build.outputPath.isNone && build.publication.any (!·.retained))
    s!"{cause} changed history or exposed partial retention"

private def checkSurvivor (destination : Publication.Destination) (pool : EvidencedPool)
    (survivor : Key) (root : String) : IO Unit := do
  let (.terminal .succeeded, some (current, some path)) ← destination.read pool.read survivor
    | throw (IO.userError "the surviving root was lost")
  require (current.retained && path == root) "the surviving root changed"

private def publishSibling (tools : Tools) (destination : Publication.Destination) (pool : EvidencedPool)
    (config : Publication.Config) (root : String) : IO Unit := do
  -- A second accepted job has the same derivation and bytes, but needs its own grant and root.
  let sibling := { admissionFor root with selection := ⟨["alias"], "out"⟩ }
  let work := Publication.describe tools.store 1 sibling
  let .acquired lease ← pool.acquire second work.encode
    | throw (IO.userError "the reconciled returned call left its old slot occupied")
  let bundle ← checkedBuild tools root
  let runtime := { tools.runtime with dispatch := fun _ _ => pure (.ok bundle) }
  let .ok accepted ← runtime.observeBundle sibling
    | throw (IO.userError "the second selection did not accept the same realization")
  let some (.succeeded reference) ← destination.propose lease tools.store 1 sibling accepted
    | throw (IO.userError "the second grant did not prepare retention")
  require (← lease.complete (.succeeded reference)) "the second grant did not complete"
  let .error _ ← (destination.captureSelected #[(key, reference)]).toBaseIO
    | throw (IO.userError "the second reference certified the first request")
  let .none ← destination.captureSelected #[(second, reference), (second, reference)]
    | throw (IO.userError "one reference counted twice")
  let first : Publication.Request := {
    key, work := Publication.describe tools.store 0 (admissionFor root), outputs := sibling.job.outputs }
  let next : Publication.Request := { key := second, work, outputs := sibling.job.outputs }
  let elsewhere ← Publication.openDestination tools { config with destination := "elsewhere" }
  checkIncomplete elsewhere pool #[first, next] "wrong destination"
  checkIncomplete destination pool #[first] "missing registration"
  checkIncomplete destination pool #[first, { next with work.ordinal := 2 }] "changed report ordinal"
  checkIncomplete destination pool #[{ first with key := second }, { next with key }] "swapped grants"

private def withHttp (tools : Tools) (config : Publication.Config) (sqlite directory : System.FilePath)
    (jobset : Jobset) (check : String → IO Unit) : IO Unit := do
  let service ← openRemoteService { tools, jobsets := #[jobset] } (← remote sqlite directory config jobset)
  Hydra.Web.Http.withServer service 0 fun server => do
    let some (.v4 address) := server.localAddr | throw (IO.userError "fixture HTTP address unavailable")
    let url := s!"http://127.0.0.1:{address.port}/api/v1/jobsets/fixture/publication"
    check url

private def named : Jobset :=
  { jobset with selections := #[⟨["job"], "out"⟩, ⟨["job"], "dev"⟩] }

private def namedAdmission (selection : Hydra.Jobset.Selection) : Admission :=
  ⟨⟨1, "fixture", #[]⟩, ⟨selection.name, selection.output⟩,
    ⟨"/nix/store/fixture.drv", #[("out", none), ("dev", none), ("doc", none), ("man", none)]⟩⟩

private inductive Reports where
  | agree
  | split
  | swapped
  | disjoint
  deriving BEq

private def recordNamed (sqlite nix nixStore directory : System.FilePath) (reports : Reports) : IO Unit := do
  IO.FS.createDirAll directory
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory
  registerWork sqlite (directory / "gateway.sqlite") named (namedAdmission ⟨["job"], "out"⟩)
  let root ← addArtifact tools "builtins.toFile \"root\" \"runtime\""
  let dev ← addArtifact tools "builtins.toFile \"dev\" \"headers\""
  let doc ← addArtifact tools "builtins.toFile \"doc\" \"docs\""
  let man ← addArtifact tools "builtins.toFile \"man\" \"manual\""
  IO.FS.writeFile (directory / "paths") (toJson #[root, dev]).compress
  let document : Hydra.Evaluator.DerivationJson.Document := ⟨#[
    ("fixture.drv", ⟨"fixture", #[("out", .deferred), ("dev", .deferred),
      ("doc", .deferred), ("man", .deferred)], #[], #[]⟩)]⟩
  -- Both grants select identical paths across cases. In split reports neither
  -- worker saw that pair. Swapping unselected names preserves the set of paths.
  for selection in named.selections, owner in #[key, second] do
    let admission := namedAdmission selection
    let work := Publication.describe tools.store 0 admission
    let .acquired lease ← pool.acquire owner work.encode
      | throw (IO.userError "the named output did not receive a fresh grant")
    let (outPath, devPath, docPath, manPath) := match reports, selection.output with
      | .split, "out" => (root, doc, dev, man)
      | .split, _ => (man, dev, doc, root)
      | .swapped, "out" => (root, dev, man, doc)
      | _, _ => (root, dev, doc, man)
    let report := toJson #[Json.mkObj [("drvPath", toJson admission.job.drvPath),
      ("outputs", Json.mkObj [("out", toJson outPath), ("dev", toJson devPath),
        ("doc", toJson docPath), ("man", toJson manPath)])]]
    let bundle ← IO.ofExcept (Realization.observeBuild ⟨tools.nixStore, tools.store⟩ tools.storeDir
      document admission.job.drvPath report.compress)
    let some (_, selected) := bundle.selectOutput? selection.output
      | throw (IO.userError "the named output was missing from the worker report")
    let runtime := { tools.runtime with dispatch := fun _ _ => pure (.ok selected) }
    let .ok accepted ← runtime.observeBundle admission
      | throw (IO.userError "the selected output did not match its individual report")
    let some (.succeeded reference) ← destination.propose lease tools.store 0 admission accepted
      | throw (IO.userError "the selected output was not retained")
    require (← lease.complete (.succeeded reference)) "the named output did not complete"
    if reports == .disjoint && owner == key then
      -- Same reports as the agreeing pair. End the first retention
      -- before even acquiring the second grant.
      checkSurvivor destination pool key root
      let (_, config) ← openFixture sqlite nix nixStore directory
      let handle ← IO.ofExcept (Retention.Handle.decodeReference reference)
      let (registry, authority) ← Retention.openLocal tools.nix ⟨tools.nixStore, config.store⟩
        config.rootDirectory config.destination tools.storeDir
      require (← authority.release handle) "could not retire the first output"
      let .released ← registry.observe handle "between-grants"
        | throw (IO.userError "the first retention survived until the second grant")

private def reopenNamed (sqlite nix nixStore directory curl : System.FilePath) (reports : Reports) : IO Unit := do
  let (tools, destination, pool) ← openReserved sqlite nix nixStore directory
  let (_, config) ← openFixture sqlite nix nixStore directory
  let paths : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile (directory / "paths")) >>= fromJson?)
  require (paths.size == 2) "the fixture must check both selected roots"
  for owner in #[key, second], path in paths do
    if reports == .disjoint && owner == key then
      let (.terminal .succeeded, some (current, none)) ← destination.read pool.read owner
        | throw (IO.userError "the retired output lost its history or regained a path")
      require (!current.retained) "the second grant revived the first retention"
    else
      checkSurvivor destination pool owner path
  withHttp tools config sqlite directory named fun url => do
    checkHttp curl url named (if reports == .agree then some paths else none)

-- The two aliases share one artifact. Replace only the first grant's
-- attribution, leaving both roots and the committed references untouched.
private def checkAttribution (curl : System.FilePath) (url root : String)
    (firstLink secondLink : System.FilePath) : IO Unit := do
  let path := firstLink.withExtension "json"
  let raw ← IO.FS.readFile path
  let binding ← IO.ofExcept (Json.parse raw)
  let sibling ← IO.ofExcept (Json.parse (← IO.FS.readFile (secondLink.withExtension "json")))
  let attachment ← IO.ofExcept (sibling.getObjVal? "attachment")
  let origin ← IO.ofExcept (binding.getObjValAs? String "attachment" >>= Json.parse)
  let assignment ← IO.ofExcept (origin.getObjValAs? Nat "assignment")
  let changed := (origin.setObjVal! "assignment" (toJson (assignment + 1))).compress
  try
    for invalid in #[attachment, toJson changed, Json.null] do
      IO.FS.writeFile path (binding.setObjVal! "attachment" invalid).compress
      checkHttp curl url jobset none
    -- A legacy record has no field at all. Keep the original destination read.
    let fields ← IO.ofExcept binding.getObj?
    IO.FS.writeFile path (Json.obj (fields.erase "attachment")).compress
    checkHttp curl url jobset (some #[root, root])
  finally
    IO.FS.writeFile path raw

-- Keep both indirect roots registered for the same bytes, but retire only
-- the second grant. A late root cannot override its release tombstone.
private def checkRetirement (tools : Tools) (config : Publication.Config)
    (destination : Publication.Destination) (pool : EvidencedPool) (curl : System.FilePath)
    (url root : String) (firstLink secondLink : System.FilePath) : IO Unit := do
  let register (link : System.FilePath) := IO.Process.run {
    cmd := tools.nixStore.toString
    args := #["--store", config.store, "--realise", "--add-root", link.toString,
      "--indirect", "--", root] }
  discard <| register firstLink
  checkHttp curl url jobset (some #[root, root])
  let .terminal (.succeeded ref) ← pool.read second
    | throw (IO.userError "the second decision lost its reference")
  let handle ← IO.ofExcept (Retention.Handle.decodeReference ref)
  let (registry, authority) ← Retention.openLocal tools.nix ⟨tools.nixStore, config.store⟩
    config.rootDirectory config.destination tools.storeDir
  require (← authority.release handle) "the second binding was missing at release"
  -- Simulate a stale GC link in this private registry after release.
  IO.FS.removeDir secondLink
  discard <| register secondLink
  let roots ← IO.Process.run {
    cmd := tools.nixStore.toString
    args := #["--store", config.store, "--query", "--roots", "--", root] }
  for link in #[firstLink, secondLink] do
    require ((roots.splitOn "\n").contains s!"{link} -> {root}")
      "the late-root control requires both registered links to the same artifact"
  let .released ← registry.observe handle "retired"
    | throw (IO.userError "a late root revived a retired binding")
  checkSurvivor destination pool key root
  checkHttp curl url jobset none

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
  require (← revisit sqlite nix nixStore directory)
    "the gateway did not recover the exact retained preparation"
  require (← revisit sqlite nix nixStore directory)
    "the gateway did not confirm the recovered terminal on replay"
  let (.terminal .succeeded, some (current, some root)) ← destination.read pool.read key
    | throw (IO.userError "recovery did not bind the verified publication to its reserved success")
  require (current.retained && root == (← IO.FS.readFile (directory / "root-path")))
    "reserved completion returned a different or unverified publication"
  let #[firstLink] ← links directory | throw (IO.userError "expected one recovered root")
  let (_, config) ← openFixture sqlite nix nixStore directory
  publishSibling tools destination pool config root
  let #[secondLink] := (← links directory).filter (· != firstLink)
    | throw (IO.userError "expected a separate root for the second grant")
  withHttp tools config sqlite directory jobset fun url => do
    checkHttp curl url jobset (some #[root, root])
    checkAttribution curl url root firstLink secondLink
    -- Neither singleton observation may certify the pair, even across successive requests.
    IO.FS.removeFile secondLink
    checkSurvivor destination pool key root
    checkHttp curl url jobset none
    IO.FS.removeFile firstLink
    -- Re-register the indirect root because Nix can prune dangling GC links during a read.
    discard <| IO.Process.run {
      cmd := nixStore.toString
      args := #["--store", config.store, "--realise", "--add-root", secondLink.toString,
        "--indirect", "--", root] }
    checkSurvivor destination pool second root
    checkHttp curl url jobset none
  let (.terminal .succeeded, some (current, none)) ← destination.read pool.read key
    | throw (IO.userError "the combined read confused historical success and current retention")
  require (!current.retained && current.destination == "publication")
    "the missing indirect GC root changed the destination or exposed a retained path"
  withHttp tools config sqlite directory jobset fun url =>
    checkRetirement tools config destination pool curl url root firstLink secondLink
  IO.println "Reserved web publication recovers its grant and exposes paths only for a jointly retained selection."

def main : List String → IO Unit
  | ["reopen-reserved", sqlite, nix, nixStore, directory, curl] =>
    do
      let directory ← IO.FS.realPath directory
      reopenLegacy sqlite nix nixStore (directory / "legacy")
      reopenNamed sqlite nix nixStore (directory / "agree") curl .agree
      reopenNamed sqlite nix nixStore (directory / "disjoint") curl .disjoint
      reopenNamed sqlite nix nixStore (directory / "split") curl .split
      reopenNamed sqlite nix nixStore (directory / "swapped") curl .swapped
      reopenReserved sqlite nix nixStore directory curl
  | [mode, sqlite, nix, nixStore, directory] => do
    let directory ← IO.FS.realPath directory
    match mode with
    | "record" => record sqlite nix nixStore directory
    | "reopen" => reopen sqlite nix nixStore directory
    | "record-reserved" =>
      displayControls
      checkSupport sqlite nix nixStore (directory / "support")
      recordReserved sqlite nix nixStore (directory / "legacy") true
      recordNamed sqlite nix nixStore (directory / "agree") .agree
      recordNamed sqlite nix nixStore (directory / "disjoint") .disjoint
      recordNamed sqlite nix nixStore (directory / "split") .split
      recordNamed sqlite nix nixStore (directory / "swapped") .swapped
      recordReserved sqlite nix nixStore directory
    | _ => throw (IO.userError "unknown retained gateway fixture phase")
  | _ => throw (IO.userError "expected MODE SQLITE NIX NIX-STORE DIRECTORY [CURL]")
