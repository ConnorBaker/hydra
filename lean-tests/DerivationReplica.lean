import Hydra.Controller.PositiveDiscovery

open Hydra.Controller
open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Store
open Hydra.Store.DerivationReplica (Endpoint)

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def checked (executable : System.FilePath) (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := executable.toString, args }
  require (result.exitCode == 0) result.stderr
  return result.stdout

private def endpoint (nixStore root : System.FilePath) (name : String) : Endpoint :=
  ⟨⟨nixStore, "local?root=" ++ (root / name).toString⟩, ⟨name, "replica-fixture", "/nix/store"⟩⟩

private def valid (source : Endpoint) (path : String) : IO Bool := do
  let check ← IO.Process.output {
    cmd := source.client.executable.toString
    args := #["--store", source.client.store, "--check-validity", "--", path]
  }
  return check.exitCode == 0

private def namedJob (nix : System.FilePath) (origin : Endpoint) (system builder : String) : IO String := do
  let path ← checked nix #["--store", origin.client.store, "store", "add-path",
    "--name", "hydra-replica-builder", "--", builder]
  let source := (Lean.toJson path.trimAscii.toString).compress
  let system := (Lean.toJson system).compress
  let expression := r#"
    let input = builtins.toFile "hydra-replica-input" "replicated payload\n";
        job = derivation {
          name = "hydra-replica";
          system = "# ++ system ++ r#";
          builder = builtins.storePath "# ++ source ++ r#";
          args = [ "-c" "IFS= read -r text < \"$1\"; printf \"%s\\n\" \"$text\" > \"$out\""
            "hydra-replica-fixture" input ];
        };
    in { attrPath = [ "ci" "replica" ]; inherit (job) drvPath; outputs.out = job.outPath; }
  "#
  checked nix #["--store", origin.client.store, "eval", "--impure", "--json", "--expr", expression]

private def corrupt (chmod file : System.FilePath) : IO Unit := do
  discard <| checked chmod #["u+w", "--", file.toString]
  IO.FS.writeFile file "different payload"

private def attempt : Attempt := ⟨23, 7⟩
private def input : InputObservation Nat String String := ⟨86, "replica source", "fixture invocation"⟩
private def binding : String := "provisioned origin"
private def name : List String := ["ci", "replica"]

private def materialize (raw : String) : IO (ReportMaterialization.State String Nat String String) := do
  let report ← IO.ofExcept ((Iets.parseLine raw).mapError IO.userError)
  let reader : Reader String (Iets.Report × String) IetsJournal.TerminalOutcome :=
    ⟨fun _ _ _ => pure (.page ⟨attempt, binding, 0, #[⟨0, (report, raw)⟩], none⟩)⟩
  let registry : RealizationHandoff.Registry Attempt (List String) Unit Unit :=
    ⟨fun _ => throw (IO.userError "the observation must not launch a realization"), pure #[]⟩
  let initial := ReportMaterialization.State.initial attempt input (fun _ => binding)
  let .ok progress ← ReportMaterialization.step reader registry initial 1 (fun _ => #[]) (fun _ _ => ())
    | throw (IO.userError "the attributed positive observation did not materialize")
  return progress.state

private structure CliFixture where
  executable : String
  nix : String
  nixStore : String
  sqlite : String
  database : System.FilePath
  primary : Endpoint

private def CliFixture.send (cli : CliFixture) (args : Array String) (input : String) :
    IO IO.Process.Output :=
  IO.Process.output { cmd := cli.executable, args } (some input)

private def CliFixture.schedule (cli : CliFixture) (report id : String) : IO String := do
  let report ← IO.ofExcept (Lean.Json.parse report)
  let request := Lean.Json.mkObj [
    ("source", Lean.Json.mkObj [("id", .str id), ("effectiveInputs", .str input.effectiveInputs),
      ("provenance", .str input.provenance)]),
    ("selection", Lean.Json.mkObj [("name", Lean.toJson name), ("output", .str "out")]),
    ("reports", .arr #[report])]
  let scheduled ← cli.send #["schedule"] request.compress
  require (scheduled.exitCode == 0) scheduled.stdout
  return scheduled.stdout

private def CliFixture.record (cli : CliFixture) (scheduled key origin : String) :
    IO IO.Process.Output :=
  cli.send #["agent", "record-origin", cli.nix, cli.nixStore, origin, "/nix/store",
    cli.sqlite, cli.database.toString, key] scheduled

private def CliFixture.realize (cli : CliFixture) (scheduled key : String) (worker : Endpoint)
    (replicas : Array String) : IO IO.Process.Output :=
  cli.send (#["agent", "from-replicas", cli.nix, cli.nixStore, worker.client.store, "/nix/store",
    cli.sqlite, cli.database.toString, key, cli.primary.client.store] ++ replicas) scheduled

private def CliFixture.snapshot (cli : CliFixture) : IO String :=
  checked cli.sqlite #["-batch", "-bail", "-init", "/dev/null", "--", cli.database.toString,
    "SELECT hex(attribution), hex(selection), hex(metadata) FROM hydra_derivation_origin_witnesses;"]

private def checkCliRecovery (cli : CliFixture) (scheduled changed snapshot : String)
    (worker damaged replica : Endpoint) (drv output : String) : IO Unit := do
  let choices := #[damaged.client.store, replica.client.store]
  require ((← cli.realize scheduled "missing" worker choices).exitCode == 1)
    "a replica supplied a derivation without a protected origin witness"
  require ((← cli.realize changed "job" worker choices).exitCode == 1)
    "a different input attribution reused the original derivation witness"
  require ((← cli.record scheduled "replacement" replica.client.store).exitCode == 2)
    "recording reassigned the registry to a replica after the primary disappeared"
  require ((← cli.record scheduled "missing" cli.primary.client.store).exitCode == 2)
    "recording supplied missing evidence after the primary disappeared"
  require ((← cli.record scheduled "job" cli.primary.client.store).exitCode == 0)
    "an exact recording replay required the unavailable primary"
  require ((← cli.realize scheduled "job" worker #[damaged.client.store]).exitCode == 1 &&
    !(← valid worker drv) && (← cli.snapshot) == snapshot)
    "a failed lookup or corrupt source changed the witness or the worker store"
  let realized ← cli.realize scheduled "job" worker choices
  require (realized.exitCode == 0 && (← valid worker output) && (← cli.snapshot) == snapshot)
    realized.stdout
  let response ← IO.ofExcept (Lean.Json.parse realized.stdout)
  let work ← IO.ofExcept (response.getObjVal? "work")
  let actual ← IO.ofExcept (work.getObjVal? "realization")
  let outputs ← IO.ofExcept (actual.getObjVal? "outputs")
  require ((actual.getObjValAs? String "drvPath").toOption == some drv &&
    (outputs.getObjValAs? String "out").toOption == some output)
    "the restarted agent changed the selected derivation or output"

-- A trusted advertisement permits reuse of independently verified local
-- bytes even when the advertised NARs are no longer retrievable.
private def advertised (nix root : System.FilePath) (replica cold warm dirty : Endpoint)
    {dir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : DerivationEvidence.Request dir job name) : IO Unit := do
  let directory := root / "binary-cache"
  let cache := { replica with client := { replica.client with store := "file://" ++ directory.toString } }
  replica.client.copyDerivationTo nix cache.client job.drvPath
  let receipt ← DerivationReplica.stageAdvertised nix cache warm selected
  require (receipt.root.path == job.drvPath && receipt.destination.selector == warm.client.store &&
    PublicationEvidence.sameMetadata receipt.advertised receipt.destination.table)
    "staged closure differs from advertisement"
  IO.FS.rename (directory / "nar") (directory / "offline")
  discard <| DerivationReplica.stageAdvertised nix cache warm selected
  for target in #[cold, dirty] do
    let rejected ← try
      discard <| DerivationReplica.stageAdvertised nix cache target selected
      pure false
    catch _ => pure true
    require rejected "unavailable inputs or corrupt local contents produced a receipt"
  require (!(← valid cold job.drvPath)) "cold worker registered an unavailable derivation"

def main (args : List String) : IO Unit := do
  let [nixArg, nixStore, system, builder, chmod, key, root, hydraRun, sqlite] := args
    | throw (IO.userError "expected NIX NIX-STORE SYSTEM BUILDER CHMOD SIGNING-KEY DIRECTORY HYDRA-RUN SQLITE")
  let nix := System.FilePath.mk nixArg
  let root := System.FilePath.mk root
  let configured := endpoint nixStore root
  let primary := configured "primary"
  let damaged := configured "damaged"
  let replica := configured "replica"
  let dirtyWorker := configured "dirty-worker"
  let worker := configured "worker"
  let cliWorker := configured "cli-worker"
  let cli : CliFixture := ⟨hydraRun, nixArg, nixStore, sqlite, root / "witness.sqlite3", primary⟩
  let transcript := root / "attributed-report.json"
  let admission := root / "admission.json"
  IO.FS.writeFile transcript (← namedJob nix primary system builder)
  let state ← materialize (← IO.FS.readFile transcript)
  let some citation := PositiveDiscovery.check state attempt binding 0 name
    | throw (IO.userError "expected the exact attempt, binding, ordinal, and attribute")
  let drv := citation.job.drvPath
  let some ("out", some outputPath) := citation.job.outputs[0]?
    | throw (IO.userError "expected the selected literal output")
  let storeDir := primary.scope.storeDir
  discard <| checked nix #["--store", primary.client.store, "store", "sign", "--recursive",
    "--key-file", key, "--", drv]
  let ⟨selected, _⟩ ← citation.queryDerivation nix primary.client storeDir "out"
  let witness ← DerivationReplica.observe nix primary selected
  let scheduled ← cli.schedule (← IO.FS.readFile transcript) "accepted-invocation"
  IO.FS.writeFile admission scheduled
  let recorded ← cli.record scheduled "job" primary.client.store
  require (recorded.exitCode == 0) recorded.stdout
  let before ← cli.snapshot
  require (!before.isEmpty) "record-origin did not retain the admitted closure"
  let some (dependency, _) := witness.table.toList.find? (·.1.endsWith "-hydra-replica-input")
    | throw (IO.userError "expected the transferred payload in the verified origin closure")
  let some dependencyBase := (System.FilePath.mk dependency).fileName
    | throw (IO.userError "expected a dependency basename")
  require (witness.table.size == 3) "expected a derivation plus two prerequisites"
  require (!(← valid primary outputPath)) "the origin fixture already realized the output"

  for replica in #[damaged, replica, dirtyWorker] do
    primary.client.copyDerivationTo nix replica.client drv
  for name in #["damaged", "dirty-worker"] do
    corrupt chmod (root / name / "nix" / "store" / dependencyBase)
  let damagedMetadata ← checked nix #["--store", damaged.client.store, "path-info", "--recursive",
    "--json", "--json-format", "2", "--", drv]
  let damagedTable ← IO.ofExcept ((PublicationEvidence.readMetadata storeDir damagedMetadata).mapError IO.userError)
  require (PublicationEvidence.sameMetadata witness.table damagedTable)
    "the corruption ablation must preserve the same root and registration metadata"
  require ((← cli.realize scheduled "job" cliWorker #[damaged.client.store]).exitCode == 1 &&
    !(← valid cliWorker drv)) "a healthy primary bypassed the explicitly approved candidate list"

  IO.FS.rename (root / "primary") (root / "lost-primary")
  IO.FS.writeFile (root / "primary") "primary unavailable"
  require (!(← valid primary drv)) "the previously verified origin still responds"
  require (!(← valid worker drv)) "the worker received the derivation before the fault"
  let recovered ← materialize (← IO.FS.readFile transcript)
  let some recoveredCitation := PositiveDiscovery.check recovered attempt binding 0 name
    | throw (IO.userError "the origin outage erased the retained attribution")
  require (recoveredCitation.line == citation.line && decide (recoveredCitation.job = citation.job))
    "recovering the report changed its derivation or attributed bytes"
  let changed ← cli.schedule (← IO.FS.readFile transcript) "different-invocation"
  checkCliRecovery cli (← IO.FS.readFile admission) changed before cliWorker damaged replica drv outputPath

  let .error badSources ← DerivationReplica.stage witness nix #[primary, damaged] worker
    | throw (IO.userError "unavailable and corrupt sources produced a staging receipt")
  require (badSources.map (·.source) == #["primary", "damaged"])
    "staging did not account for both failed provisioned sources"
  require (!(← valid worker drv)) "a source rejected before copy staged a derivation"
  replica.client.copyDerivationTo nix dirtyWorker.client drv
  require ((← IO.FS.readFile (root / "dirty-worker" / "nix" / "store" / dependencyBase)) ==
    "different payload") "a successful Nix copy repaired the intended worker ablation"
  let .error rejectedWorker ← DerivationReplica.stage witness nix #[replica] dirtyWorker
    | throw (IO.userError "the healthy replica hid conflicting bytes already present at the worker")
  require (rejectedWorker.map (·.source) == #["replica"]) "expected the worker observation to reject"

  -- Fresh staging verifies both endpoints even when Nix can reuse the entire closure.
  let fresh := configured "fresh-worker"
  let ⟨current, staged⟩ ← DerivationReplica.observeAndStage nix replica fresh selected
  require (PublicationEvidence.sameMetadata witness.table current.table &&
    PublicationEvidence.sameMetadata current.table staged.destination.table &&
    staged.source.selector == replica.client.store && staged.destination.selector == fresh.client.store &&
    (← IO.FS.readFile (root / "fresh-worker" / "nix" / "store" / dependencyBase)) == "replicated payload\n")
    "fresh staging changed the selected closure"
  discard <| DerivationReplica.observeAndStage nix replica fresh selected
  for (source, target) in #[(damaged, fresh), (replica, dirtyWorker)] do
    let rejected ← try
        discard <| DerivationReplica.observeAndStage nix source target selected
        pure false
      catch _ => pure true
    require rejected "fresh staging accepted a corrupt source or receiver"

  advertised nix root replica (configured "cold") (configured "reuse") dirtyWorker selected

  let .ok (transfer, failures, bundle) ←
      Hydra.Agent.realizeFromReplicas nix selected witness #[primary, damaged, replica] worker
    | throw (IO.userError "failed over candidates did not produce a worker realization")
  require (failures.map (·.source) == #["primary", "damaged"] &&
    transfer.source.selector == replica.client.store && transfer.destination.selector == worker.client.store)
    "the transfer did not use the independently provisioned healthy replica"
  require (PublicationEvidence.sameMetadata witness.table transfer.destination.table &&
    bundle.client.store == worker.client.store && bundle.derivationPath == drv &&
    bundle.outputs == #[("out", outputPath)])
    "the realization changed the reported derivation, selected output or verified destination closure"
  let some outputBase := (System.FilePath.mk outputPath).fileName
    | throw (IO.userError "expected the realized output's basename")
  require ((← IO.FS.readFile (root / "worker" / "nix" / "store" / outputBase)) == "replicated payload\n" &&
    !(← valid replica outputPath) && !(← valid primary drv))
    "the worker did not build the selected bytes independently of the unavailable origin"
  IO.println "stock Nix verified derivation replica retry passed"
