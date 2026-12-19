module

import HydraNix.Direct
import HydraDirect.Controller
import HydraNixApi.DerivationJson
import HydraNix.Iets
import HydraStore.PublicationSelection
import HydraStore.RealizationObservations

open Hydra.Evaluation (InputObservation)
open Hydra.Evaluator.DerivationJson (Document)
open Hydra.Evaluator.Iets
open Hydra.Store.Nix (Client)
open Hydra.Store.Realization (Bundle observeBuild)

private def decodeDerivationDocument (raw : String) : IO Document := do
  match Hydra.Evaluator.DerivationJson.parse raw with
  | .ok document => pure document
  | .error failure => throw (IO.userError s!"could not decode derivation JSON: {repr failure}")

private def readDerivationDocument (path : System.FilePath) : IO Document := do
  decodeDerivationDocument (← IO.FS.readFile path)

private def requireSuccess : Except RunError Unit → IO Unit
  | .ok () => pure ()
  | .error (.processFailed cause) | .error (.prelaunchRejected cause) => throw cause
  | .error (.commandFailed code stderr) => throw (IO.userError s!"Iets exited {code}: {stderr}")
  | .error (.invalidReport lineNumber message) =>
    throw (IO.userError s!"invalid Iets report on line {lineNumber}: {message}")
  | .error (.callbackFailed cause) => throw cause

private def observeJobset (args : List String) : IO Unit := do
  let path :: executable :: evalArgs := args
    | throw (IO.userError "expected a discovery report path, Iets executable, and evaluator arguments")
  let collected ← IO.mkRef (#[] : Array Report)
  IO.FS.withFile path .write fun transcript => do
    requireSuccess (← run executable evalArgs.toArray fun report line => do
      collected.modify (·.push report)
      transcript.putStr line)
  let reports ← collected.get
  unless reports.size == 2 do
    throw (IO.userError s!"expected two discovery reports, got {reports.size}")

  let some {result := .ok job, ..} := reports.find? (fun report => report.name == ["ci", "job"])
    | throw (IO.userError "expected a successful discovery for ci.job")
  let names := job.outputs.map Prod.fst
  unless job.drvPath.endsWith ".drv" && names.size == 2 && names.contains "debug" && names.contains "out" &&
      job.outputs.all (fun entry => entry.2.isSome) do
    throw (IO.userError "expected a derivation with both named outputs")

  let some {result := .error diagnostic, ..} :=
    reports.find? (fun report => report.name == ["ci", "rejected"])
    | throw (IO.userError "expected an explicit discovery error for ci.rejected")
  unless !diagnostic.fatal && !diagnostic.message.isEmpty do
    throw (IO.userError "expected a nonfatal job diagnostic")

  let .error (.commandFailed code stderr) ←
    run executable #["--invalid-hydra-test-option"] (fun _ _ => pure ())
    | throw (IO.userError "expected a command failure for an invalid evaluator option")
  unless code != 0 && !stderr.isEmpty do
    throw (IO.userError "expected a nonzero status with a command diagnostic")

private def checkValidity (client : Client) (path : String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := client.executable.toString
    args := #["--store", client.store, "--check-validity", "--", path]
  }

private def checkReportedDerivation (client : Client) (directory : System.FilePath) (path : String) :
    IO String := do
  let some drvName := (System.FilePath.mk path).fileName
    | throw (IO.userError "expected a derivation basename")
  let drvValidity ← checkValidity client path
  unless drvValidity.exitCode == 0 do
    throw (IO.userError s!"reported derivation was not registered: {drvValidity.stderr}")
  let root ← IO.FS.realPath (directory / "roots" / drvName)
  unless root.toString == path do
    throw (IO.userError "expected the evaluator's GC root to refer to the reported derivation")
  return drvName

private def realizeEarly (client : Client) (nix : String) (directory : System.FilePath)
    (document : Document) (job : Job) : IO Bundle := do
  let drvName ← checkReportedDerivation client directory job.drvPath
  let some (_, some output) := job.outputs.find? (fun entry => entry.1 == "out")
    | throw (IO.userError "expected the reported path for the out output")
  unless (← checkValidity client output).exitCode != 0 do
    throw (IO.userError "expected a fresh output before requesting realization")
  let built ← IO.Process.output {
    cmd := nix
    args := #["--store", client.store, "--extra-experimental-features", "nix-command", "build",
      "--no-link", "--json", "--option", "substitute", "false", s!"{job.drvPath}^out"]
  }
  unless built.exitCode == 0 do
    throw (IO.userError s!"Nix could not realize the reported out output: {built.stderr}")
  let storeDir : System.FilePath := "/nix/store"
  let bundle ← IO.ofExcept <|
    (observeBuild client storeDir document job.drvPath built.stdout).mapError IO.userError
  unless bundle.output? "out" == some output && bundle.outputs.size == 1 do
    throw (IO.userError "expected just the out output at the evaluator's reported path")
  unless (← checkValidity client output).exitCode == 0 do
    throw (IO.userError "expected the realized output to be valid in the daemon store")

  let some derivation := document.find? drvName
    | throw (IO.userError "expected the job derivation in the document")
  let #[(dependencyName, input)] := derivation.inputDerivations
    | throw (IO.userError "expected a single input derivation for the job")
  let some dependency := document.find? dependencyName
    | throw (IO.userError "expected the dependency derivation in the document")
  let some (_, devOutput) := dependency.outputs.find? (fun entry => entry.1 == "dev")
    | throw (IO.userError "expected the dependency's dev output in the document")
  let some basename := devOutput.path?
    | throw (IO.userError "expected the store basename of the dependency's dev output")
  let dependencyPath := (storeDir / basename).toString
  unless input.outputs == #["dev"] && (← client.references output) == #[dependencyPath] do
    throw (IO.userError "expected the realized output to refer to the requested dev dependency")
  let closure ← bundle.requisites "out"
  unless closure.size == 2 && closure.contains output && closure.contains dependencyPath do
    throw (IO.userError "expected the closure to contain the output and its dev dependency")
  return bundle

private def checkStoreScope (bundle : Bundle) (client : Client) (knownPath : String) : IO Unit := do
  unless (← client.requisites knownPath) == #[knownPath] do
    throw (IO.userError "expected the designated store to recognize its seeded path")
  let some output := bundle.output? "out"
    | throw (IO.userError "expected the out output to check its registration at another store")
  let rejected ← try
    let _ ← bundle.requisitesAt client "out"
    pure false
  catch
    | .userError message => pure ((message.splitOn s!"path '{output}' is not valid").length > 1)
    | error => throw error
  unless rejected do
    throw (IO.userError "expected the designated store to reject the daemon store output")

private def withGatedJob (directory : System.FilePath) (executable : String) (evalArgs : List String)
    (realize : Job → IO Bundle) : IO Bundle := do
  let gate := directory / "release.nix"
  let releaseMessage := "Hydra early realization gate released"
  let sawRelease ← IO.mkRef false
  let arguments := #["--argstr", "releaseGate", gate.toString] ++ evalArgs.toArray
  let source : InputObservation String (String × Array String) String :=
    ⟨gate.toString, (executable, arguments), executable⟩
  let selection : Hydra.Scheduler.Selection := ⟨["ci", "job"], "out"⟩
  let dispatch := fun (admission : Hydra.Scheduler.Admission String (String × Array String) String) => do
    unless admission.source.id == source.id && admission.source.effectiveInputs == source.effectiveInputs &&
        admission.source.provenance == source.provenance do
      throw (IO.userError "admission lost its source observation")
    unless admission.selection.name == selection.name && admission.selection.output == selection.output do
      throw (IO.userError "admission differs from the requested job and output")
    try
      let bundle ← realize admission.job
      IO.FS.writeFile gate s!"\"{releaseMessage}\"\n"
      return bundle
    catch cause =>
      IO.eprintln s!"early realization worker failed: {cause}"
      throw cause
  let outcome ← Hydra.Controller.runOne executable arguments source selection dispatch fun report _ => do
    match report.name, report.result with
    | ["ci", "job"], .ok _ => pure ()
    | ["ci", "rejected"], .error diagnostic =>
      unless !diagnostic.fatal && (diagnostic.message.splitOn releaseMessage).length == 2 do
        throw (IO.userError "expected the evaluator to read the release message from the gate")
      sawRelease.set true
    | _, _ => throw (IO.userError "unexpected report during early realization")
  requireSuccess outcome.evaluation
  unless ← sawRelease.get do
    throw (IO.userError "expected the final report after the early realization")
  let some (admission, built) := outcome.work
    | throw (IO.userError "expected a realization task for the early job")
  let some (.ok accepted) := outcome.table.interpret.result.discovery.report selection.name
    | throw (IO.userError "expected the admitted job in the accepted report table")
  unless accepted.drvPath == admission.job.drvPath && accepted.outputs == admission.job.outputs do
    throw (IO.userError "realization did not use the accepted job binding")
  MonadExcept.ofExcept built

private def checkEarlyRealization (directory : System.FilePath) (executable nixStore nix : String)
    (derivationsPath : System.FilePath) (isolatedStore knownPath : String) (evalArgs : List String) :
    IO Unit := do
  let document ← readDerivationDocument derivationsPath
  let client : Client := ⟨nixStore, "daemon"⟩
  let bundle ← withGatedJob directory executable evalArgs (realizeEarly client nix directory document)
  checkStoreScope bundle { client with store := isolatedStore } knownPath

private def checkStoreHandoff (directory : System.FilePath) (executable nixStore nix : String)
    (evalArgs : List String) : IO Unit := do
  let origin : Client := ⟨nixStore, "daemon"⟩
  let targetRoot := directory / "builder"
  let target : Client := { origin with store := s!"local?root={targetRoot}" }
  let storeDir : System.FilePath := "/nix/store"
  let targetDir := targetRoot / "nix" / "store"
  discard <| withGatedJob directory executable evalArgs fun job => do
    let drvName ← checkReportedDerivation origin directory job.drvPath
    let some (_, some output) := job.outputs.find? (fun entry => entry.1 == "out")
      | throw (IO.userError "expected the evaluator to report the selected output path")
    let some outName := (System.FilePath.mk output).fileName
      | throw (IO.userError "expected the selected output's store basename")
    unless (← checkValidity target job.drvPath).exitCode != 0 &&
        (← checkValidity target output).exitCode != 0 &&
        (← checkValidity origin output).exitCode != 0 &&
        !(← (targetDir / drvName).pathExists) && !(← (targetDir / outName).pathExists) do
      throw (IO.userError "expected a fresh target store and an unrealized admitted output")
    let originClosure ← origin.requisites job.drvPath
    unless originClosure.contains job.drvPath &&
        originClosure.any (·.endsWith "-hydra-iets-dependency.drv") do
      throw (IO.userError "expected the admitted derivation closure to include its input derivation")
    let selected ← IO.ofExcept
      ((Hydra.Evaluator.DerivationEvidence.request storeDir job "out").mapError IO.userError)
    let sourceGraph ← Hydra.Agent.observeDerivation nix origin selected
    unless sourceGraph.observation.declaration.path? == some outName do
      throw (IO.userError "the origin graph disagreed with the accepted output")
    let .error _ ← (Hydra.Agent.observeDerivation nix target selected).toBaseIO
      | throw (IO.userError "the same namespace in an empty store supplied the origin observation")

    let bundle ← Hydra.Agent.realizeFrom nix origin target storeDir job "out"
    unless bundle.client.store == target.store && bundle.derivationPath == job.drvPath &&
        bundle.outputs == #[("out", output)] do
      throw (IO.userError "expected the selected output bundle to identify the build store")
    let targetClosure ← target.requisites job.drvPath
    unless targetClosure.size == originClosure.size && originClosure.all targetClosure.contains &&
        (← IO.FS.readBinFile (targetDir / drvName)) == (← IO.FS.readBinFile job.drvPath) do
      throw (IO.userError "expected the copied derivation and its closure in the build store")
    unless (← checkValidity target output).exitCode == 0 &&
        (← checkValidity origin output).exitCode != 0 do
      throw (IO.userError "expected the selected output to be realized at the build store only")
    let #[dependency] ← target.references output
      | throw (IO.userError "expected the build result to refer to one dependency")
    let some dependencyName := (System.FilePath.mk dependency).fileName
      | throw (IO.userError "expected a store basename for the output dependency")
    let closure ← bundle.requisites "out"
    unless dependencyName.endsWith "-hydra-iets-dependency-dev" &&
        closure.size == 2 && closure.contains output && closure.contains dependency &&
        (← IO.FS.readFile (targetDir / outName)) == s!"{dependency}\n" &&
        (← IO.FS.readFile (targetDir / dependencyName)) == "headers\n" do
      throw (IO.userError "expected the selected output and its dev dependency in the build store")
    return bundle

private def checkStreaming (executable directory : String) : IO Unit := do
  let ambiguous := r#"{"attrPath":["ready"],"drvPath":"ready.drv","outputs":{},"error":"failed","fatal":true}"#
  let .error _ := parseLine ambiguous
    | throw (IO.userError "a record combining derivation and error fields was accepted")
  let acknowledge := s!"{directory}/report-ack"
  let probeArgs := fun mode => #[mode, acknowledge, s!"{directory}/{mode}.pid"]
  let .error (.commandFailed code stderr) ← run executable (probeArgs "late-failure") (fun report _ => do
    unless report.name == ["ready"] && report.result.isOk do
      throw (IO.userError "expected the initial ready job")
    IO.FS.writeFile acknowledge "received\n")
    | throw (IO.userError "expected a report followed by a command failure")
  unless code == 7 && stderr.endsWith "intentional late failure\n" do
    throw (IO.userError "expected the producer's final status and diagnostic")
  let truncation := "[earlier stderr truncated]\n"
  unless stderr.startsWith truncation && stderr.utf8ByteSize ≤ 64 * 1024 + truncation.utf8ByteSize do
    throw (IO.userError "expected the large stderr diagnostic to retain only a bounded tail")

  let .error (.invalidReport 1 _) ← run executable (probeArgs "invalid-report") (fun _ _ =>
    throw (IO.userError "a malformed line reached the report callback"))
    | throw (IO.userError "expected the malformed first report to abort discovery")

  let .error (.callbackFailed _) ← run executable (probeArgs "callback-failure") (fun _ _ =>
    throw (IO.userError "intentional report callback failure"))
    | throw (IO.userError "expected the report callback failure to abort discovery")

private def checkSelectedBuildReport (document : Document) (job : Job) : IO Unit := do
  let paths ← job.outputs.toList.mapM fun (name, reported) => do
    let some path := reported | throw (IO.userError s!"expected the reported path for {name}")
    return (name, path)
  let client : Client := ⟨"/unused", "fixture"⟩
  let parse (outputs : List (String × String)) :=
    let report := Lean.Json.mkObj [
      ("drvPath", .str job.drvPath),
      ("outputs", Lean.Json.mkObj (outputs.map fun (name, path) => (name, .str path)))]
    observeBuild client "/nix/store" document job.drvPath (Lean.Json.arr #[report]).compress
  let full ← IO.ofExcept ((parse paths).mapError IO.userError)
  let some (output, selected) := full.selectOutput? "out"
    | throw (IO.userError "the selected output was lost from a multi-output report")
  unless full.outputs.size == 2 && ((paths.lookup "out") == some output) &&
      selected.outputs == #[("out", output)] && selected.client.store == client.store do
    throw (IO.userError "projection must preserve the selected output and its store observation")
  let sibling ← IO.ofExcept ((parse (paths.filter (·.1 != "out"))).mapError IO.userError)
  unless (sibling.selectOutput? "out").isNone do
    throw (IO.userError "a sibling output cannot supply an absent requested output")
  let changed := paths.map fun (name, path) =>
    (name, if name == "out" then "/nix/store/incorrect" else path)
  let .error _ := parse changed
    | throw (IO.userError "a changed requested output path was accepted")

private def checkDerivationJson (discoveryPath derivationsPath system dependencyName : String) : IO Unit := do
  let transcript ← IO.FS.readFile discoveryPath
  let reports ← transcript.lines.toList.mapM fun line =>
    (parseLine line.toString).mapError IO.userError |> IO.ofExcept
  let some {result := .ok job, ..} := reports.find? (fun report => report.name == ["ci", "job"])
    | throw (IO.userError "expected a successful discovery for ci.job")
  let some drvName := (System.FilePath.mk job.drvPath).fileName
    | throw (IO.userError "expected a reported derivation basename")
  let document ← readDerivationDocument derivationsPath
  let some derivation := document.find? drvName
    | throw (IO.userError "expected the reported job's derivation in the graph")
  unless derivation.system == system && derivation.outputs.size == job.outputs.size do
    throw (IO.userError "derivation system or number of outputs differs from discovery")
  for (name, claimedPath) in job.outputs do
    let some claimedName := claimedPath.bind (fun path => (System.FilePath.mk path).fileName)
      | throw (IO.userError s!"expected a reported store path for {name}")
    let selected ← IO.ofExcept ((Hydra.Evaluator.DerivationEvidence.request "/nix/store" job name)
      |>.mapError IO.userError)
    let observed ← IO.ofExcept ((Hydra.Evaluator.DerivationEvidence.observe selected document)
      |>.mapError IO.userError)
    unless observed.declaration.path? == some claimedName do
      throw (IO.userError s!"derivation output path differs from discovery for {name}")
  let #[(inputName, requirements)] := derivation.inputDerivations
    | throw (IO.userError "expected a single derivation dependency")
  unless inputName == dependencyName && requirements.outputs == #["dev"] &&
      requirements.dynamicOutputs.isEmpty do
    throw (IO.userError "expected the reported dependency with one requested dev output")
  let some dependency := document.find? inputName
    | throw (IO.userError "expected the recursive document to include the dependency")
  unless dependency.outputs.any (fun entry => entry.1 == "dev") do
    throw (IO.userError "expected the dependency to define its requested output")
  checkSelectedBuildReport document job

private def checkGeneratedPublication (nix : String) (origin receiving : Client)
    (result : Hydra.Store.Realization.GeneratedResult)
    (partialReport swapped : Hydra.Store.Realization.ChainObservation)
    (root generated artifact dev reference : String)
    (runNix : Array String → IO String) : IO Unit := do
  let storeDir : System.FilePath := "/nix/store"
  let transcript := result.chain
  let metadata ← runNix #["path-info", "--recursive", "--json", "--json-format", "2", "--",
    generated, artifact, dev]
  let table ← IO.ofExcept <|
    (Hydra.Store.PublicationEvidence.readMetadata storeDir metadata).mapError IO.userError
  let some generatedArtifact := Hydra.Store.PublicationEvidence.resolve table generated
    | throw (IO.userError "expected exact metadata for the generated derivation")
  let some outputArtifact := Hydra.Store.PublicationEvidence.resolve table artifact
    | throw (IO.userError "expected exact metadata for the selected output")
  let some devArtifact := Hydra.Store.PublicationEvidence.resolve table dev
    | throw (IO.userError "expected exact metadata for dev")
  let some referenceArtifact := Hydra.Store.PublicationEvidence.resolve table reference
    | throw (IO.userError "expected exact metadata for the output's reference")
  let originScope : Hydra.Store.PublicationEvidence.Scope := ⟨"build store", "generated fixture", storeDir⟩
  let receivingScope : Hydra.Store.PublicationEvidence.Scope := ⟨"artifact store", "copied fixture", storeDir⟩
  let source ← Hydra.Store.PublicationEvidence.capture nix origin originScope
    #[generatedArtifact, outputArtifact, devArtifact] (some table)
  let request : Hydra.Store.Capabilities.Request String String := ⟨root, ["out"], {"out", "dev"}⟩
  unless (Hydra.Store.PublicationRefinement.select request partialReport source).isNone do
    throw (IO.userError "origin metadata supplied a name omitted from the terminal report")
  let some selected := Hydra.Store.PublicationRefinement.select request transcript source
    | throw (IO.userError "expected an exact joint selection from the generated build")
  unless selected.result.terminal == generated && selected.result.roots == {outputArtifact, devArtifact} &&
      selected.result.output ⟨"out", by simp [request]⟩ == outputArtifact &&
      selected.result.output ⟨"dev", by simp [request]⟩ == devArtifact do
    throw (IO.userError "expected the terminal generated build and exact output NAR identity")
  let rows ← Hydra.Store.PublicationRefinement.auditGenerated nix result selected
  let some crossed := Hydra.Store.PublicationRefinement.select request swapped source
    | throw (IO.userError "expected the swapped report to resolve at the same origin")
  let named := rows.filter (fun row => row matches .named ..)
  let opaquePaths := rows.filter (fun row => row matches .opaquePath ..)
  let check := selected.checkTrace root "out" result.requested
  unless named.length == 3 && opaquePaths.length == 3 && check rows.reverse &&
      !check named && !check opaquePaths && !check (rows ++ rows) &&
      !selected.checkTrace root "dev" result.requested rows &&
      !selected.checkTrace root "out" ["out"] rows &&
      !crossed.checkTrace root "out" result.requested rows do
    throw (IO.userError "build trace failed to distinguish the complete named demand")
  for i in [:rows.length] do
    if check (rows.eraseIdx i) then
      throw (IO.userError "accepted a missing build-trace row")
  let smaller := { request with names := {"out"} }
  let some subset := Hydra.Store.PublicationRefinement.select smaller transcript source
    | throw (IO.userError "missing valid out projection")
  if subset.checkTrace root "out" result.requested rows then
    throw (IO.userError "a projection stood in for the submitted demand")
  let missingOutput := { request with names := insert "debug" request.names }
  unless (Hydra.Store.PublicationRefinement.select missingOutput transcript source).isNone do
    throw (IO.userError "a different or missing terminal output supplied the joint selection")
  let afterCopy ← Hydra.Store.PublicationEvidence.capture nix receiving receivingScope #[outputArtifact, devArtifact]
  let incomplete ← Hydra.Store.PublicationEvidence.capture nix receiving receivingScope #[outputArtifact]
  let dependency ← Hydra.Store.PublicationEvidence.capture nix receiving receivingScope #[referenceArtifact]
  let confirm := Hydra.Store.PublicationRefinement.checkDestination selected receivingScope receiving.store
  unless confirm afterCopy && !confirm incomplete && !confirm dependency do
    throw (IO.userError "only the complete receiving capture should establish publication")
  if Hydra.Store.PublicationRefinement.checkDestination selected
    { receivingScope with observation := "other revision" } receiving.store afterCopy then
    throw (IO.userError "a different receiving observation was accepted")
  let some referenceMetadata := afterCopy.table[reference]?
    | throw (IO.userError "the receiving closure omitted a reference")
  let mixed := afterCopy.table.insert reference
    { referenceMetadata with narHash := "different dependency bytes" }
  unless Hydra.Store.PublicationEvidence.checkClosure mixed #[outputArtifact, devArtifact] &&
      !Hydra.Store.PublicationRefinement.agreesOnRows source.table mixed do
    throw (IO.userError "one matching root must not conceal a substituted dependency")

private def realizeGenerated (client : Client) (nix : String) (directory : System.FilePath)
    (knownPath : String) (job : Job) : IO Bundle := do
  discard <| checkReportedDerivation client directory job.drvPath
  unless job.outputs == #[("out", none)] do
    throw (IO.userError "expected only an unresolved out path for the reported producer")
  let storeDir : System.FilePath := "/nix/store"
  let runNix := fun (args : Array String) => do
    let report ← IO.Process.output {
      cmd := nix
      args := #["--store", client.store, "--extra-experimental-features",
        "nix-command ca-derivations dynamic-derivations"] ++ args
    }
    unless report.exitCode == 0 do
      throw (IO.userError s!"Nix command {args} failed: {report.stderr}")
    pure report.stdout
  let producer := job.drvPath
  let result ← Hydra.Store.Realization.realizeGenerated nix client client storeDir job "out" "out" ["dev"]
  let producerBundle := result.producer
  let generatedReport := result.report
  let generatedDocument := generatedReport.document
  let observed := result.chain
  let some generatedPath := producerBundle.output? "out"
    | throw (IO.userError "expected the producer to report out")
  unless producerBundle.generatedDerivation? "out" generatedDocument == some generatedPath do
    throw (IO.userError "expected the producer output to designate the generated derivation")
  let some generatedName := (System.FilePath.mk generatedPath).fileName
    | throw (IO.userError "expected a generated derivation basename")
  let some generated := generatedDocument.find? generatedName
    | throw (IO.userError "expected the generated derivation in the document")
  let some referenceName := generated.inputSources.find? (·.endsWith "-hydra-generated-reference")
    | throw (IO.userError "expected a reference file among the generated derivation's sources")
  let reference := (storeDir / referenceName).toString
  let leaf := (← IO.FS.readFile reference).trimAscii.toString
  unless leaf.startsWith "/nix/store/" && leaf.endsWith "-hydra-generated-leaf" do
    throw (IO.userError "expected the transitive reference from the fixture file")

  unless generated.outputs.size == 2 && generated.outputs.all (fun e => e.2 matches .floating _ _) do
    throw (IO.userError "expected two floating terminal declarations")
  for extra in [["out"], ["dev", "dev"], ["dev,out"], [""], ["debug"]] do
    if (Hydra.Store.Realization.checkAdditionalOutputs storeDir generatedPath "out" extra
        generatedDocument).isOk then
      throw (IO.userError s!"accepted invalid additional output names {extra}")
  let chainBuild := generatedReport.report
  let chainBundle := observed.terminal
  let paths := observed.observed
  let artifact := result.path
  let json ← IO.ofExcept (Lean.Json.parse chainBuild)
  let #[row] ← IO.ofExcept json.getArr? | throw (IO.userError "expected one nested build report")
  let source ← IO.ofExcept (row.getObjVal? "drvPath")
  let crossed := row.setObjVal! "drvPath" (source.setObjVal! "output" (.str "dev"))
  for rows in [#[crossed], #[row, row]] do
    let changed := { generatedReport with report := (Lean.Json.arr rows).compress }
    if (Hydra.Store.Realization.observeGeneratedChain producerBundle [changed]).isOk then
      throw (IO.userError "accepted a crossed producer name or repeated terminal report")
  let some dev := chainBundle.output? "dev"
    | throw (IO.userError "the nested report omitted dev")
  unless dev != artifact && chainBundle.outputs.size == 2 do
    throw (IO.userError "expected two distinct paths from one terminal report")
  for (name, path) in [("out", artifact), ("dev", dev)] do
    unless paths.interpretation.resolveOutput paths.asDerivation producer ["out"] name == some path do
      throw (IO.userError s!"joint lookup disagrees on {name}")
  let wrongTarget := chainBuild.replace generatedPath producer
  unless wrongTarget != chainBuild do
    throw (IO.userError "expected the generated derivation in the nested build report")
  if (Hydra.Store.Realization.observeGeneratedChain producerBundle
      [{ generatedReport with report := wrongTarget }]).isOk then
    throw (IO.userError "accepted a different generated derivation than the producer's named output")
  let replay := fun outputs => do
    let report := (Lean.Json.arr #[row.setObjVal! "outputs" (Lean.Json.mkObj outputs)]).compress
    IO.ofExcept <| (Hydra.Store.Realization.observeGeneratedChain producerBundle
      [{ generatedReport with report }]).mapError IO.userError
  let partialReport ← replay [("out", .str artifact)]
  discard <| IO.ofExcept <| (paths.accept partialReport.terminal).mapError IO.userError
  let swapped ← replay [("out", .str dev), ("dev", .str artifact)]
  if (paths.accept swapped.terminal).isOk then
    throw (IO.userError "accepted crossed paths for two floating terminal outputs")

  let destinationRoot := directory / "destination"
  let destination : Client := { client with store := s!"local?root={destinationRoot}" }
  let expected := #[(artifact, s!"from generation\n{reference}\n"),
    (reference, s!"{leaf}\n"), (leaf, "retained dependency\n")]
  let checkClosure := fun (store : Client) => do
    let closure ← chainBundle.requisitesAt store "out"
    unless closure.size == expected.size && expected.all (fun entry => closure.contains entry.1) do
      throw (IO.userError s!"expected the exact generated path, reference, and leaf in {store.store}")
    unless (← store.references artifact) == #[reference] && (← store.references reference) == #[leaf] do
      throw (IO.userError s!"expected the two edges of the fixture's reference graph in {store.store}")
  checkClosure client
  checkStoreScope chainBundle destination knownPath
  chainBundle.copyTo nix destination "out"
  checkClosure destination
  for (path, contents) in expected do
    let some name := (System.FilePath.mk path).fileName
      | throw (IO.userError s!"expected a store basename for {path}")
    unless (← IO.FS.readFile path) == contents &&
        (← IO.FS.readFile (destinationRoot / "nix" / "store" / name)) == contents do
      throw (IO.userError s!"unexpected source or destination contents for {path}")
  chainBundle.copyTo nix destination "dev"
  for store in [client, destination] do
    unless (← chainBundle.requisitesAt store "dev") == #[dev] do
      throw (IO.userError "expected dev to have no references")
  let some devName := (System.FilePath.mk dev).fileName
    | throw (IO.userError "expected a dev store basename")
  for path in [System.FilePath.mk dev, destinationRoot / "nix" / "store" / devName] do
    unless (← IO.FS.readFile path) == "dev from generation\n" do
      throw (IO.userError s!"unexpected contents for {path}")
  checkGeneratedPublication nix client destination result partialReport swapped producer generatedPath
    artifact dev reference runNix
  return chainBundle

private def checkGeneratedAdmission (directory : System.FilePath) (executable nixStore nix knownPath : String)
    (evalArgs : List String) : IO Unit := do
  let client : Client := ⟨nixStore, "daemon"⟩
  discard <| withGatedJob directory executable evalArgs (realizeGenerated client nix directory knownPath)

public def main : List String → IO Unit
  | "--generated-derivation" :: directory :: executable :: nixStore :: nix :: knownPath :: args =>
    checkGeneratedAdmission directory executable nixStore nix knownPath args
  | "--store-handoff" :: directory :: executable :: nixStore :: nix :: args =>
    checkStoreHandoff directory executable nixStore nix args
  | ["--stream-probe", executable, directory] => checkStreaming executable directory
  | "--early-realization" :: directory :: executable :: nixStore :: nix :: derivations ::
      isolatedStore :: knownPath :: args =>
    checkEarlyRealization directory executable nixStore nix derivations isolatedStore knownPath args
  | ["--check-derivation-json", discovery, derivations, system, dependency] =>
    checkDerivationJson discovery derivations system dependency
  | args => observeJobset args
