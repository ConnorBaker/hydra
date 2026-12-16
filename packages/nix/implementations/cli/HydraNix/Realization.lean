module

public import HydraStoreApi.Realization
public import HydraNix.DerivationJson
public import HydraNix.Nix

/-! Interpret one successful `nix build --json` report against a version 4
derivation document. The report supplies a joint path observation for the
outputs it lists. Store queries supply separate observations at query time.
-/

namespace Hydra.Store.Realization

open Lean Hydra.Evaluator.DerivationJson

/-- The named paths reported together for one derivation in one build. -/
public structure Bundle where
  private mk ::
  /-- The client for the store selected for the build. -/
  client : Nix.Client
  /-- The path prefix used by that store. -/
  storeDir : System.FilePath
  /-- The built derivation's absolute store path. -/
  derivationPath : String
  /-- Paths reported together by Nix, before any restriction to one
  requested output. This observation does not authorize copying siblings. -/
  reportedOutputs : Array (String × String)
  /-- The subset of the report selected for use. -/
  outputs : Array (String × String)
  /-- The entry used to check this report. Its declared inputs concern
  building the derivation, independently of any realized references. -/
  declaration : Derivation

private def storeBasename? (storeDir : System.FilePath) (path : String) : Option String := do
  let name ← (System.FilePath.mk path).fileName
  if storeDir.isAbsolute && name != "." && name != ".." &&
      (storeDir / name).toString == path then
    some name
  else
    none

/-- The v4 derivation entry for a base path in the designated store directory. -/
private def findDerivation? (document : Document) (storeDir : System.FilePath)
    (path : String) : Option Derivation := do
  let name ← storeBasename? storeDir path
  if name.endsWith ".drv" then document.find? name else none

private def readSingleReport (json : String) : Except String Json := do
  let #[report] ← (← Json.parse json).getArr?
    | throw "expected a single derivation's build report"
  return report

private def readOutputPaths (storeDir : System.FilePath) (document : Document)
    (derivationPath : String) (report : Json) :
    Except String ({ d : Derivation // findDerivation? document storeDir derivationPath = some d } ×
      Array (String × String)) := do
  match found : findDerivation? document storeDir derivationPath with
  | none => throw s!"{derivationPath} was absent from the derivation document for {storeDir}"
  | some derivation =>
    let outputs ← (← report.getObjVal? "outputs").getObj?
    if outputs.isEmpty then
      throw "expected at least one observed output"
    let paths ← outputs.toArray.mapM fun (name, value) => do
      let some (_, declared) := derivation.outputs.find? (fun entry => entry.1 == name)
        | throw s!"unexpected build output {name} for {derivationPath}"
      let path ← value.getStr?
      let some basename := storeBasename? storeDir path
        | throw s!"build output {name} is outside {storeDir}: {path}"
      if let some expected := declared.path? then
        unless basename == expected do
          throw s!"build output {name} differs from the declared path: {path}"
      return (name, path)
    return (⟨derivation, found⟩, paths)

private def observeOutputs (client : Nix.Client) (storeDir : System.FilePath)
    (document : Document) (derivationPath : String) (report : Json) : Except String Bundle :=
  (fun checked => Bundle.mk client storeDir derivationPath checked.2 checked.2 checked.1.val) <$>
    readOutputPaths storeDir document derivationPath report

private theorem observeOutputs_scope {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath : String} {report : Json} {bundle : Bundle}
    (observed : observeOutputs client storeDir document derivationPath report = .ok bundle) :
    bundle.derivationPath = derivationPath ∧ bundle.client = client ∧ bundle.storeDir = storeDir := by
  unfold observeOutputs at observed
  cases paths : readOutputPaths storeDir document derivationPath report <;>
    rw [paths] at observed <;> cases observed
  exact ⟨rfl, rfl, rfl⟩

/-- Interpret the stdout of a successful `nix build --store <client.store> --json`
with one concrete derivation installable. The caller supplies the v4 document
observed in the corresponding store directory. Check the exact derivation path,
declared output names, and any output paths already known in the document. -/
public def observeBuild (client : Nix.Client) (storeDir : System.FilePath)
    (document : Document) (derivationPath json : String) : Except String Bundle := do
  let report ← readSingleReport json
  let reportedPath ← report.getObjValAs? String "drvPath"
  unless reportedPath == derivationPath do
    throw s!"expected a build for {derivationPath}, received {reportedPath}"
  observeOutputs client storeDir document derivationPath report

/-- An accepted build observation carries exactly the requested derivation
and the selected client and store directory. -/
public theorem observeBuild_scope {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.derivationPath = derivationPath ∧ bundle.client = client ∧ bundle.storeDir = storeDir := by
  cases read : readSingleReport json with
  | error cause =>
    simp [observeBuild, read, Bind.bind, Except.bind] at observed
  | ok report =>
    cases identified : report.getObjValAs? String "drvPath" with
    | error cause =>
      simp [observeBuild, read, identified, Bind.bind, Except.bind] at observed
    | ok path =>
      by_cases same : path = derivationPath
      · exact observeOutputs_scope
          (by simpa [observeBuild, read, identified, same, Bind.bind, Except.bind] using observed)
      · simp [observeBuild, read, identified, same, Bind.bind, Except.bind, throw] at observed

/-- Before projecting a worker selection the usable paths are all
the named paths in the checked build report. -/
private theorem observeBuild_checked {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.reportedOutputs = bundle.outputs ∧
      findDerivation? document storeDir derivationPath = some bundle.declaration := by
  unfold observeBuild at observed
  cases read : readSingleReport json <;> rw [read] at observed
  · cases observed
  rename_i report
  simp only [Bind.bind, Except.bind] at observed
  cases identified : report.getObjValAs? String "drvPath" <;> rw [identified] at observed
  · cases observed
  simp only at observed
  split at observed
  · simp only [observeOutputs] at observed
    cases paths : readOutputPaths storeDir document derivationPath report <;>
      rw [paths] at observed <;> cases observed
    rename_i checked
    exact ⟨rfl, checked.1.property⟩
  · cases observed

/-- Before selection all reported outputs are usable. -/
public theorem observeBuild_outputs {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    bundle.reportedOutputs = bundle.outputs :=
  (observeBuild_checked observed).1

/-- Each accepted report retains the entry at its original store path. -/
public theorem observeBuild_declaration {client : Nix.Client} {storeDir : System.FilePath}
    {document : Document} {derivationPath json : String} {bundle : Bundle}
    (observed : observeBuild client storeDir document derivationPath json = .ok bundle) :
    ∃ base : String, (storeDir / base).toString = derivationPath ∧ document.find? base = some bundle.declaration := by
  have found := (observeBuild_checked observed).2
  simp [findDerivation?, storeBasename?, Option.bind_eq_some_iff] at found
  obtain ⟨base, ⟨_, _, path⟩, _, entry⟩ := found
  exact ⟨base, path, entry⟩

/-- Look up an output supplied by this build report. -/
public def Bundle.output? (bundle : Bundle) (name : String) : Option String :=
  (bundle.outputs.find? fun entry => entry.1 == name).map Prod.snd

/-- Restrict the checked observation to one requested output and return its
path. The build may have produced other declared outputs. -/
public def Bundle.selectOutput? (bundle : Bundle) (name : String) : Option (String × Bundle) := do
  let path ← bundle.output? name
  return (path, { bundle with outputs := #[(name, path)] })

/-- Restricting the usable outputs preserves the original joint observation. -/
public theorem Bundle.selectOutput_report {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    selected.reportedOutputs = bundle.reportedOutputs := by
  cases observed : bundle.output? name <;> simp [Bundle.selectOutput?, observed] at selection
  obtain ⟨_, rfl⟩ := selection
  rfl

/-- Selecting a single output preserves its derivation's declared inputs. -/
public theorem Bundle.selectOutput_declaration {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    selected.declaration = bundle.declaration := by
  cases observed : bundle.output? name <;> simp [Bundle.selectOutput?, observed] at selection
  obtain ⟨_, rfl⟩ := selection
  rfl

/-- Projection to a requested output retains precisely its reported binding
and preserves the original derivation and store scope. -/
public theorem Bundle.selectOutput_sound {bundle selected : Bundle} {name path : String}
    (selection : bundle.selectOutput? name = some (path, selected)) :
    bundle.output? name = some path ∧ selected.outputs = #[(name, path)] ∧
      selected.derivationPath = bundle.derivationPath ∧ selected.client = bundle.client ∧
      selected.storeDir = bundle.storeDir := by
  cases observed : bundle.output? name with
  | none =>
    simp [Bundle.selectOutput?, observed] at selection
  | some reported =>
    simp [Bundle.selectOutput?, observed] at selection
    obtain ⟨rfl, rfl⟩ := selection
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The partial interpretation supplied by this one bundle. -/
public def Bundle.interpretation (bundle : Bundle) : Hydra.Realization.Interpretation String String String :=
  fun derivation => if derivation == bundle.derivationPath then some bundle.output? else none

/-- A bundle supplies a named output exactly through its own derivation. -/
public theorem Bundle.interpretation_output_iff (bundle : Bundle) (derivation name path : String) :
    bundle.interpretation.output derivation name = some path ↔
      derivation = bundle.derivationPath ∧ bundle.output? name = some path := by
  simp only [Hydra.Realization.Interpretation.output_eq, Bundle.interpretation]
  by_cases same : derivation = bundle.derivationPath <;> simp [same]

/-- A named lookup returns a binding present in the report's output table. -/
public theorem Bundle.output_mem {bundle : Bundle} {name path : String}
    (reported : bundle.output? name = some path) : (name, path) ∈ bundle.outputs := by
  unfold Bundle.output? at reported
  obtain ⟨⟨readName, readPath⟩, found, rfl⟩ := Option.map_eq_some_iff.mp reported
  have matched := Array.find?_some (p := fun entry : String × String => entry.1 == name) found
  have equal : readName = name := beq_iff_eq.mp matched
  subst readName
  exact Array.mem_of_find?_eq_some found

/-- A projected bundle supplies exactly its one named path. -/
public theorem Bundle.singleton_output_iff {bundle : Bundle} {output path : String}
    (single : bundle.outputs = #[(output, path)]) (name value : String) :
    bundle.output? name = some value ↔ name = output ∧ value = path := by
  by_cases same : name = output
  · simp [output?, single, same, eq_comm]
  · simp [output?, single, same, Ne.symm same]

/-- Resolve an observed output as a generated derivation when the supplied v4
document contains that exact path's derivation entry. The caller supplies a
document obtained for the same store directory after the producer build. -/
public def Bundle.generatedDerivation? (bundle : Bundle) (name : String)
    (document : Document) : Option String := do
  let path ← bundle.output? name
  let _ ← findDerivation? document bundle.storeDir path
  return path

/-- A document-backed generated path is the producer's observed named output. -/
public theorem Bundle.generatedDerivation_output {bundle : Bundle} {name path : String}
    {document : Document} (resolved : bundle.generatedDerivation? name document = some path) :
    bundle.output? name = some path := by
  unfold Bundle.generatedDerivation? at resolved
  obtain ⟨observed, output, tail⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨_, _, last⟩ := Option.bind_eq_some_iff.mp tail
  exact output.trans last

private def checkGeneratedReport (producerPath name generatedPath json : String) : Except String Json := do
  let report ← readSingleReport json
  let reported ← report.getObjVal? "drvPath"
  let reportedProducer ← reported.getObjValAs? String "drvPath"
  let reportedName ← reported.getObjValAs? String "output"
  let reportedGenerated ← reported.getObjValAs? String "outputPath"
  unless reportedProducer == producerPath && reportedName == name &&
      reportedGenerated == generatedPath do
    throw s!"generated derivation in build report differs from {producerPath}^{name}"
  return report

/-- Interpret the stdout of a successful `nix build --json` for one lookup
through a producer output. The build and the v4 document are obtained from the
store selected for the supplied producer bundle. Check the reported producer,
output name, and generated derivation before accepting its named paths. -/
public def observeGeneratedBuild (producer : Bundle) (name : String)
    (document : Document) (json : String) : Except String Bundle := do
  let some generatedPath := producer.generatedDerivation? name document
    | throw s!"expected a derivation document entry for {producer.derivationPath}^{name}"
  let report ← checkGeneratedReport producer.derivationPath name generatedPath json
  observeOutputs producer.client producer.storeDir document generatedPath report

/-- A successful generated observation binds the child to the producer's
document-backed output selection and preserves its store scope. -/
public theorem observeGeneratedBuild_sound {producer child : Bundle} {name : String}
    {document : Document} {json : String}
    (observed : observeGeneratedBuild producer name document json = .ok child) :
    producer.generatedDerivation? name document = some child.derivationPath ∧
      child.client = producer.client ∧ child.storeDir = producer.storeDir := by
  cases resolved : producer.generatedDerivation? name document with
  | none => simp [observeGeneratedBuild, resolved] at observed
  | some generatedPath =>
    cases checked : checkGeneratedReport producer.derivationPath name generatedPath json with
    | error cause =>
      simp [observeGeneratedBuild, resolved, checked] at observed
      cases observed
    | ok report =>
      simp [observeGeneratedBuild, resolved, checked] at observed
      obtain ⟨path, client, storeDir⟩ := observeOutputs_scope observed
      exact ⟨congrArg some path.symm, client, storeDir⟩

private def Bundle.requireOutput (bundle : Bundle) (name : String) : IO String := do
  let some path := bundle.output? name
    | throw (IO.userError s!"output {name} was absent from the build report for {bundle.derivationPath}")
  return path

/-- Ask Nix to copy the selected output and its references from the build's
store to the designated destination. -/
public def Bundle.copyTo (bundle : Bundle) (nix : System.FilePath) (destination : Nix.Client)
    (name : String) : IO Unit := do
  let path ← bundle.requireOutput name
  bundle.client.copyTo nix destination path

/-- Query the selected output's requisites at another named store. -/
public def Bundle.requisitesAt (bundle : Bundle) (client : Nix.Client)
    (name : String) : IO (Array String) := do
  let path ← bundle.requireOutput name
  client.requisites path

/-- Query the selected output's requisites at the store used for this build.
The store may change between the build and the query. -/
public def Bundle.requisites (bundle : Bundle) (name : String) : IO (Array String) :=
  bundle.requisitesAt bundle.client name

end Hydra.Store.Realization
