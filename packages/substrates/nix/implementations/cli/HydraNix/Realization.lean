module

public import HydraNixApi.DerivationJson
public import HydraNix.Nix
public import HydraNixApi.DerivationEvidence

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

private structure OutputsReport where
  outputs : Json
  deriving FromJson

-- An admission and its terminal build can share their table. The report
-- can have more probes than the request, so upgrade a scan if necessary.
private def declarations {storeDir : System.FilePath} {document : Document} {path : String}
    {d : Derivation} (found : findDerivation? document storeDir path = some d)
    (prepared : Option (Evaluator.DerivationEvidence.Prepared document path)) (queries : Nat) :
    Evaluator.Outputs.Table d.outputs :=
  let table : Evaluator.Outputs.Table d.outputs := match prepared with
    | none => .scan
    | some p => by
      have first : p.entries.head? = some d := by
        simp only [findDerivation?, storeBasename?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
        obtain ⟨name, ⟨base, h, same⟩, doc⟩ := found
        split at same <;> cases same
        split at doc
        · exact (p.first h).trans doc
        · contradiction
      have t := p.outputs.get
      rw [first] at t
      exact t
  match table with
  | .scan => Evaluator.Outputs.prepare d.outputs queries
  | .index .. => table

private def readOutputPaths (storeDir : System.FilePath) (document : Document)
    (derivationPath : String) (report : Json)
    (prepared : Option (Evaluator.DerivationEvidence.Prepared document derivationPath)) :
    Except String ({ d : Derivation // findDerivation? document storeDir derivationPath = some d } ×
      Array (String × String)) := do
  match found : findDerivation? document storeDir derivationPath with
  | none => throw s!"{derivationPath} was absent from the derivation document for {storeDir}"
  | some derivation =>
    let parsed : OutputsReport ← fromJson? report
    let outputs ← parsed.outputs.getObj?
    if outputs.isEmpty then
      throw "expected at least one observed output"
    let table := declarations found prepared outputs.size
    let paths ← outputs.toArray.mapM fun (name, value) => do
      let some (_, declared) := table.first? name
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
    (document : Document) (derivationPath : String) (report : Json)
    (prepared : Option (Evaluator.DerivationEvidence.Prepared document derivationPath) := none) :
    Except String Bundle :=
  (fun checked => Bundle.mk client storeDir derivationPath checked.2 checked.2 checked.1.val) <$>
    readOutputPaths storeDir document derivationPath report prepared

/-- Interpret the stdout of a successful `nix build --store <client.store> --json`
with one concrete derivation installable. The caller supplies the v4 document
observed in the corresponding store directory. Check the exact derivation path,
declared output names, and any output paths already known in the document. -/
public def observeBuild (client : Nix.Client) (storeDir : System.FilePath)
    (document : Document) (derivationPath json : String)
    (prepared : Option (Evaluator.DerivationEvidence.Prepared document derivationPath) := none) :
    Except String Bundle := do
  let report ← readSingleReport json
  let reportedPath ← report.getObjValAs? String "drvPath"
  unless reportedPath == derivationPath do
    throw s!"expected a build for {derivationPath}, received {reportedPath}"
  observeOutputs client storeDir document derivationPath report prepared

/-- Look up an output supplied by this build report. -/
@[expose] public def Bundle.output? (bundle : Bundle) (name : String) : Option String :=
  (bundle.outputs.find? fun entry => entry.1 == name).map Prod.snd

/-- Restrict the checked observation to one requested output and return its
path. The build may have produced other declared outputs. -/
public def Bundle.selectOutput? (bundle : Bundle) (name : String) : Option (String × Bundle) := do
  let path ← bundle.output? name
  return (path, { bundle with outputs := #[(name, path)] })

/-- Resolve an observed output as a generated derivation when the supplied v4
document contains that exact path's derivation entry. The caller supplies a
document obtained for the same store directory after the producer build. -/
public def Bundle.generatedDerivation? (bundle : Bundle) (name : String)
    (document : Document) : Option String := do
  let path ← bundle.output? name
  let _ ← findDerivation? document bundle.storeDir path
  return path

private structure GeneratedDrvPath where
  drvPath : String
  output : String
  outputPath : String
  deriving FromJson

private structure GeneratedReport where
  drvPath : GeneratedDrvPath
  deriving FromJson

private def checkGeneratedReport (producerPath name generatedPath json : String) : Except String Json := do
  let report ← readSingleReport json
  let parsed : GeneratedReport ← fromJson? report
  let reported := parsed.drvPath
  unless reported.drvPath == producerPath && reported.output == name &&
      reported.outputPath == generatedPath do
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
