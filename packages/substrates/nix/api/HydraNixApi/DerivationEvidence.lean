module

public import HydraNixApi.DerivationJson
public import HydraNixApi.Report
public import HydraNixApi.Outputs
import all HydraNixApi.DerivationJson

/-!
Connect a positive evaluation report to the selected entry of a derivation
document queried in its assigned store. The store boundary supplies the
document and the input observation supplies the job attribution.
-/

namespace Hydra.Evaluator.DerivationEvidence

open DerivationJson

/-- The reported derivation and one requested output in the store namespace. -/
public structure Request (storeDir : System.FilePath) (job : Iets.Job) (name : String) where
  private mk ::
  /-- The derivation entry's basename in a version 4 document. -/
  basename : String
  /-- The path reported at evaluation time, when supplied. -/
  reportedPath : Option String
  /-- The basename designates the derivation in the positive report. -/
  pathMatches : (storeDir / basename).toString = job.drvPath
  /-- The job reported this selected output and optional path. -/
  reported : (name, reportedPath) ∈ job.outputs
  /-- No second declaration can be hidden behind the selected one. -/
  unique : Outputs.named job.outputs name = [reportedPath]

private theorem namedEntry_mem {α : Type} {entries : Array (String × α)}
    {name : String} {value : α} (found : Outputs.named entries name = [value]) :
    (name, value) ∈ entries := by
  have mem : value ∈ Outputs.named entries name := by simp [found]
  simp [Outputs.named] at mem
  exact mem

/-- A checked request agrees with a path exactly when its optional
literal does. A floating output still requires a single declaration. -/
public theorem Request.agrees_iff {storeDir : System.FilePath} {job : Iets.Job}
    {name : String} (selected : Request storeDir job name) (path : String) :
    Outputs.agrees job.outputs name path = true ↔
      ∀ literal ∈ selected.reportedPath, literal = path := by
  rw [Outputs.agrees_iff, selected.unique]
  simp

/-- Validate the derivation path and one literal output name before issuing
a store query or constructing a Nix installable. A prepared lookup must
return the exact original declarations, preserving repetitions. -/
public def request (storeDir : System.FilePath) (job : Iets.Job) (name : String)
    (reported : { get // get = Outputs.named job.outputs } := ⟨_, rfl⟩) :
    Except String (Request storeDir job name) := do
  let some basename := (System.FilePath.mk job.drvPath).fileName
    | throw s!"expected a derivation path, received {job.drvPath}"
  unless storeDir.isAbsolute && basename.endsWith ".drv" &&
      !job.drvPath.contains '^' && !job.drvPath.contains '#' do
    throw s!"expected a derivation path in {storeDir}, received {job.drvPath}"
  if samePath : (storeDir / basename).toString = job.drvPath then
    unless !name.isEmpty && !name.contains ',' && !name.contains '^' && !name.contains '#' &&
        name != "*" do
      throw s!"expected one named output, received {name}"
    match found : reported.val name with
    | [] => throw s!"output {name} was absent from the admitted job for {job.drvPath}"
    | [path] =>
      if let some path := path then
        let some outputBase := (System.FilePath.mk path).fileName
          | throw s!"expected a reported output path in {storeDir}, received {path}"
        unless outputBase != "." && outputBase != ".." &&
            (storeDir / outputBase).toString == path do
          throw s!"expected a reported output path in {storeDir}, received {path}"
      have unique := (congrFun reported.property name).symm.trans found
      return ⟨basename, path, samePath, namedEntry_mem unique, unique⟩
    | _ => throw s!"duplicate output {name} in the admitted job for {job.drvPath}"
  else
    throw s!"expected a derivation path in {storeDir}, received {job.drvPath}"

/-- Known evaluator and document paths must identify the same object address. -/
public def agrees (storeDir : System.FilePath) (reported : Option String) (declared : Output) : Prop :=
  match reported, declared.path? with
  | some path, some basename => path = (storeDir / basename).toString
  | _, _ => True

instance (storeDir : System.FilePath) (reported : Option String) (declared : Output) :
    Decidable (agrees storeDir reported declared) := by
  unfold agrees
  split <;> infer_instance

/-- A selected graph entry with the declaration for the original output.
The entire decoded derivation remains available, including nested input
requirements. A missing literal path remains unresolved. -/
public structure Observation {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : Request storeDir job name) (document : Document) where
  private mk ::
  /-- The entry for the exact store basename named by the report. -/
  derivation : Derivation
  /-- The form of the selected output in that entry. -/
  declaration : Output
  /-- The queried document contains this exact derivation entry. -/
  documents : document.find? selected.basename = some derivation
  /-- The selected name is declared by that entry. -/
  declares : (name, declaration) ∈ derivation.outputs
  /-- Literal paths from both observations agree whenever both are known. -/
  pathsAgree : agrees storeDir selected.reportedPath declaration
  /-- One entry in the supplied graph names this derivation. -/
  uniqueEntry : Outputs.named document.derivations selected.basename = [derivation]
  /-- This entry has only one declaration of the selected output. -/
  uniqueOutput : Outputs.named derivation.outputs name = [declaration]

/-- Check the graph returned by a trusted origin or realizing-store query. -/
public def observe {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : Request storeDir job name) (document : Document) :
    Except String (Observation selected document) := do
  match entry : Outputs.named document.derivations selected.basename with
  | [] => throw s!"{job.drvPath} was absent from the selected store's derivation document"
  | [derivation] =>
    have documents : document.find? selected.basename = some derivation := by
      have h := congrArg List.head? entry
      simpa [Outputs.named, Document.find?, List.head?_filter] using h
    match declares : Outputs.named derivation.outputs name with
    | [] => throw s!"output {name} was absent from the derivation document for {job.drvPath}"
    | [declaration] =>
      if pathsAgree : agrees storeDir selected.reportedPath declaration then
        return ⟨derivation, declaration, documents, namedEntry_mem declares, pathsAgree, entry, declares⟩
      else
        throw s!"output {name} in the admitted job disagrees with the derivation document"
    | _ => throw s!"duplicate output {name} in the derivation document for {job.drvPath}"
  | _ => throw s!"duplicate derivation entry for {job.drvPath}"

/-- When both observations supply literal paths, the selected evaluator path
is exactly the path denoted by the declared basename in this store. -/
public theorem Observation.literal_path_eq {storeDir : System.FilePath} {job : Iets.Job}
    {name : String} {selected : Request storeDir job name} {document : Document}
    (observation : Observation selected document) {path basename : String}
    (reported : selected.reportedPath = some path)
    (declared : observation.declaration.path? = some basename) :
    path = (storeDir / basename).toString := by
  simpa only [agrees, reported, declared] using observation.pathsAgree

end Hydra.Evaluator.DerivationEvidence
