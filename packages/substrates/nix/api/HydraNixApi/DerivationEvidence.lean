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
  /-- Joining an absolute name can ignore the directory. Record the actual file name. -/
  canonical : (System.FilePath.mk job.drvPath).fileName = some basename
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
    (reported : Thunk { paths // paths = Outputs.named job.outputs name } := Thunk.mk fun _ => ⟨_, rfl⟩) :
    Except String (Request storeDir job name) := do
  match h : (System.FilePath.mk job.drvPath).fileName with
  | none => throw s!"expected a derivation path, received {job.drvPath}"
  | some basename =>
    unless storeDir.isAbsolute && basename.endsWith ".drv" &&
        !job.drvPath.contains '^' && !job.drvPath.contains '#' do
      throw s!"expected a derivation path in {storeDir}, received {job.drvPath}"
    if samePath : (storeDir / basename).toString = job.drvPath then
      unless !name.isEmpty && !name.contains ',' && !name.contains '^' && !name.contains '#' &&
          name != "*" do
        throw s!"expected one named output, received {name}"
      match reported.get with
      | ⟨[], _⟩ => throw s!"output {name} was absent from the admitted job for {job.drvPath}"
      | ⟨[path], found⟩ =>
        if let some path := path then
          let some outputBase := (System.FilePath.mk path).fileName
            | throw s!"expected a reported output path in {storeDir}, received {path}"
          unless outputBase != "." && outputBase != ".." &&
              (storeDir / outputBase).toString == path do
            throw s!"expected a reported output path in {storeDir}, received {path}"
        have unique := found.symm
        return ⟨basename, path, samePath, h, namedEntry_mem unique, unique⟩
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

/-- Only this path's entry is shared. No condition on the other entries or
on unrequested output names is needed. -/
public structure Prepared (document : Document) (path : String) where
  entries : List Derivation
  exact : entries = Outputs.named document.derivations ((System.FilePath.mk path).fileName.getD "")
  outputs : Thunk (Outputs.Table ((entries.head?.map Derivation.outputs).getD #[]))

public def prepare (document : Document) (path : String) (queries : Option Nat) : Prepared document path :=
  let entries := Outputs.named document.derivations ((System.FilePath.mk path).fileName.getD "")
  ⟨entries, rfl, Thunk.mk fun _ => Outputs.prepare ((entries.head?.map Derivation.outputs).getD #[]) queries⟩

/-- Link the first-match store view and cache-presence test to the same
ordered rows used for uniqueness. -/
public theorem Prepared.first {document path} (prepared : Prepared document path)
    {name : String} (basename : (System.FilePath.mk path).fileName = some name) :
    prepared.entries.head? = document.find? name := by
  simp only [prepared.exact, basename, Option.getD_some, Outputs.named, Array.toList_filter,
    List.head?_map, List.head?_filter, Array.find?_toList, Document.find?]

/-- Check the graph returned by a trusted origin or realizing-store query. -/
public def observe {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : Request storeDir job name) (document : Document)
    (prepared : Prepared document job.drvPath := prepare document job.drvPath (some 1)) :
    Except String (Observation selected document) := do
  match prepared with
  | ⟨[], _, _⟩ => throw s!"{job.drvPath} was absent from the selected store's derivation document"
  | ⟨[derivation], found, table⟩ =>
    have entry : Outputs.named document.derivations selected.basename = [derivation] := by
      simpa only [selected.canonical, Option.getD_some] using found.symm
    have documents := (Prepared.first ⟨[derivation], found, table⟩ selected.canonical).symm
    let outputs : Outputs.Table derivation.outputs := table.get
    match outputs.named name with
    | ⟨[], _⟩ => throw s!"output {name} was absent from the derivation document for {job.drvPath}"
    | ⟨[declaration], declared⟩ =>
      if pathsAgree : agrees storeDir selected.reportedPath declaration then
        return ⟨derivation, declaration, documents, namedEntry_mem declared.symm, pathsAgree, entry, declared.symm⟩
      else
        throw s!"output {name} in the admitted job disagrees with the derivation document"
    | _ => throw s!"duplicate output {name} in the derivation document for {job.drvPath}"
  | _ => throw s!"duplicate derivation entry for {job.drvPath}"

/-- Preparing once instead of scanning for each request changes neither
an accepted observation nor any missing, duplicate or disagreement error. -/
public theorem observe_eq {dir : System.FilePath} {job : Iets.Job} {name : String}
    (selected : Request dir job name) (document : DerivationJson.Document)
    (p q : Prepared document job.drvPath) :
    observe selected document p = observe selected document q := by
  rcases p with ⟨xs, hp, t⟩
  rcases q with ⟨ys, hq, u⟩
  cases hp.trans hq.symm
  rcases xs with _ | ⟨d, _ | ⟨_, _⟩⟩
  · rfl
  · have same : t.get.named name = u.get.named name :=
      Subtype.ext ((t.get.named name).property.trans (u.get.named name).property.symm)
    simp only [observe]
    erw [same]; rfl
  · rfl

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
